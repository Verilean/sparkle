// Host link of the BitNet board top (notes/bitnet-tang20k/board-top.md): SLIP deframer + CRC-32 check, PROMPT parser,
// token loop control, GENERATED / ERROR frame builder with SLIP escaping and CRC-32.  Hand-written Verilog (the wrapper style of
// pqc_top.v); the wire format is that of notes/bitnet-tang20k/generate/pc_host.py:
//   END(C0) type(1) seq(1) n(2,LE) payload(n) crc32(4,LE; IEEE, over type..payload) END(C0); ESC DB: C0 -> DB DC, DB -> DB DD
//   type 01 PROMPT   payload max_new(2,LE) then 2-byte LE ids         type 02 GENERATED  payload 2-byte LE ids (the newly generated ones)
//   type 7F ERROR    payload ASCII
// One clock, synchronous reset `rst` (the wrapper's rst_core).  Bytes arriving while a request is being served are dropped
// (the host must wait for the response frame).  The response header is sent as soon as the PROMPT is accepted; generated ids are
// buffered and streamed as the sequencer produces them (the length field is 2*max_new, known up front).
module bitnet_link #(
    parameter MAXPOS = 16,             // KV positions of the sequencer build (prompt ids - 1 + max_new <= MAXPOS)
    parameter [15:0] VOCAB = 16'd64    // ids must be < VOCAB
) (
    input clk, input rst,
    input rx_valid, input [7:0] rx_byte,                 // UART receiver
    input tx_can, output tx_valid, output [7:0] tx_byte, // UART transmitter hand-over (tx_can = ready and not just sent)
    output reg seq_start, output reg seq_reset, output reg [15:0] seq_tok, output reg seq_self,
    input seq_done, input [15:0] seq_tokout, input seq_init_done,
    output busy, output [2:0] phase, output reg [3:0] err_seen   // status for the LEDs
);
    localparam [31:0] CRC_RESIDUE = 32'hDEBB20E3;   // CRC register after a message followed by its own CRC (little-endian)
    function [31:0] crc8(input [31:0] c, input [7:0] b);
        integer i; reg [31:0] r;
        begin r = c ^ {24'd0, b};
            for (i = 0; i < 8; i = i + 1) r = (r >> 1) ^ (32'hEDB88320 & {32{r[0]}});
            crc8 = r; end
    endfunction

    // ---------------- RX: SLIP decode + frame parse ----------------
    reg esc, bad; reg [15:0] n, len, mx; reg [7:0] ctype, cseq, lo; reg [31:0] rcrc;
    reg idbad, over; reg [15:0] ids [0:MAXPOS-1];
    reg [15:0] nids;
    reg working;                                 // a request is being served: RX ignored
    wire is_end = rx_valid & ~working & ~esc & (rx_byte == 8'hC0);
    wire is_esc = rx_valid & ~working & ~esc & (rx_byte == 8'hDB);
    wire esc_ok = rx_valid & ~working & esc & (rx_byte == 8'hDC | rx_byte == 8'hDD);
    wire esc_bad = rx_valid & ~working & esc & ~(rx_byte == 8'hDC | rx_byte == 8'hDD);
    wire plain = rx_valid & ~working & ~esc & (rx_byte != 8'hC0) & (rx_byte != 8'hDB);
    wire [7:0] dbyte = esc ? (rx_byte == 8'hDC ? 8'hC0 : 8'hDB) : rx_byte;
    wire dvalid = plain | esc_ok;
    wire [15:0] p = n - 16'd4;                   // payload index of the byte being received (valid for 4 <= n < 4 + len)
    wire in_payload = (n >= 16'd4) && (p < len);
    wire [15:0] ipos = (p - 16'd2) >> 1;         // id index
    wire [15:0] idval = {dbyte, lo};
    wire frame_ok = ~bad & (n == len + 16'd8) & (rcrc == CRC_RESIDUE);

    // ---------------- response generator ----------------
    reg [2:0] gst;  localparam G_IDLE = 0, G_LEAD = 1, G_HDR = 2, G_PAY = 3, G_CRC = 4, G_END = 5, G_FIN = 6;
    reg [1:0] gmode;                              // 0 GENERATED, 1 ERROR
    reg [5:0] errlen; reg [1:0] errcode;
    reg [15:0] gseq; reg [15:0] glen; reg [15:0] gi; reg [31:0] gcrc;
    reg [7:0] lb; reg lb_v, lb_raw; reg esc2; reg [7:0] esc2b;
    reg [15:0] gtok [0:MAXPOS-1]; reg [15:0] wrp;   // generated ids and how many are stored
    // fixed error texts (the strings of the simulation driver)
    wire [8*25-1:0] m0 = "bad frame (length or CRC)";
    wire [8*16-1:0] m1 = "bad PROMPT frame";
    wire [8*31-1:0] m2 = "token id outside the vocabulary";
    wire [8*43-1:0] m3 = "prompt + generation exceed the KV positions";
    reg [7:0] mchar;
    always @* case (errcode)
        2'd0: mchar = m0[8*(24 - gi[5:0]) +: 8];
        2'd1: mchar = m1[8*(15 - gi[5:0]) +: 8];
        2'd2: mchar = m2[8*(30 - gi[5:0]) +: 8];
        default: mchar = m3[8*(42 - gi[5:0]) +: 8];
    endcase
    wire [15:0] tk_idx = gi >> 1;
    wire [15:0] tk_word = gtok[tk_idx[3:0]];
    wire tk_have = (tk_idx < wrp);

    // ---------------- token loop ----------------
    reg [2:0] cst; localparam C_IDLE = 0, C_WAIT = 1, C_START = 2, C_RUN = 3, C_GAP = 4, C_FIN = 5;
    reg [15:0] step, nsteps; reg [3:0] gap;
    assign busy = working;
    assign phase = cst;

    // response byte -> escape stage -> UART
    wire send_now = tx_can & lb_v;
    wire needs_esc = ~lb_raw & ((lb == 8'hC0) | (lb == 8'hDB));
    assign tx_valid = send_now;
    assign tx_byte = esc2 ? esc2b : (needs_esc ? 8'hDB : lb);
    wire lb_consumed = send_now & (esc2 | ~needs_esc);

    integer k;
    always @(posedge clk) begin
        seq_start <= 1'b0; seq_reset <= 1'b0;
        if (rst) begin
            esc <= 0; bad <= 0; n <= 0; len <= 0; mx <= 0; ctype <= 0; cseq <= 0; lo <= 0; rcrc <= 32'hFFFFFFFF;
            idbad <= 0; over <= 0; nids <= 0; working <= 0; gst <= G_IDLE; gmode <= 0; errlen <= 0; errcode <= 0;
            gseq <= 0; glen <= 0; gi <= 0; gcrc <= 32'hFFFFFFFF; lb <= 0; lb_v <= 0; lb_raw <= 0; esc2 <= 0; esc2b <= 0;
            wrp <= 0; cst <= C_IDLE; step <= 0; nsteps <= 0; gap <= 0; seq_tok <= 0; seq_self <= 0; err_seen <= 0;
        end else begin
            // ---- RX ----
            if (esc_bad) begin esc <= 0; bad <= 1; end
            if (is_esc) esc <= 1;
            if (esc_ok) esc <= 0;
            if (dvalid) begin
                if (n != 16'hFFFF) n <= n + 16'd1;
                rcrc <= crc8(rcrc, dbyte);
                if (n == 0) ctype <= dbyte;
                if (n == 1) cseq <= dbyte;
                if (n == 2) len[7:0] <= dbyte;
                if (n == 3) len[15:8] <= dbyte;
                if (in_payload) begin
                    if (p == 0) mx[7:0] <= dbyte;
                    else if (p == 1) mx[15:8] <= dbyte;
                    else if (!p[0]) lo <= dbyte;
                    else begin
                        if (idval >= VOCAB) idbad <= 1;
                        if (ipos < MAXPOS) ids[ipos[3:0]] <= idval; else over <= 1;
                    end
                end
            end
            if (is_end) begin
                // a frame ends here (an empty frame, END END, is skipped)
                if (n != 0 || bad) begin
                    nids <= (len - 16'd2) >> 1;
                    working <= 1;
                    gseq <= {8'd0, (n >= 2) ? cseq : 8'd0};
                    if (!frame_ok) begin gmode <= 1; errcode <= 0; errlen <= 6'd25; err_seen[0] <= 1; end
                    else if (ctype != 8'h01 || len < 16'd4 || len[0] || mx == 0 || (over)) begin
                        gmode <= 1; errcode <= over ? 2'd3 : 2'd1; errlen <= over ? 6'd43 : 6'd16; err_seen[1] <= 1; end
                    else if (idbad) begin gmode <= 1; errcode <= 2; errlen <= 6'd31; err_seen[2] <= 1; end
                    else if (((len - 16'd2) >> 1) - 16'd1 + mx > MAXPOS) begin gmode <= 1; errcode <= 3; errlen <= 6'd43; err_seen[1] <= 1; end
                    else begin gmode <= 0; end
                    gst <= G_LEAD; wrp <= 0; gi <= 0;
                end
                esc <= 0; bad <= 0; n <= 0; rcrc <= 32'hFFFFFFFF; idbad <= 0; over <= 0; lo <= 0;
            end
            // ---- generator ----
            if (lb_consumed) lb_v <= 0;
            if (send_now & ~esc2 & needs_esc) begin esc2 <= 1; esc2b <= (lb == 8'hC0) ? 8'hDC : 8'hDD; end
            if (send_now & esc2) esc2 <= 0;
            if (!lb_v || lb_consumed) begin
                case (gst)
                    G_LEAD: begin lb <= 8'hC0; lb_raw <= 1; lb_v <= 1; gcrc <= 32'hFFFFFFFF; gi <= 0; gst <= G_HDR;
                                  glen <= (gmode == 1) ? {10'd0, errlen} : {mx[14:0], 1'b0};
                                  if (gmode == 0) begin cst <= C_WAIT; seq_reset <= 1; step <= 0; nsteps <= ((len - 16'd2) >> 1) - 16'd1 + mx; gap <= 0; end end
                    G_HDR: begin
                        lb_raw <= 0; lb_v <= 1;
                        case (gi[1:0])
                            2'd0: lb <= (gmode == 1) ? 8'h7F : 8'h02;
                            2'd1: lb <= gseq[7:0];
                            2'd2: lb <= glen[7:0];
                            default: lb <= glen[15:8];
                        endcase
                        gcrc <= crc8(gcrc, (gi[1:0] == 0) ? ((gmode == 1) ? 8'h7F : 8'h02) : (gi[1:0] == 1) ? gseq[7:0] : (gi[1:0] == 2) ? glen[7:0] : glen[15:8]);
                        if (gi[1:0] == 2'd3) begin gst <= G_PAY; gi <= 0; end else gi <= gi + 1;
                    end
                    G_PAY: begin
                        if (gi == glen) begin gst <= G_CRC; gi <= 0; end
                        else if (gmode == 1) begin lb <= mchar; lb_raw <= 0; lb_v <= 1; gcrc <= crc8(gcrc, mchar); gi <= gi + 1; end
                        else if (tk_have) begin
                            lb <= gi[0] ? tk_word[15:8] : tk_word[7:0]; lb_raw <= 0; lb_v <= 1;
                            gcrc <= crc8(gcrc, gi[0] ? tk_word[15:8] : tk_word[7:0]); gi <= gi + 1;
                        end
                    end
                    G_CRC: begin
                        lb <= ~gcrc >> (8 * gi[1:0]); lb_raw <= 0; lb_v <= 1;
                        if (gi[1:0] == 2'd3) begin gst <= G_END; gi <= 0; end else gi <= gi + 1;
                    end
                    G_END: begin lb <= 8'hC0; lb_raw <= 1; lb_v <= 1; gst <= G_FIN; end
                    G_FIN: if (!lb_v) begin
                        // the closing END has left; an error response needs no token loop
                        if (gmode == 1 || cst == C_IDLE) begin gst <= G_IDLE; working <= 0; end
                    end
                    default: ;
                endcase
            end
            // ---- token loop ----
            case (cst)
                C_WAIT: if (seq_init_done) begin
                            if (gap == 4'd8) begin cst <= C_START; gap <= 0; end else gap <= gap + 1;
                        end
                C_START: begin
                    seq_start <= 1; seq_tok <= (step < nids) ? ids[step[3:0]] : 16'd0; seq_self <= (step >= nids);
                    cst <= C_RUN;
                end
                C_RUN: if (seq_done) begin
                    if (step + 16'd1 >= nids) begin gtok[wrp[3:0]] <= seq_tokout; wrp <= wrp + 1; end
                    step <= step + 1;
                    if (step + 16'd1 == nsteps) cst <= C_FIN; else begin cst <= C_GAP; gap <= 0; end
                end
                C_GAP: if (gap == 4'd2) cst <= C_START; else gap <= gap + 1;
                C_FIN: cst <= C_IDLE;
                default: ;
            endcase
        end
    end
endmodule
