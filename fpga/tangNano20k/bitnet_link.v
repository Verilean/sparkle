// Host link of the BitNet board top (notes/bitnet-tang20k/board-top.md): SLIP deframer + CRC-32 check, PROMPT parser,
// token loop control, GENERATED / ERROR frame builder with SLIP escaping and CRC-32.  Hand-written Verilog (the wrapper style of
// pqc_top.v); the wire format is that of notes/bitnet-tang20k/generate/pc_host.py:
//   END(C0) type(1) seq(1) n(2,LE) payload(n) crc32(4,LE; IEEE, over type..payload) END(C0); ESC DB: C0 -> DB DC, DB -> DB DD
//   type 01 PROMPT   payload max_new(2,LE) then 2-byte LE ids         type 02 GENERATED  payload 2-byte LE ids (the newly generated ones)
//   type 7F ERROR    payload ASCII
//   model loader (SDRAM word address = 32-bit word index, all counts in 32-bit words, little-endian words; the SDRAM range is 2^21 words):
//     type 10 LOAD      payload addr(4,LE) then n words (n = 8, 16, 24 or 32; addr multiple of 8; addr + n <= 2^21)   -> type 11 LOADED   addr(4) n(4)
//     type 12 CHECK     payload addr(4) n(4)  (n multiple of 8, n >= 8, addr multiple of 8, addr + n <= 2^21)       -> type 13 CHECKSUM addr(4) n(4) crc(4)
//                       crc = IEEE CRC-32 (zlib.crc32) over the 4n bytes of the range, read back from the SDRAM by the FPGA
//     type 14 READBACK  payload addr(4) n(4)  (n = 8, 16, 24 or 32, addr multiple of 8)                             -> type 15 DATA     addr(4) then n words
//   A LOAD is written to the SDRAM only after its frame CRC has been checked (the frame is buffered); the response is sent after the controller
//   has taken the whole burst sequence.  A loader frame is only accepted while no generation is running (the link serves one request at a time).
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
    output busy, output [2:0] phase, output reg [3:0] err_seen,  // status for the LEDs
    // loader port of the SDRAM controller (genTopL): sel = the loader owns the controller's request / write-data / stream-ready inputs
    output reg ld_sel, output reg ld_req_v, output reg ld_write, output [20:0] ld_addr, output [21:0] ld_len, output [31:0] ld_wdata, output ld_wvalid, output reg ld_sready,
    input ld_req_ready, input ld_wtake, input ld_svalid, input [31:0] ld_sdata, input ld_done
);
    localparam IW = $clog2(MAXPOS);    // index width of the id / generated-token memories (all MAXPOS entries are used)
    localparam [31:0] CRC_RESIDUE = 32'hDEBB20E3;   // CRC register after a message followed by its own CRC (little-endian)
    function [31:0] crc32w(input [31:0] c, input [31:0] w);   // CRC-32 register update with a little-endian 32-bit word
        begin crc32w = crc8(crc8(crc8(crc8(c, w[7:0]), w[15:8]), w[23:16]), w[31:24]); end
    endfunction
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
    // loader frames: address, word count, 32-word buffer in four byte lanes (LOAD data in, READBACK data out)
    reg [31:0] laddr, lnw; 
    wire is_ld = (ctype == 8'h10), is_ck = (ctype == 8'h12), is_rb = (ctype == 8'h14);
    reg [2:0] lst;  localparam L_IDLE = 0, L_REQ = 1, L_WR = 2, L_RD = 3, L_FIN = 4;   // loader sequence
    reg [1:0] ltype;                             // 0 LOAD, 1 CHECK, 2 READBACK (the request being served)
    reg [22:0] lcnt; reg [31:0] lcrc;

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
    wire [15:0] q = p - 16'd4;                   // LOAD data byte index (valid for p >= 4)
    wire [15:0] ldw = (len - 16'd4) >> 2;        // LOAD: words in the frame
    wire [31:0] lend = laddr + (is_ld ? {16'd0, ldw} : lnw);   // first word after the range (32 bit; the range check excludes wrap-around)
    wire [15:0] idval = {dbyte, lo};
    wire frame_ok = ~bad & (n == len + 16'd8) & (rcrc == CRC_RESIDUE);

    // ---------------- response generator ----------------
    reg [2:0] gst;  localparam G_IDLE = 0, G_LEAD = 1, G_HDR = 2, G_PAY = 3, G_CRC = 4, G_END = 5, G_FIN = 6;
    reg [1:0] gmode;                              // 0 GENERATED, 1 ERROR, 2 loader response
    reg [5:0] errlen; reg [2:0] errcode;
    reg [15:0] gseq; reg [15:0] glen; reg [15:0] gi; reg [31:0] gcrc;
    reg [7:0] lb; reg lb_v, lb_raw; reg esc2; reg [7:0] esc2b;
    reg [15:0] gtok [0:MAXPOS-1]; reg [15:0] wrp;   // generated ids and how many are stored
    // fixed error texts (the strings of the simulation driver)
    wire [8*25-1:0] m0 = "bad frame (length or CRC)";
    wire [8*16-1:0] m1 = "bad PROMPT frame";
    wire [8*31-1:0] m2 = "token id outside the vocabulary";
    wire [8*43-1:0] m3 = "prompt + generation exceed the KV positions";
    wire [8*36-1:0] m4 = "bad loader frame (size or alignment)";
    wire [8*30-1:0] m5 = "loader range outside the SDRAM";
    reg [7:0] mchar;
    always @* case (errcode)
        3'd0: mchar = m0[8*(24 - gi[5:0]) +: 8];
        3'd1: mchar = m1[8*(15 - gi[5:0]) +: 8];
        3'd2: mchar = m2[8*(30 - gi[5:0]) +: 8];
        3'd4: mchar = m4[8*(35 - gi[5:0]) +: 8];
        3'd5: mchar = m5[8*(29 - gi[5:0]) +: 8];
        default: mchar = m3[8*(42 - gi[5:0]) +: 8];
    endcase
    wire [15:0] tk_idx = gi >> 1;
    wire [15:0] tk_word = gtok[tk_idx[IW-1:0]];
    wire tk_have = (tk_idx < wrp);
    // loader response payload byte for index gi (see the frame table at the top)
    wire [15:0] gq = gi - 16'd4;
    reg [7:0] lbyte;
    always @* begin
        if (gi < 16'd4) lbyte = laddr[{gi[1:0], 3'b000} +: 8];
        else if (ltype == 2'd2) lbyte = lane_rd[{gq[1:0], 3'b000} +: 8];
        else if (gi < 16'd8) lbyte = lnw[{gi[1:0], 3'b000} +: 8];
        else lbyte = ~lcrc >> {gi[1:0], 3'b000};
    end
    wire [7:0] rtype = (gmode == 2'd1) ? 8'h7F : (gmode == 2'd2) ? ((ltype == 2'd0) ? 8'h11 : (ltype == 2'd1) ? 8'h13 : 8'h15) : 8'h02;
    // the byte of the response that enters the response CRC (header byte, error text, loader response byte or generated token byte): ONE crc8 network
    wire [7:0] gcb = (gst == G_HDR) ? ((gi[1:0] == 0) ? rtype : (gi[1:0] == 1) ? gseq[7:0] : (gi[1:0] == 2) ? glen[7:0] : glen[15:8])
                   : (gmode == 2'd1) ? mchar : (gmode == 2'd2) ? lbyte : (gi[0] ? tk_word[15:8] : tk_word[7:0]);
    wire [15:0] ldrlen = (ltype == 2'd2) ? ({lnw[5:0], 2'b00} + 16'd4) : (ltype == 2'd1) ? 16'd12 : 16'd8;
    // loader frame checks (valid frame, type 10 / 12 / 14)
    wire [15:0] l4 = len - 16'd4;
    wire ld_size_ok = is_ld ? ((len >= 16'd36) & (len <= 16'd132) & (l4[4:0] == 5'd0)) : ((len == 16'd8) & (lnw[2:0] == 3'd0) & (lnw != 32'd0) & (~is_rb | (lnw <= 32'd32)));
    wire ld_range_ok = (laddr[31:21] == 11'd0) & (is_ld | (lnw[31:22] == 10'd0)) & (lend <= 32'h200000);
    assign ld_addr = laddr[20:0];
    assign ld_len = lnw[21:0];
    // the 32-word frame buffer: 16 RAM16SDP4 (asynchronous read, synchronous write) instead of 1,024 flip-flops with 32:1 read multiplexers
    // (integration.md section 4: the flip-flop version cost about 2,900 LUT4 and kept the board top from fitting).  One write port (LOAD data byte from the
    // UART, or the word read back from the SDRAM) and one read port (the word of the burst being written, or the word of the READBACK response).
    wire lane_rx_we = dvalid & in_payload & (ctype != 8'h01) & ~(p < 16'd4) & is_ld & (q < 16'd128);
    wire lane_sd_we = (lst == L_RD) & ld_svalid & (ltype != 2'd1);
    wire [4:0] lane_wa = lane_sd_we ? lcnt[4:0] : q[6:2];
    wire [31:0] lane_wd = lane_sd_we ? ld_sdata : {4{dbyte}};
    wire [3:0] lane_bsel = lane_sd_we ? 4'b1111 : (4'b0001 << q[1:0]);
    wire [4:0] lane_ra = (lst == L_WR) ? lcnt[4:0] : gq[6:2];
    wire [31:0] lane_rd;
    genvar gl;
    generate for (gl = 0; gl < 8; gl = gl + 1) begin : lanecell
        wire [3:0] d0, d1;
        RAM16SDP4 m0 (.DO(d0), .DI(lane_wd[4*gl +: 4]), .WAD(lane_wa[3:0]), .WRE((lane_rx_we | lane_sd_we) & lane_bsel[gl/2] & ~lane_wa[4]), .CLK(clk), .RAD(lane_ra[3:0]));
        RAM16SDP4 m1 (.DO(d1), .DI(lane_wd[4*gl +: 4]), .WAD(lane_wa[3:0]), .WRE((lane_rx_we | lane_sd_we) & lane_bsel[gl/2] & lane_wa[4]), .CLK(clk), .RAD(lane_ra[3:0]));
        assign lane_rd[4*gl +: 4] = lane_ra[4] ? d1 : d0;
    end endgenerate
    assign ld_wdata = lane_rd;
    // write data valid: only for the words of the burst sequence (the controller's write FIFO takes a word on valid & ready; legacy mode takes it on ready)
    assign ld_wvalid = (lst == L_WR) & ld_write & (lcnt < lnw[22:0]);
    wire ld_take = ld_wvalid & ld_wtake;       // ld_wtake = the controller's wReady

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

    integer k; reg ldgo;
    always @(posedge clk) begin
        seq_start <= 1'b0; seq_reset <= 1'b0;
        if (rst) begin
            esc <= 0; bad <= 0; n <= 0; len <= 0; mx <= 0; ctype <= 0; cseq <= 0; lo <= 0; rcrc <= 32'hFFFFFFFF;
            idbad <= 0; over <= 0; nids <= 0; working <= 0; gst <= G_IDLE; gmode <= 0; errlen <= 0; errcode <= 0;
            gseq <= 0; glen <= 0; gi <= 0; gcrc <= 32'hFFFFFFFF; lb <= 0; lb_v <= 0; lb_raw <= 0; esc2 <= 0; esc2b <= 0;
            wrp <= 0; cst <= C_IDLE; step <= 0; nsteps <= 0; gap <= 0; seq_tok <= 0; seq_self <= 0; err_seen <= 0;
            laddr <= 0; lnw <= 0; lst <= L_IDLE; ltype <= 0; lcnt <= 0; lcrc <= 32'hFFFFFFFF; ld_sel <= 0; ld_req_v <= 0; ld_write <= 0; ld_sready <= 0;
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
                    if (ctype == 8'h01) begin
                        if (p == 0) mx[7:0] <= dbyte;
                        else if (p == 1) mx[15:8] <= dbyte;
                        else if (!p[0]) lo <= dbyte;
                        else begin
                            if (idval >= VOCAB) idbad <= 1;
                            if (ipos < MAXPOS) ids[ipos[IW-1:0]] <= idval; else over <= 1;
                        end
                    end else if (p < 16'd4) laddr[{p[1:0], 3'b000} +: 8] <= dbyte;
                    else if (is_ld) begin end   // (a LOAD data byte goes to the frame buffer, `lane_rx_we`)
                    else if ((is_ck | is_rb) & (p < 16'd8)) lnw[{p[1:0], 3'b000} +: 8] <= dbyte;
                end
            end
            if (is_end) begin
                // a frame ends here (an empty frame, END END, is skipped)
                ldgo = 0;
                if (n != 0 || bad) begin
                    nids <= (len - 16'd2) >> 1;
                    working <= 1;
                    gseq <= {8'd0, (n >= 2) ? cseq : 8'd0};
                    if (!frame_ok) begin gmode <= 1; errcode <= 3'd0; errlen <= 6'd25; err_seen[0] <= 1; end
                    else if (is_ld | is_ck | is_rb) begin
                        if (!ld_size_ok | (laddr[2:0] != 3'd0)) begin gmode <= 1; errcode <= 3'd4; errlen <= 6'd36; err_seen[1] <= 1; end
                        else if (!ld_range_ok) begin gmode <= 1; errcode <= 3'd5; errlen <= 6'd30; err_seen[1] <= 1; end
                        else begin   // accepted: the loader sequence runs first, the response generator starts when it is finished
                            gmode <= 2; ltype <= is_ld ? 2'd0 : is_ck ? 2'd1 : 2'd2; if (is_ld) lnw <= {16'd0, ldw};
                            lst <= L_REQ; lcnt <= 0; lcrc <= 32'hFFFFFFFF; ld_sel <= 1; ld_req_v <= 1; ld_write <= is_ld; ld_sready <= ~is_ld;
                            ldgo = 1;
                        end
                    end
                    else if (ctype != 8'h01 || len < 16'd4 || len[0] || mx == 0 || (over)) begin
                        gmode <= 1; errcode <= over ? 3'd3 : 3'd1; errlen <= over ? 6'd43 : 6'd16; err_seen[1] <= 1; end
                    else if (idbad) begin gmode <= 1; errcode <= 3'd2; errlen <= 6'd31; err_seen[2] <= 1; end
                    else if (((len - 16'd2) >> 1) - 16'd1 + mx > MAXPOS) begin gmode <= 1; errcode <= 3'd3; errlen <= 6'd43; err_seen[1] <= 1; end
                    else begin gmode <= 0; end
                    if (!ldgo) gst <= G_LEAD;
                    wrp <= 0; gi <= 0;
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
                                  glen <= (gmode == 2'd1) ? {10'd0, errlen} : (gmode == 2'd2) ? ldrlen : {mx[14:0], 1'b0};
                                  if (gmode == 0) begin cst <= C_WAIT; seq_reset <= 1; step <= 0; nsteps <= ((len - 16'd2) >> 1) - 16'd1 + mx; gap <= 0; end end
                    G_HDR: begin
                        lb_raw <= 0; lb_v <= 1;
                        case (gi[1:0])
                            2'd0: lb <= rtype;
                            2'd1: lb <= gseq[7:0];
                            2'd2: lb <= glen[7:0];
                            default: lb <= glen[15:8];
                        endcase
                        gcrc <= crc8(gcrc, gcb);
                        if (gi[1:0] == 2'd3) begin gst <= G_PAY; gi <= 0; end else gi <= gi + 1;
                    end
                    G_PAY: begin
                        if (gi == glen) begin gst <= G_CRC; gi <= 0; end
                        else if (gmode == 1) begin lb <= mchar; lb_raw <= 0; lb_v <= 1; gcrc <= crc8(gcrc, gcb); gi <= gi + 1; end
                        else if (gmode == 2) begin lb <= lbyte; lb_raw <= 0; lb_v <= 1; gcrc <= crc8(gcrc, gcb); gi <= gi + 1; end
                        else if (tk_have) begin
                            lb <= gi[0] ? tk_word[15:8] : tk_word[7:0]; lb_raw <= 0; lb_v <= 1;
                            gcrc <= crc8(gcrc, gcb); gi <= gi + 1;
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
            // ---- loader sequence (LOAD / CHECK / READBACK) ----
            case (lst)
                L_REQ: if (ld_req_v & ld_req_ready) begin ld_req_v <= 0; lcnt <= 0; lst <= ld_write ? L_WR : L_RD; end
                L_WR: begin
                    if (ld_take) lcnt <= lcnt + 23'd1;
                    if ((lcnt == lnw[22:0]) & ld_done & ~ld_take) lst <= L_FIN;
                end
                L_RD: begin
                    if (ld_svalid) begin
                        lcnt <= lcnt + 23'd1;
                        if (ltype == 2'd1) lcrc <= crc32w(lcrc, ld_sdata);
                        // (a READBACK word goes to the frame buffer, `lane_sd_we`)
                    end
                    if ((lcnt == lnw[22:0]) & ld_done) lst <= L_FIN;
                end
                L_FIN: begin ld_sel <= 0; ld_sready <= 0; ld_write <= 0; gst <= G_LEAD; lst <= L_IDLE; end
                default: ;
            endcase
            // ---- token loop ----
            case (cst)
                C_WAIT: if (seq_init_done) begin
                            if (gap == 4'd8) begin cst <= C_START; gap <= 0; end else gap <= gap + 1;
                        end
                C_START: begin
                    seq_start <= 1; seq_tok <= (step < nids) ? ids[step[IW-1:0]] : 16'd0; seq_self <= (step >= nids);
                    cst <= C_RUN;
                end
                C_RUN: if (seq_done) begin
                    if (step + 16'd1 >= nids) begin gtok[wrp[IW-1:0]] <= seq_tokout; wrp <= wrp + 1; end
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
