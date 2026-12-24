// SIGN frame layer for the leanSPHINCS hardware signer demo (notes/pqc/sign-demo.md). Hand-written Verilog (the
// verifier's frame layer is Sparkle-generated; this one is not). Wraps the Sparkle-generated `signerProfile`
// (official profile tied) and adds the byte frame of notes/pqc/contract.md section 5.1:
//   request:  cmd (1) || len (2, BE) || payload       response: status (1) || len (2, BE) || payload
//   cmd 0x02 KEYGEN, len 0  : TEST KEY ONLY. The seed is a constant of this file (the synthetic seed 80 81 .. 9f of
//                             the repository tests), so no seed is on the wire. Runs the keygen once (cold, about 75 M
//                             cycles), later calls only return the public key. Response: status 0, len 40, P || root.
//   cmd 0x03 SIGN,   len 40 : the message. Needs a key (status 3 otherwise). Response: status 0, len 6772, signature
//                             bytes, sent only after the whole signature exists in the signer (commit before output).
//   anything else: wrong len -> status 1, unknown cmd -> status 2 (both consume exactly len payload bytes, no compute);
//   signer error -> status 5 (attempt caps) with len 0.
// Never exposed: the seed (constant, loaded into the signer by loadEn; no read path), S/prf/secrets/sponge state. The
// outputs are the response bytes, the public key P || root and the phase/busy LEDs.
// Phases (phase output): 0 Idle, 1 Receive, 2 Compute, 3 Respond, 4 Clear (waits for the signer's buffer sweep).
module pqc_sign_frame(
    input clk, input rst,
    input in_valid, input [7:0] in_data, input out_ready,
    output in_ready, output out_valid, output [7:0] out_data,
    output busy, output done, output [2:0] phase);
    localparam [3:0] S_IDLE = 0, S_LENH = 1, S_LENL = 2, S_PAY = 3, S_DEC = 4, S_SEED = 5, S_KG = 6, S_KGW = 7,
                     S_SGW = 8, S_SGG = 9, S_SGWAIT = 10, S_HDR = 11, S_STREAM = 12, S_CLR = 13;
    reg [3:0] st; reg [7:0] cmd, lenhi, stat, dataR; reg [15:0] rem; reg [5:0] ri, si; reg [1:0] gap; reg isKg;
    wire take = in_valid & in_ready;
    assign in_ready = (st == S_IDLE) | (st == S_LENH) | (st == S_LENL) | (st == S_PAY);
    wire [15:0] fullLen = {lenhi, in_data};
    wire cmdKg = (cmd == 8'h02), cmdSg = (cmd == 8'h03);
    wire [15:0] wantLen = cmdKg ? 16'd0 : 16'd40;
    // seed: the synthetic test seed 0x80 .. 0x9f
    wire [7:0] seedByte = 8'h80 + {2'b00, si};
    // signer
    wire s_busy, s_keyValid, s_err, s_done, s_outValid, s_outLast; wire [2:0] s_errCode; wire [4:0] s_stage; wire [7:0] s_outData;
    wire [31:0] pHi, rootHi; wire [63:0] pMid, pLo, rootMid, rootLo;
    reg kgStart, signStart, loadEn, mLoadEn;
    wire [7:0] loadData = dataR;   // registered with loadEn / mLoadEn: the byte and its strobe move together
    wire s_outReady = (st == S_STREAM) & out_ready;
    signerProfile sg(.clk(clk), .rst(rst), ._gen_kgStart(kgStart), ._gen_signStart(signStart), ._gen_clr(1'b0),
        ._gen_loadEn(loadEn), ._gen_loadData(loadData), ._gen_mLoadEn(mLoadEn), ._gen_outReady(s_outReady),
        .busy(s_busy), .keyValid(s_keyValid), .err(s_err), .errCode(s_errCode), .done(s_done), .stage(s_stage),
        .outValid(s_outValid), .outData(s_outData), .outLast(s_outLast), .pHi(pHi), .pMid(pMid), .pLo(pLo),
        .rootHi(rootHi), .rootMid(rootMid), .rootLo(rootLo));
    wire [319:0] pk = {pHi, pMid, pLo, rootHi, rootMid, rootLo};
    wire [5:0] pidx = ri - 6'd3;
    wire [7:0] pkByte = pk[319 - 8*pidx -: 8];
    wire [15:0] respLen = (stat != 8'd0) ? 16'd0 : isKg ? 16'd40 : 16'd6772;
    wire [7:0] hdrByte = (ri == 6'd0) ? stat : (ri == 6'd1) ? respLen[15:8] : respLen[7:0];
    wire inHdr = (st == S_HDR);
    assign out_valid = (st == S_HDR) | ((st == S_STREAM) & s_outValid);
    assign out_data = (st == S_STREAM) ? s_outData : (ri < 6'd3) ? hdrByte : pkByte;
    wire hs = (st == S_HDR) & out_ready;
    wire hdrLast = hs & ((stat != 8'd0) ? (ri == 6'd2) : isKg & (ri == 6'd42));
    assign done = hdrLast | ((st == S_STREAM) & s_outValid & out_ready & s_outLast);
    assign busy = (st != S_IDLE);
    assign phase = (st == S_IDLE) ? 3'd0 : (st <= S_PAY) ? 3'd1 : (st == S_HDR || st == S_STREAM) ? 3'd3 : (st == S_CLR) ? 3'd4 : 3'd2;
    always @(posedge clk) begin
        kgStart <= 1'b0; signStart <= 1'b0; loadEn <= 1'b0; mLoadEn <= 1'b0;
        if (rst) begin st <= S_IDLE; cmd <= 8'd0; dataR <= 8'd0; lenhi <= 8'd0; stat <= 8'd0; rem <= 16'd0; ri <= 6'd0; si <= 6'd0; gap <= 2'd0; isKg <= 1'b0; end
        else case (st)
            S_IDLE: if (take) begin cmd <= in_data; st <= S_LENH; end
            S_LENH: if (take) begin lenhi <= in_data; st <= S_LENL; end
            S_LENL: if (take) begin
                rem <= fullLen;
                stat <= (cmdKg | cmdSg) ? ((fullLen == wantLen) ? 8'd0 : 8'd1) : 8'd2;
                st <= (fullLen == 16'd0) ? S_DEC : S_PAY;
            end
            S_PAY: if (take) begin
                rem <= rem - 16'd1;
                if (cmdSg & (stat == 8'd0)) begin mLoadEn <= 1'b1; dataR <= in_data; end
                if (rem == 16'd1) st <= S_DEC;
            end
            S_DEC: begin
                isKg <= cmdKg; ri <= 6'd0; si <= 6'd0;
                if (stat != 8'd0) st <= S_HDR;
                else if (cmdKg) st <= s_keyValid ? S_HDR : S_SEED;
                else if (!s_keyValid) begin stat <= 8'd3; st <= S_HDR; end
                else st <= S_SEED;
            end
            S_SEED: begin   // 32 bytes of the constant seed through loadEn (while the signer is idle)
                if (!s_busy) begin loadEn <= 1'b1; dataR <= seedByte; si <= si + 6'd1; if (si == 6'd31) st <= cmdKg ? S_KG : S_SGW; end
            end
            S_KG: begin kgStart <= 1'b1; gap <= 2'd2; st <= S_KGW; end
            S_KGW: if (gap != 2'd0) gap <= gap - 2'd1; else if (!s_busy) st <= S_HDR;
            S_SGW: begin signStart <= 1'b1; gap <= 2'd2; st <= S_SGG; end
            S_SGG: begin if (gap != 2'd0) gap <= gap - 2'd1; else st <= S_SGWAIT; end
            S_SGWAIT: begin
                if (s_outValid) st <= S_HDR;
                else if (s_err) begin stat <= (s_errCode == 3'd3) ? 8'd3 : 8'd5; st <= S_HDR; end
            end
            S_HDR: if (out_ready) begin
                ri <= ri + 6'd1;
                if (stat != 8'd0) begin if (ri == 6'd2) st <= S_CLR; end
                else if (isKg) begin if (ri == 6'd42) st <= S_CLR; end
                else if (ri == 6'd2) st <= S_STREAM;
            end
            S_STREAM: if (s_outValid & out_ready & s_outLast) st <= S_CLR;
            S_CLR: if (!s_busy) begin st <= S_IDLE; stat <= 8'd0; ri <= 6'd0; si <= 6'd0; end
            default: st <= S_IDLE;
        endcase
    end
endmodule
