// Diagnosis wrapper for the keygen unit fit run (notes/pqc/keygen-report.md), same scheme as core_wrap.v: a 64-bit
// LFSR drives the inputs and every output (busy, done, stage, P, root, rdData) is folded into one parity flip-flop on
// a pin, so pins do not limit the design. After a 32-byte seed load (LFSR bytes) `start` is pulsed whenever the
// unit is idle; the read port (level, index, byte) follows the LFSR the whole time, so the kept array is read as
// well as written. For diagnosis only. The unit under test is `keygenTop` (Tests/PQC/KeygenHWNarrowVerilog.lean,
// the narrow Keccak core).
// LIMIT: b is wired to the constant 4'd2 (also under reset), so a synthesis result of this wrapper is a b = 2
// result: logic that depends on b may have been constant-propagated away. It says nothing about b = 10 or a
// variable b. The wrapper was changed after the recorded run in comments only (the sha256 in the report is the
// one of the file used for that run).
module keygen_wrap (input clk, output reg p);
  reg [63:0] lfsr = 64'h1;
  reg [5:0] ld = 0;
  reg start = 0;
  reg loadEn = 0;
  wire busy, done;
  wire [5:0] stage;
  wire [63:0] pLo, pMid, rootLo, rootMid;
  wire [31:0] pHi, rootHi;
  wire [7:0] rdData;
  always @(posedge clk) begin
    lfsr <= {lfsr[62:0], lfsr[63] ^ lfsr[62] ^ lfsr[60] ^ lfsr[59]};
    if (ld != 6'd40) ld <= ld + 1;
    loadEn <= (ld < 6'd32);
    start <= (ld == 6'd36) | done;
    p <= ^{busy, done, stage, pLo, pMid, pHi, rootLo, rootMid, rootHi, rdData};
  end
  keygenTop u(._gen_start(start), ._gen_bIn(4'd2), ._gen_loadEn(loadEn), ._gen_loadData(lfsr[15:8]),
    ._gen_rdLevel(lfsr[24:20] % 5'd15), ._gen_rdIdx(lfsr[39:30]), ._gen_rdByte(lfsr[44:40]),
    .clk(clk), .rst(1'b0), .busy(busy), .done(done), .stage(stage), .pLo(pLo), .pMid(pMid), .pHi(pHi),
    .rootLo(rootLo), .rootMid(rootMid), .rootHi(rootHi), .rdData(rdData));
endmodule
