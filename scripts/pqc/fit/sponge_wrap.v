// Diagnosis wrapper for the sponge fit runs (notes/pqc/fit-report.md), same scheme as core_wrap.v: a 64-bit LFSR
// drives every sponge input, `start` is pulsed whenever the sponge is idle, and every output is folded into one
// parity flip-flop on a pin, so pins do not limit the design and nothing is optimized away. The LFSR bits give
// irregular input/output stalls, a varying domain byte and output length (>= 1), and `inLast` after a varying
// number of input bytes, so absorb, pad, permute and squeeze all run. For diagnosis only.
// The sponge under test is `spongeNarrowRtl` (variant A/B) or `spongeRtl` (baseline); set SPONGE at synthesis
// (yosys read_verilog -DSPONGE=spongeNarrowRtl).
`ifndef SPONGE
`define SPONGE spongeNarrowRtl
`endif
module sponge_wrap (input clk, output reg p);
  reg [63:0] lfsr = 64'h1;
  reg start = 0;
  reg [9:0] nIn = 0;
  wire inReady, outValid, done, busy;
  wire [7:0] outByte;
  wire inValid = lfsr[0] | lfsr[5];
  wire outReady = lfsr[1] | lfsr[7];
  wire inLast = inValid & inReady & (nIn[7:0] == lfsr[39:32]);
  always @(posedge clk) begin
    lfsr <= {lfsr[62:0], lfsr[63] ^ lfsr[62] ^ lfsr[60] ^ lfsr[59]};
    start <= ~busy & ~start;
    if (start) nIn <= 0; else if (inValid & inReady) nIn <= nIn + 1;
    p <= ^{inReady, outValid, outByte, done, busy};
  end
  `SPONGE sp(._gen_start(start), ._gen_ds(lfsr[23:16] | 8'h01), ._gen_outLen({6'b0, lfsr[57:50] | 8'h01, 2'b0} | {8'b0, lfsr[49:48], 6'b0}),
    ._gen_inValid(inValid), ._gen_inByte(lfsr[15:8]), ._gen_inLast(inLast), ._gen_outReady(outReady),
    .clk(clk), .rst(1'b0), .inReady(inReady), .outValid(outValid), .outByte(outByte), .done(done), .busy(busy));
endmodule
