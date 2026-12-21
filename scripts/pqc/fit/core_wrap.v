// Diagnosis wrapper for the Keccak-f core fit runs (notes/pqc/fit-report.md): a 64-bit LFSR feeds the 25 input
// lanes (rotated copies), `start` is pulsed whenever the core is idle, and every output (25 lanes, round, done)
// is folded into one parity flip-flop on a pin, so pins do not limit the design and nothing is optimized away.
// For diagnosis only; the core under test is `keccakNarrowTop` (or the baseline in the same port shape).
module core_wrap (input clk, output reg p);
  reg [63:0] lfsr = 64'h1;
  reg [7:0] cnt = 0;
  reg start = 0;
  wire [63:0] l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24;
  wire [4:0] round; wire done;
  function [63:0] rot(input [63:0] v, input integer n); rot = (v << n) | (v >> (64 - n)); endfunction
  always @(posedge clk) begin
    lfsr <= {lfsr[62:0], lfsr[63] ^ lfsr[62] ^ lfsr[60] ^ lfsr[59]};
    cnt <= cnt + 1;
    start <= (cnt == 8'd0) | done;
    p <= ^{l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, round, done};
  end
  keccakNarrowTop core(._gen_start(start),
    ._gen_i0(lfsr), ._gen_i1(rot(lfsr, 1)), ._gen_i2(rot(lfsr, 2)), ._gen_i3(rot(lfsr, 3)), ._gen_i4(rot(lfsr, 4)),
    ._gen_i5(rot(lfsr, 5)), ._gen_i6(rot(lfsr, 6)), ._gen_i7(rot(lfsr, 7)), ._gen_i8(rot(lfsr, 8)), ._gen_i9(rot(lfsr, 9)),
    ._gen_i10(rot(lfsr, 10)), ._gen_i11(rot(lfsr, 11)), ._gen_i12(rot(lfsr, 12)), ._gen_i13(rot(lfsr, 13)),
    ._gen_i14(rot(lfsr, 14)), ._gen_i15(rot(lfsr, 15)), ._gen_i16(rot(lfsr, 16)), ._gen_i17(rot(lfsr, 17)),
    ._gen_i18(rot(lfsr, 18)), ._gen_i19(rot(lfsr, 19)), ._gen_i20(rot(lfsr, 20)), ._gen_i21(rot(lfsr, 21)),
    ._gen_i22(rot(lfsr, 22)), ._gen_i23(rot(lfsr, 23)), ._gen_i24(rot(lfsr, 24)), .clk(clk), .rst(1'b0),
    .l0(l0), .l1(l1), .l2(l2), .l3(l3), .l4(l4), .l5(l5), .l6(l6), .l7(l7), .l8(l8), .l9(l9), .l10(l10),
    .l11(l11), .l12(l12), .l13(l13), .l14(l14), .l15(l15), .l16(l16), .l17(l17), .l18(l18), .l19(l19),
    .l20(l20), .l21(l21), .l22(l22), .l23(l23), .l24(l24), .round(round), .done(done));
endmodule
