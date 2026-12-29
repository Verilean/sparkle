// Maps the 18x18 multiplier cells produced by yosys' mul2dsp onto the Gowin MULT18X18 primitive (combinational, no
// internal registers: AREG = BREG = OUT_REG = 0).  Used by scripts/bitnet/synth_fit.ys.
(* techmap_celltype = "$__MUL18X18" *)
module _gowin_mul18x18 (A, B, Y);
	parameter A_SIGNED = 0;
	parameter B_SIGNED = 0;
	parameter A_WIDTH = 18;
	parameter B_WIDTH = 18;
	parameter Y_WIDTH = 36;
	input [A_WIDTH-1:0] A;
	input [B_WIDTH-1:0] B;
	output [Y_WIDTH-1:0] Y;
	wire [35:0] dout;
	wire [17:0] a18 = A_SIGNED ? {{(18-A_WIDTH){A[A_WIDTH-1]}}, A} : {{(18-A_WIDTH){1'b0}}, A};
	wire [17:0] b18 = B_SIGNED ? {{(18-B_WIDTH){B[B_WIDTH-1]}}, B} : {{(18-B_WIDTH){1'b0}}, B};
	MULT18X18 #(.AREG(1'b0), .BREG(1'b0), .OUT_REG(1'b0), .PIPE_REG(1'b0), .ASIGN_REG(1'b0), .BSIGN_REG(1'b0), .SOA_REG(1'b0)) _TECHMAP_REPLACE_ (
		.A(a18), .B(b18), .SIA(18'b0), .SIB(18'b0), .ASIGN(A_SIGNED[0]), .BSIGN(B_SIGNED[0]),
		.ASEL(1'b0), .BSEL(1'b0), .CE(1'b1), .CLK(1'b0), .RESET(1'b0), .DOUT(dout));
	assign Y = dout[Y_WIDTH-1:0];
endmodule
