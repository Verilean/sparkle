// Behavioural model of the Gowin MULT18X18 as the flow of synth_fit.sh instantiates it (AREG = BREG = OUT_REG = PIPE_REG = 0):
// DOUT = (ASIGN ? signed A : unsigned A) * (BSIGN ? signed B : unsigned B), 36 bit.  For simulation of a mapped netlist only.
module MULT18X18 (input [17:0] A, SIA, B, SIB, input ASIGN, BSIGN, ASEL, BSEL, CE, CLK, RESET, output [35:0] DOUT, output [17:0] SOA, SOB);
	parameter AREG = 1'b0, BREG = 1'b0, OUT_REG = 1'b0, PIPE_REG = 1'b0, ASIGN_REG = 1'b0, BSIGN_REG = 1'b0, SOA_REG = 1'b0;
	parameter MULT_RESET_MODE = "SYNC";
	wire signed [36:0] a = ASIGN ? {{19{A[17]}}, A} : {19'b0, A};
	wire signed [36:0] b = BSIGN ? {{19{B[17]}}, B} : {19'b0, B};
	wire signed [36:0] p = a * b;
	assign DOUT = p[35:0];
	assign SOA = A;
	assign SOB = B;
endmodule
