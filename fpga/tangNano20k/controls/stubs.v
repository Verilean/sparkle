// Stubs for the bounded reset control (reset_tb.v): the board wrapper is simulated with the PLL and
// the Sparkle core replaced. Not synthesised.
module rPLL #(parameter FCLKIN = "27.0", parameter DEVICE = "", parameter DYN_IDIV_SEL = "false",
    parameter IDIV_SEL = 0, parameter DYN_FBDIV_SEL = "false", parameter FBDIV_SEL = 0,
    parameter DYN_ODIV_SEL = "false", parameter ODIV_SEL = 0, parameter PSDA_SEL = "0000",
    parameter DYN_DA_EN = "false", parameter DUTYDA_SEL = "1000", parameter CLKOUT_FT_DIR = 1'b1,
    parameter CLKOUTP_FT_DIR = 1'b1, parameter CLKOUT_DLY_STEP = 0, parameter CLKOUTP_DLY_STEP = 0,
    parameter CLKFB_SEL = "internal", parameter CLKOUT_BYPASS = "false",
    parameter CLKOUTP_BYPASS = "false", parameter CLKOUTD_BYPASS = "false", parameter DYN_SDIV_SEL = 2,
    parameter CLKOUTD_SRC = "CLKOUT", parameter CLKOUTD3_SRC = "CLKOUT")
  (output CLKOUT, output LOCK, output CLKOUTP, output CLKOUTD, output CLKOUTD3, input CLKIN,
   input CLKFB, input RESET, input RESET_P, input [5:0] FBDSEL, input [5:0] IDSEL, input [5:0] ODSEL,
   input [3:0] PSDA, input [3:0] FDLY, input [3:0] DUTYDA);
  assign CLKOUT = CLKIN;           // the test bench drives the divided clock directly
  assign LOCK = reset_tb.lock_in;  // LOCK is a test-bench input
endmodule

module matVecBoardTop(input clk, input rst, input _gen_rxLine, input [15:0] _gen_bitDiv,
    input [15:0] _gen_idleLimit, output txLine, output [3:0] state, output weightsValid,
    output resultValid);
  assign txLine = 1'b1;
  assign state = 4'd0;
  assign weightsValid = 1'b0;
  assign resultValid = 1'b0;
endmodule
