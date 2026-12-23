// Stand-in for the Sparkle-generated `bitnetGenRealKv` (the board configuration) with the same ports, used ONLY by the I/O-boundary negative controls
// (fpga/tangNano20k/controls/run_bitnet_controls.sh): the controls change the wrapper's reset / UART logic and need a netlist in seconds
// instead of minutes.  Registers only; no function.
module bitnetGenRealKv (input _gen_startTok, input [15:0] _gen_tokIn, input _gen_selfFeed, input _gen_seqReset, input [2:0] _gen_dbgFault,
                       input [31:0] _gen_dqIn,
                       input _gen_ldSel, input _gen_ldReqV, input _gen_ldWrite, input [20:0] _gen_ldAddr, input [21:0] _gen_ldLen, input _gen_ldWValid, input [31:0] _gen_ldWData, input _gen_ldSReady,
                       input clk, input rst, output [456:0] out);
    reg [456:0] sh = 457'd0;
    always @(posedge clk) if (rst) sh <= 457'd0; else sh <= {sh[455:0], ^{_gen_startTok, _gen_tokIn, _gen_selfFeed, _gen_seqReset, _gen_dbgFault, _gen_dqIn, _gen_ldSel, _gen_ldReqV, _gen_ldWrite, _gen_ldAddr, _gen_ldLen, _gen_ldWValid, _gen_ldWData, _gen_ldSReady}};
    assign out = sh;
endmodule
