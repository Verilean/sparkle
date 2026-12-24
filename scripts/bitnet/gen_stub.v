// Stand-in for the Sparkle-generated `bitnetGenRealKv` (the board configuration) with the input ports and the output ports that `bitnet_top.v` connects (by name), used ONLY by the I/O-boundary negative controls
// (fpga/tangNano20k/controls/run_bitnet_controls.sh): the controls change the wrapper's reset / UART logic and need a netlist in seconds
// instead of minutes.  Registers only; no function.
module bitnetGenRealKv (input _gen_startTok, input [15:0] _gen_tokIn, input _gen_selfFeed, input _gen_seqReset, input [2:0] _gen_dbgFault,
                       input [31:0] _gen_dqIn,
                       input _gen_ldSel, input _gen_ldReqV, input _gen_ldWrite, input [20:0] _gen_ldAddr, input [21:0] _gen_ldLen, input _gen_ldWValid, input [31:0] _gen_ldWData, input _gen_ldSReady,
                       input clk, input rst,
                       output seq_tokV, output [15:0] seq_tokOut,
                       output sdram_initDone, output sdram_dqOe, output [2:0] sdram_cmd, output [1:0] sdram_ba, output [10:0] sdram_addr, output [31:0] sdram_dqOut,
                       output sdram_reqReady, output sdram_wReady, output sdram_sValid, output [31:0] sdram_sData, output sdram_done, output [1:0] bind_status);
    localparam W = 1 + 16 + 1 + 1 + 3 + 2 + 11 + 32 + 1 + 1 + 1 + 32 + 1 + 2;
    reg [W-1:0] sh = {W{1'b0}};
    always @(posedge clk) if (rst) sh <= {W{1'b0}}; else sh <= {sh[W-2:0], ^{_gen_startTok, _gen_tokIn, _gen_selfFeed, _gen_seqReset, _gen_dbgFault, _gen_dqIn, _gen_ldSel, _gen_ldReqV, _gen_ldWrite, _gen_ldAddr, _gen_ldLen, _gen_ldWValid, _gen_ldWData, _gen_ldSReady}};
    assign {seq_tokV, seq_tokOut, sdram_initDone, sdram_dqOe, sdram_cmd, sdram_ba, sdram_addr, sdram_dqOut, sdram_reqReady, sdram_wReady, sdram_sValid, sdram_sData, sdram_done, bind_status} = sh;
endmodule
