// Stand-in for the Sparkle-generated `bitnetGenSmall` / `bitnetGenReal` with the same ports, used ONLY by the I/O-boundary negative controls
// (fpga/tangNano20k/controls/run_bitnet_controls.sh): the controls change the wrapper's reset / UART logic and need a netlist in seconds
// instead of minutes.  Registers only; no function.
module bitnetGenSmall (input _gen_startTok, input [15:0] _gen_tokIn, input _gen_selfFeed, input _gen_seqReset, input [2:0] _gen_dbgFault,
                       input [31:0] _gen_dqIn, input clk, input rst, output [363:0] out);
    reg [363:0] sh = 364'd0;
    always @(posedge clk) if (rst) sh <= 364'd0; else sh <= {sh[362:0], ^{_gen_startTok, _gen_tokIn, _gen_selfFeed, _gen_seqReset, _gen_dbgFault, _gen_dqIn}};
    assign out = sh;
endmodule
