// Fit / timing wrapper for place-and-route of the generated sequencer top (`bitnetGenRealKv`) WITHOUT the board pins: the data inputs are a
// serially loaded shift register, every output bit is XOR-reduced into one registered pin, so that all logic stays and only four pins are
// needed (scripts/bitnet/fit.cst).  Not the board top (that is bitnet_top.v).
module fit_top (input clk, input rst, input din, output y);
    reg [56:0] sh;
    always @(posedge clk) sh <= {sh[55:0], din};
    wire [456:0] o;
    bitnetGenRealKv g (.clk(clk), .rst(rst), ._gen_startTok(sh[0]), ._gen_tokIn(sh[16:1]), ._gen_selfFeed(sh[17]), ._gen_seqReset(sh[18]),
                       ._gen_dbgFault(3'b000), ._gen_dqIn(sh[56:25]),
                       ._gen_ldSel(1'b0), ._gen_ldReqV(1'b0), ._gen_ldWrite(1'b0), ._gen_ldAddr(21'd0), ._gen_ldLen(22'd0), ._gen_ldWValid(1'b0), ._gen_ldWData(32'd0), ._gen_ldSReady(1'b0), .out(o));
    reg r;
    // the bits bitnet_top.v uses of the sequencer top: token / done 44..60, SDRAM controller 229..282, binding status flags 362..363
    always @(posedge clk) r <= (^o[60:44]) ^ o[229] ^ (^o[282:230]) ^ (^o[363:362]);
    assign y = r;
endmodule
