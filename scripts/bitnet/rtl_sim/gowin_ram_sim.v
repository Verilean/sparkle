// Behavioural model of the Gowin RAM16SDP4 (16 x 4 bit, asynchronous read, synchronous write) as `bitnet_link.v` instantiates it for the frame buffer.
// For RTL simulation only (the synthesis flow maps the instance to the device primitive).
module RAM16SDP4 (output [3:0] DO, input [3:0] DI, input [3:0] WAD, input WRE, input CLK, input [3:0] RAD);
    reg [3:0] mem [0:15];
    integer i; initial for (i = 0; i < 16; i = i + 1) mem[i] = 4'd0;
    always @(posedge CLK) if (WRE) mem[WAD] <= DI;
    assign DO = mem[RAD];
endmodule
