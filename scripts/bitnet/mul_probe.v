// Multiplier shapes of the BitNet datapath as the generator emits them (zero-extended operands, truncated product), each registered.
// Used by scripts/bitnet/dsp_equiv.sh as a control that the DSP mapping preserves every shape (and that a broken mapping is caught).
module mul_probe (
    input logic [19:0] a20, input logic [19:0] b20, input logic [39:0] a40, input logic [15:0] b16,
    input logic [31:0] a32, input logic [17:0] b18, input logic [13:0] a14, input logic [47:0] b48, input logic [14:0] a15, input logic [14:0] b15,
    input logic clk, input logic rst, output logic [333:0] out);
    logic [39:0] p1; logic [55:0] p2; logic [49:0] p3; logic [61:0] p4; logic [29:0] p5; logic [63:0] p6; logic [31:0] p7;
    wire [39:0] au = {20'd0, a20}, bu = {20'd0, b20};
    wire [55:0] cu = {16'd0, a40}, du = {40'd0, b16};
    wire [49:0] eu = {18'd0, a32}, fu = {32'd0, b18};
    wire [61:0] gu = {48'd0, a14}, hu = {14'd0, b48};
    always_ff @(posedge clk) begin
        if (rst) begin p1 <= 0; p2 <= 0; p3 <= 0; p4 <= 0; p5 <= 0; p6 <= 0; p7 <= 0; end
        else begin
            p1 <= au * bu - (a20[19] ? (bu << 20) : 40'd0);                     // signed 20 x unsigned 20
            p2 <= cu * du - (a40[39] ? (du << 40) : 56'd0);                     // signed 40 x unsigned 16
            p3 <= eu * fu - (a32[31] ? (fu << 32) : 50'd0);                     // signed 32 x unsigned 18
            p4 <= gu * hu;                                                      // unsigned 14 x 48
            p5 <= {15'd0, a15} * {15'd0, b15};                                  // unsigned 15 x 15
            p6 <= {{32{a32[31]}}, a32} * {{32{b16[15]}}, b16, 16'd0};           // raw signed-extended 64-bit shape
            p7 <= $signed(a15) * $signed(b15);                                  // verilog signed
        end
    end
    assign out = {p7, p6, p5, p4, p3, p2, p1};
endmodule
