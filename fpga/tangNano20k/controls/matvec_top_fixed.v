// CONTROL VARIANT for scripts/fpga/io_boundary.py (notes/fpga/io-boundary-plan.md §3): fixed reset (LOCK + button synchronised, registered); C3 and C4 must PASS; proposed wrapper fix.
// Not a board design.
// Tang Nano 20K ternary matrix-vector unit (notes/tang20k/bitlinear-plan.md).
// The Sparkle-generated `matVecBoardTop` (GenMatVecSynth.lean) holds the UART,
// the frame protocol and the 64x64 core; this wrapper adds the clock, reset and pins.
//   clock : rPLL 27 MHz -> 13.5 MHz (the signer's known-good setting)
//   UART  : 115200 8-N-1, bitDiv = 116; RX pin 70, TX pin 69 (BL616 bridge)
//   reset : power-on counter, or the button on pin 88 (low = reset)
//   leds  : active low; led[0] weights valid, led[1] result valid, led[5:2] protocol state
module matvec_top(
    input  clk, input rst,
    input  uart_rx_line,
    output uart_tx,
    output [5:0] led
);
    wire clk_div, lock;
    rPLL #(.FCLKIN("27.0"),.DEVICE("GW2AR-18C"),.DYN_IDIV_SEL("false"),.IDIV_SEL(1),
        .DYN_FBDIV_SEL("false"),.FBDIV_SEL(0),.DYN_ODIV_SEL("false"),.ODIV_SEL(64),
        .PSDA_SEL("0000"),.DYN_DA_EN("false"),.DUTYDA_SEL("1000"),.CLKOUT_FT_DIR(1'b1),
        .CLKOUTP_FT_DIR(1'b1),.CLKOUT_DLY_STEP(0),.CLKOUTP_DLY_STEP(0),.CLKFB_SEL("internal"),
        .CLKOUT_BYPASS("false"),.CLKOUTP_BYPASS("false"),.CLKOUTD_BYPASS("false"),
        .DYN_SDIV_SEL(2),.CLKOUTD_SRC("CLKOUT"),.CLKOUTD3_SRC("CLKOUT")
    ) pll (.CLKOUT(clk_div),.LOCK(lock),.CLKOUTP(),.CLKOUTD(),.CLKOUTD3(),.CLKIN(clk),
        .CLKFB(1'b0),.RESET(1'b0),.RESET_P(1'b0),.FBDSEL(6'b0),.IDSEL(6'b0),.ODSEL(6'b0),
        .PSDA(4'b0),.FDLY(4'b0),.DUTYDA(4'b0));

    reg [9:0] rc = 10'd0; reg por = 1'b1;
    always @(posedge clk_div) begin if (rc != 10'd1023) rc <= rc + 10'd1; por <= (rc < 10'd300); end

    reg [1:0] rxsync = 2'b11;
    always @(posedge clk_div) rxsync <= {rxsync[0], uart_rx_line};

    // Reset template (notes/fpga/io-boundary-plan.md §2.2 C4): LOCK and the button (active low)
    // through two flip-flops each, combined with POR in one registered reset.
    reg [1:0] lock_s = 2'b00;
    always @(posedge clk_div) lock_s <= {lock_s[0], lock};
    reg [1:0] btn_s = 2'b11;
    always @(posedge clk_div) btn_s <= {btn_s[0], rst};
    reg rst_core = 1'b1;
    always @(posedge clk_div) rst_core <= ~lock_s[1] | por | ~btn_s[1];

    wire [3:0] state; wire wvalid, rvalid;
    matVecBoardTop u_core(
        .clk(clk_div),
        .rst(rst_core),
        ._gen_rxLine(rxsync[1]),
        ._gen_bitDiv(16'd116),        // 13.5 MHz / 115200 - 1
        ._gen_idleLimit(16'd27000),   // 2 ms at 13.5 MHz
        .txLine(uart_tx),
        .state(state),
        .weightsValid(wvalid),
        .resultValid(rvalid)
    );
    assign led = ~{state, rvalid, wvalid};
endmodule
