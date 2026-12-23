// Tang Nano 20K board top for the leanSPHINCS verifier (notes/pqc/contract.md §5.1, VERIFY only).
// The Sparkle-generated `pqcFrameTop`, `pqcUartRxTop`, `pqcUartTxTop` (Tests/PQC/PqcBoardVerilog.lean)
// are wired here; this wrapper also adds the clock, reset and pins (same as matvec_top.v).
//   clock : rPLL 27 MHz -> 13.5 MHz
//   UART  : 115200 8-N-1, bitDiv = 116; RX pin 70, TX pin 69 (BL616 bridge)
//   reset : synchronous, PLL LOCK + button on pin 88 (low = reset) + power-on counter (notes/pqc/io-boundary-top.md)
//   leds  : active low; led[0] busy, led[3:1] frame phase
module pqc_top #(parameter [15:0] BITDIV = 16'd116) (   // BITDIV: 13.5 MHz / 115200 - 1; a test bench may override it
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

    // Reset (notes/pqc/io-boundary-top.md, template of notes/fpga/io-boundary-plan.md C4), fully synchronous:
    // the PLL LOCK and the button (pin 88, active low) each pass two flip-flops on clk_div, and one register
    // combines them with the power-on counter. The core is in reset while LOCK is low (it is re-asserted
    // three clk_div edges after LOCK falls, if clk_div is still running), while the button is pressed, and
    // during the power-on count. Release is synchronous, on a clk_div edge, after LOCK has been seen high.
    // All three registers start asserted (lock_s = 0, rst_core = 1).
    reg [1:0] lock_s = 2'b00;
    always @(posedge clk_div) lock_s <= {lock_s[0], lock};
    reg [1:0] btn_s = 2'b11;
    always @(posedge clk_div) btn_s <= {btn_s[0], rst};
    reg rst_core = 1'b1;
    always @(posedge clk_div) rst_core <= ~lock_s[1] | por | ~btn_s[1];
    // UART RX -> frame layer -> UART TX (the same hand-over as matvec: txReady is registered, so
    // after a byte is handed to the TX the next cycle hands over none).
    wire [7:0] rx_byte; wire rx_valid;
    pqcUartRxTop u_rx(.clk(clk_div), .rst(rst_core), ._gen_rxLine(rxsync[1]), ._gen_bitDiv(BITDIV),
                      .rxByte(rx_byte), .rxValid(rx_valid));
    reg tx_ready_r = 1'b1, just_sent = 1'b0;
    wire out_ready = tx_ready_r & ~just_sent;
    wire in_ready, out_valid, busy, done; wire [7:0] out_data; wire [2:0] phase;
    pqcFrameTop u_frame(.clk(clk_div), .rst(rst_core), ._gen_inValid(rx_valid), ._gen_inData(rx_byte),
                        ._gen_outReady(out_ready), .inReady(in_ready), .outValid(out_valid),
                        .outData(out_data), .busy(busy), .done(done), .phase(phase));
    wire tx_valid = out_valid & out_ready;
    wire tx_ready;
    pqcUartTxTop u_tx(.clk(clk_div), .rst(rst_core), ._gen_txByte(out_data), ._gen_txValid(tx_valid),
                      ._gen_bitDiv(BITDIV), .txLine(uart_tx), .txReady(tx_ready));
    always @(posedge clk_div) begin
        if (rst_core) begin tx_ready_r <= 1'b1; just_sent <= 1'b0; end
        else begin tx_ready_r <= tx_ready; just_sent <= tx_valid; end
    end
    assign led = ~{2'b00, phase, busy};
endmodule
