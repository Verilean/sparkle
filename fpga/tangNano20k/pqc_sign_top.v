// Tang Nano 20K board top for the leanSPHINCS hardware SIGNER demo (notes/pqc/sign-demo.md): test key only.
// Derived from pqc_top.v (same clock, reset, LOCK gating, UART RX start re-check); the frame layer is pqc_sign_frame.v
// (KEYGEN len 0 = public key of the built-in test seed, SIGN len 40 = message -> 6,772 byte signature).
// NOT FIT: the signer needs about 3.7x the LUT of GW2AR-18 (notes/pqc/sign-demo.md); this top is for simulation.
// The Sparkle-generated `pqcUartRxTop`, `pqcUartTxTop` (Tests/PQC/PqcBoardVerilog.lean) and `signerProfile`
// (Tests/PQC/SignerTopHWVerilog.lean) are wired here; this wrapper also adds the clock, reset and pins (same as matvec_top.v).
//   clock : rPLL 27 MHz -> 13.5 MHz
//   UART  : 115200 8-N-1, bitDiv = 116; RX pin 70, TX pin 69 (BL616 bridge)
//   reset : async assert from the button on pin 88 (low = reset), release synchronous after debounce + stable PLL LOCK (notes/pqc/io-boundary-top.md)
//   leds  : active low; led[0] busy, led[3:1] frame phase
module pqc_sign_top #(parameter [15:0] BITDIV = 16'd116,     // BITDIV: 13.5 MHz / 115200 - 1; a test bench may override it
                parameter [17:0] DBN = 18'd135000,     // button-released count before release (10 ms at 13.5 MHz, assumed bounce bound)
                parameter [7:0]  LKN = 8'd255) (       // LOCK-high count before release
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

    reg [1:0] rxsync = 2'b11;
    always @(posedge clk_div) rxsync <= {rxsync[0], uart_rx_line};

    // Reset (notes/pqc/io-boundary-top.md): ASYNCHRONOUS assert from the button pin, SYNCHRONOUS release behind a
    // debounce count and a stable-LOCK count. Capture (this wrapper) and effect (on the core) are separate:
    //  * press   : pin low presets p1,p2 (press capture) and r1,r2 (the reset register chain) at once, with or
    //              without a clock. rst_core (= r2) goes high a flip-flop delay after the pin. No debounce on press.
    //  * release : r1 <= ~gate on clk_div, r2 <= r1. gate = the button has been released for DBN clk_div cycles
    //              (counted from the synchronised p2, restarted by every press/bounce) AND LOCK, synchronised by two
    //              flip-flops, has been high for LKN consecutive cycles. A LOCK drop clears lcnt, so gate falls and
    //              rst_core is asserted again (needs a running clk_div: lock_s/lcnt/r1/r2 are clocked).
    //  * the core: the async-clear flops of the generated frame layer see rst_core at once; the synchronous-reset
    //              flops (UART blocks, part of the frame layer, the handshake registers below) need a clk_div edge
    //              with rst_core high (notes/pqc/io-boundary-top.md section 1).
    // DBN = 135000 cycles = 10 ms at 13.5 MHz (an ASSUMED mechanical bounce bound, not measured); LKN = 255 cycles.
    wire press = ~rst;                                   // raw pin, active low
    reg p1 = 1'b1, p2 = 1'b1;                            // press capture, released by two clk_div edges after the pin is high
    always @(posedge clk_div or posedge press) if (press) begin p1 <= 1'b1; p2 <= 1'b1; end
                                               else begin p1 <= 1'b0; p2 <= p1; end
    reg [17:0] dcnt = 18'd0;                             // clk_div cycles since the button was last seen released
    always @(posedge clk_div) if (p2) dcnt <= 18'd0; else if (dcnt != DBN) dcnt <= dcnt + 18'd1;
    reg [1:0] lock_s = 2'b00;
    always @(posedge clk_div) lock_s <= {lock_s[0], lock};
    reg [7:0] lcnt = 8'd0;                               // consecutive clk_div cycles with synchronised LOCK high
    always @(posedge clk_div) if (!lock_s[1]) lcnt <= 8'd0; else if (lcnt != LKN) lcnt <= lcnt + 8'd1;
    wire gate = (dcnt == DBN) & (lcnt == LKN) & ~p2;   // ~p2: a press shorter than a clock period (or with no clock) still restarts the count
    reg r1 = 1'b1, r2 = 1'b1;
    always @(posedge clk_div or posedge press) if (press) begin r1 <= 1'b1; r2 <= 1'b1; end
                                               else begin r1 <= ~gate; r2 <= r1; end
    wire rst_core = r2;                                  // a flip-flop Q: glitch-free, changes after a clk_div edge or a press
    // UART RX -> frame layer -> UART TX (the same hand-over as matvec: txReady is registered, so
    // after a byte is handed to the TX the next cycle hands over none).
    wire [7:0] rx_byte; wire rx_valid;
    pqcUartRxTop u_rx(.clk(clk_div), .rst(rst_core), ._gen_rxLine(rxsync[1]), ._gen_bitDiv(BITDIV),
                      .rxByte(rx_byte), .rxValid(rx_valid));
    reg tx_ready_r = 1'b1, just_sent = 1'b0;
    wire out_ready = tx_ready_r & ~just_sent;
    wire in_ready, out_valid, busy, done; wire [7:0] out_data; wire [2:0] phase;
    pqc_sign_frame u_frame(.clk(clk_div), .rst(rst_core), .in_valid(rx_valid), .in_data(rx_byte),
                        .out_ready(out_ready), .in_ready(in_ready), .out_valid(out_valid),
                        .out_data(out_data), .busy(busy), .done(done), .phase(phase));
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
