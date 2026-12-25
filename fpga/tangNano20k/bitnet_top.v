// Tang Nano 20K board top of the BitNet generation path (notes/bitnet-tang20k/board-top.md): clock, reset, UART, host link, the
// Sparkle-generated sequencer + weight binding + SDRAM controller (`genTop`, Tests/BitNet/BoardVerilog.lean) and the SDRAM pins.
// Nothing here was run on a board (notes/bitnet-tang20k/integration.md).
//   clock : rPLL 27 MHz -> 40.5 MHz (parameters below, notes/bitnet-tang20k/clock.md); the SDRAM parameters of the generated top are `boardParams` (cycle counts for 40.5 MHz)
//   UART  : 115200 8-N-1, bitDiv = CLK_HZ/115200 - 1; RX pin 70, TX pin 69 (BL616 bridge, as the PQC tops), `uartRxHWChk` receiver
//   reset : async assert from the key on pin 88 (low = reset), release synchronous after debounce + stable PLL LOCK; same circuit as
//           fpga/tangNano20k/pqc_top.v (notes/pqc/io-boundary-top.md), counters widened for the faster clock
//   SDRAM : the embedded SDRAM ports of the device (port names of the pinned apycula chip database, bound to die-internal IOB sites by name by the
//           pinned nextpnr: no IO_LOC lines, board-top.md 2.3); NOT confirmed: I/O standard, the clock phase of O_sdram_clk (here the same net as
//           the controller clock), the SDRAM part's timing
// generator top (Tests/BitNet/BoardVerilog.lean): the default is the BOARD configuration, the real model with the KV cache in the SDRAM
`ifdef BITNET_REAL
`define GENTOP bitnetGenReal          // real configuration, 16 internal KV positions (superseded; legacy SDRAM controller)
`elsif BITNET_SMALL
`define GENTOP bitnetGenSmall         // small synthetic configuration, internal KV cache (legacy SDRAM controller)
`elsif BITNET_SMALLKV
`define GENTOP bitnetGenSmallKv       // small synthetic configuration with the KV cache in the SDRAM (whole-top RTL test)
`else
`define GENTOP bitnetGenRealKv        // real configuration, 256 KV positions in the SDRAM, write FIFO (the board)
`endif
module bitnet_top #(
    parameter [15:0] BITDIV = 16'd351,       // CLK_HZ / 115200 - 1 at 40.5 MHz (350.6): 352 cycles per bit = 115,057 baud, -0.12 %
    parameter [19:0] DBN = 20'd405000,       // button-released count before release: 10 ms at 40.5 MHz (assumed bounce bound, not measured)
    parameter [7:0]  LKN = 8'd255,           // LOCK-high count before release
    parameter MAXPOS = 256,                  // KV positions of the sequencer build (256 board, 48 small KV, 16 internal-KV builds)
    parameter [15:0] VOCAB = 16'd4096,       // vocabulary (64 small synthetic, 4096 real)
    parameter integer PLL_IDIV = 1, parameter integer PLL_FBDIV = 2, parameter integer PLL_ODIV = 16   // IDIV_SEL 1 / FBDIV_SEL 2 / ODIV_SEL 16: 27 * 3 / 2 = 40.5 MHz, VCO 648 MHz (notes/bitnet-tang20k/clock.md)
) (
    input  clk, input rst,
    input  uart_rx_line,
    output uart_tx,
    output [5:0] led,
    // embedded SDRAM (names of the pinned apycula chip database; board-top.md 2.3)
    output O_sdram_clk, output O_sdram_cke, output O_sdram_cs_n, output O_sdram_cas_n, output O_sdram_ras_n, output O_sdram_wen_n,
    output [3:0] O_sdram_dqm, output [10:0] O_sdram_addr, output [1:0] O_sdram_ba, inout [31:0] IO_sdram_dq
);
    wire clk_div, lock;
    rPLL #(.FCLKIN("27.0"),.DEVICE("GW2AR-18C"),.DYN_IDIV_SEL("false"),.IDIV_SEL(PLL_IDIV),
        .DYN_FBDIV_SEL("false"),.FBDIV_SEL(PLL_FBDIV),.DYN_ODIV_SEL("false"),.ODIV_SEL(PLL_ODIV),
        .PSDA_SEL("0000"),.DYN_DA_EN("false"),.DUTYDA_SEL("1000"),.CLKOUT_FT_DIR(1'b1),
        .CLKOUTP_FT_DIR(1'b1),.CLKOUT_DLY_STEP(0),.CLKOUTP_DLY_STEP(0),.CLKFB_SEL("internal"),
        .CLKOUT_BYPASS("false"),.CLKOUTP_BYPASS("false"),.CLKOUTD_BYPASS("false"),
        .DYN_SDIV_SEL(2),.CLKOUTD_SRC("CLKOUT"),.CLKOUTD3_SRC("CLKOUT")
    ) pll (.CLKOUT(clk_div),.LOCK(lock),.CLKOUTP(),.CLKOUTD(),.CLKOUTD3(),.CLKIN(clk),
        .CLKFB(1'b0),.RESET(1'b0),.RESET_P(1'b0),.FBDSEL(6'b0),.IDSEL(6'b0),.ODSEL(6'b0),
        .PSDA(4'b0),.FDLY(4'b0),.DUTYDA(4'b0));

    reg [1:0] rxsync = 2'b11;
    always @(posedge clk_div) rxsync <= {rxsync[0], uart_rx_line};

    // ---- Reset: ASYNCHRONOUS assert from the key pin, SYNCHRONOUS release behind a debounce count and a stable-LOCK count ----
    // (the circuit of pqc_top.v; see notes/pqc/io-boundary-top.md for what each flop captures and what the core sees)
    //   press : pin low presets p1,p2 (press capture) and r1,r2 (reset register chain) at once, with or without a clock (async)
    //   release: r1 <= ~gate on clk_div, r2 <= r1 (sync). gate = key released for DBN cycles (restarted by every press / bounce)
    //            AND synchronised LOCK high for LKN consecutive cycles AND ~p2.  A LOCK drop clears lcnt: reset is asserted again
    //            (needs a running clock).  rst_core = r2 (a flip-flop Q, changes after a clock edge or a press).
    wire press = ~rst;
    reg p1 = 1'b1, p2 = 1'b1;
    always @(posedge clk_div or posedge press) if (press) begin p1 <= 1'b1; p2 <= 1'b1; end
                                               else begin p1 <= 1'b0; p2 <= p1; end
    reg [19:0] dcnt = 20'd0;
    always @(posedge clk_div) if (p2) dcnt <= 20'd0; else if (dcnt != DBN) dcnt <= dcnt + 20'd1;
    reg [1:0] lock_s = 2'b00;
    always @(posedge clk_div) lock_s <= {lock_s[0], lock};
    reg [7:0] lcnt = 8'd0;
    always @(posedge clk_div) if (!lock_s[1]) lcnt <= 8'd0; else if (lcnt != LKN) lcnt <= lcnt + 8'd1;
    wire gate = (dcnt == DBN) & (lcnt == LKN) & ~p2;
    reg r1 = 1'b1, r2 = 1'b1;
    always @(posedge clk_div or posedge press) if (press) begin r1 <= 1'b1; r2 <= 1'b1; end
                                               else begin r1 <= ~gate; r2 <= r1; end
    (* keep *) wire rst_core = r2;      // kept so the netlist checker can find the net by name

    // ---- UART <-> host link ----
    wire [7:0] rx_byte; wire rx_valid;
    bitnetUartRx u_rx(.clk(clk_div), .rst(rst_core), ._gen_rxLine(rxsync[1]), ._gen_bitDiv(BITDIV), .rxByte(rx_byte), .rxValid(rx_valid));
    reg tx_ready_r = 1'b1, just_sent = 1'b0;
    wire tx_can = tx_ready_r & ~just_sent;
    wire lk_tx_valid; wire [7:0] lk_tx_byte;
    wire tx_ready;
    bitnetUartTx u_tx(.clk(clk_div), .rst(rst_core), ._gen_txByte(lk_tx_byte), ._gen_txValid(lk_tx_valid), ._gen_bitDiv(BITDIV),
                      .txLine(uart_tx), .txReady(tx_ready));
    always @(posedge clk_div) begin
        if (rst_core) begin tx_ready_r <= 1'b1; just_sent <= 1'b0; end
        else begin tx_ready_r <= tx_ready; just_sent <= lk_tx_valid; end
    end

    // loader port of the SDRAM controller (link -> genTopL); the controller's handshake outputs come back by name (`sdram_*`)
    // The generated module's outputs are connected BY NAME (`<unit>_<field>`, see IP/BitNet/Seq/GenTop.lean `GenPins`); only the ports this board uses are connected.
    wire seq_tokV; wire [15:0] seq_tokOut;                                   // sequencer: token pulse and token
    wire sdram_initDone, sdram_dqOe, sdram_reqReady, sdram_wReady, sdram_sValid, sdram_done;
    wire [2:0] sdram_cmd; wire [1:0] sdram_ba; wire [10:0] sdram_addr; wire [31:0] sdram_dqOut, sdram_sData;   // SDRAM controller: pins, loader handshakes
    wire [1:0] bind_status;                                                  // weight binding: sticky violation flags
    wire ld_sel, ld_req_v, ld_write, ld_sready; wire [20:0] ld_addr; wire [21:0] ld_len; wire [31:0] ld_wdata; wire ld_wvalid;
    wire seq_start, seq_reset, seq_self, seq_done, init_done; wire [15:0] seq_tok, seq_tokout;
    wire lk_busy; wire [2:0] lk_phase; wire [3:0] err_seen;
    bitnet_link #(.MAXPOS(MAXPOS), .VOCAB(VOCAB)) u_link(.clk(clk_div), .rst(rst_core),
        .rx_valid(rx_valid), .rx_byte(rx_byte), .tx_can(tx_can), .tx_valid(lk_tx_valid), .tx_byte(lk_tx_byte),
        .seq_start(seq_start), .seq_reset(seq_reset), .seq_tok(seq_tok), .seq_self(seq_self),
        .seq_done(seq_done), .seq_tokout(seq_tokout), .seq_init_done(init_done),
        .busy(lk_busy), .phase(lk_phase), .err_seen(err_seen),
        .ld_sel(ld_sel), .ld_req_v(ld_req_v), .ld_write(ld_write), .ld_addr(ld_addr), .ld_len(ld_len), .ld_wdata(ld_wdata), .ld_wvalid(ld_wvalid), .ld_sready(ld_sready),
        .ld_req_ready(sdram_reqReady), .ld_wtake(sdram_wReady), .ld_svalid(sdram_sValid), .ld_sdata(sdram_sData), .ld_done(sdram_done));

    // ---- sequencer + binding + SDRAM controller (Sparkle) ----
    wire [31:0] dq_in = IO_sdram_dq;
    `GENTOP u_gen(.clk(clk_div), .rst(rst_core), ._gen_startTok(seq_start), ._gen_tokIn(seq_tok), ._gen_selfFeed(seq_self),
                  ._gen_seqReset(seq_reset), ._gen_dbgFault(3'b000), ._gen_dqIn(dq_in),
                  ._gen_ldSel(ld_sel), ._gen_ldReqV(ld_req_v), ._gen_ldWrite(ld_write), ._gen_ldAddr(ld_addr), ._gen_ldLen(ld_len),
                  ._gen_ldWValid(ld_wvalid), ._gen_ldWData(ld_wdata), ._gen_ldSReady(ld_sready),
                  .seq_tokV(seq_tokV), .seq_tokOut(seq_tokOut),
                  .sdram_initDone(sdram_initDone), .sdram_dqOe(sdram_dqOe), .sdram_cmd(sdram_cmd), .sdram_ba(sdram_ba), .sdram_addr(sdram_addr),
                  .sdram_dqOut(sdram_dqOut), .sdram_reqReady(sdram_reqReady), .sdram_wReady(sdram_wReady), .sdram_sValid(sdram_sValid),
                  .sdram_sData(sdram_sData), .sdram_done(sdram_done), .bind_status(bind_status));
    assign seq_done = seq_tokV;
    assign seq_tokout = seq_tokOut;
    assign init_done = sdram_initDone;
    assign O_sdram_ras_n = sdram_cmd[2];             // {RAS#, CAS#, WE#}
    assign O_sdram_cas_n = sdram_cmd[1];
    assign O_sdram_wen_n = sdram_cmd[0];
    assign O_sdram_ba = sdram_ba;
    assign O_sdram_addr = sdram_addr;
    assign O_sdram_cs_n = 1'b0;
    assign O_sdram_cke = 1'b1;
    assign O_sdram_dqm = 4'b0000;                    // data mask unused (sdram.md)
    assign O_sdram_clk = clk_div;                    // TODO: phase / delay of the SDRAM clock is a device decision, not made here (board-top.md 2.3)
    assign IO_sdram_dq = sdram_dqOe ? sdram_dqOut : 32'bz;

    assign led = ~{err_seen[0] | err_seen[1] | err_seen[2] | (|bind_status), init_done, lk_phase[1:0], lk_busy, lock_s[1]};   // LOCK only through its synchroniser
endmodule
