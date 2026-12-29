// Place-and-route ESTIMATE top of the MEMORY PATH alone: weight binding + SDRAM controller + stream reader (Sparkle `bitnetMemPath`, Tests/BitNet/BoardVerilog.lean)
// with a request generator in place of the sequencer, the same PLL / reset circuit as bitnet_top.v and the SDRAM pins.  The whole bitnet_top does not fit the
// device (notes/bitnet-tang20k/board-top.md); this is the part that does, to get a place-and-route Fmax estimate of the SDRAM controller path.  Not a function of the
// product: the request generator only keeps the logic alive (a rolling checksum of the streamed words drives the LEDs).  SDRAM pins: see bitnet_top.v.
module bitnet_mem_top #(
    parameter [19:0] DBN = 20'd990000, parameter [7:0] LKN = 8'd255,
    parameter integer PLL_IDIV = 2, parameter integer PLL_FBDIV = 10, parameter integer PLL_ODIV = 8
) (
    input clk, input rst, output [5:0] led,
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


    // outputs of bitnetMemPath connected by name (`bind_*` weight binding, `sdram_*` controller; see Tests/BitNet/BoardVerilog.lean `MemPathPins`)
    wire bind_ack, bind_wValid, sdram_dqOe; wire [31:0] bind_wData, sdram_dqOut; wire [2:0] sdram_cmd; wire [1:0] sdram_ba; wire [10:0] sdram_addr;
    reg sq_valid = 1'b0; reg [23:0] sq_base = 24'd0; reg [23:0] sq_len = 24'd0; reg [3:0] cnt = 4'd0; reg [31:0] chk = 32'd0;
    wire ack = bind_ack; wire wv = bind_wValid;
    always @(posedge clk_div) begin
        if (rst_core) begin sq_valid <= 1'b0; sq_base <= 24'd0; cnt <= 4'd0; chk <= 32'd0; end
        else begin
            if (!sq_valid) begin sq_valid <= 1'b1; sq_len <= 24'd256 + {13'd0, cnt, 7'd0}; end
            else if (ack) begin sq_valid <= 1'b0; sq_base <= sq_base + 24'd4096 + {17'd0, cnt, 3'd0}; cnt <= cnt + 4'd1; end
            if (wv) chk <= {chk[30:0], chk[31]} ^ bind_wData;
        end
    end
    bitnetMemPath u_mem(.clk(clk_div), .rst(rst_core), ._gen_sqValid(sq_valid), ._gen_sqBase(sq_base), ._gen_sqLen(sq_len), ._gen_sqHdr({sq_base[20:0], 3'd0}),
                        ._gen_sqHasHdr(cnt[0]), ._gen_sqWReady(1'b1), ._gen_dqIn(IO_sdram_dq), .bind_ack(bind_ack), .bind_wValid(bind_wValid), .bind_wData(bind_wData),
                        .sdram_cmd(sdram_cmd), .sdram_ba(sdram_ba), .sdram_addr(sdram_addr), .sdram_dqOe(sdram_dqOe), .sdram_dqOut(sdram_dqOut));
    assign O_sdram_ras_n = sdram_cmd[2]; assign O_sdram_cas_n = sdram_cmd[1]; assign O_sdram_wen_n = sdram_cmd[0];
    assign O_sdram_ba = sdram_ba; assign O_sdram_addr = sdram_addr;
    assign O_sdram_cs_n = 1'b0; assign O_sdram_cke = 1'b1; assign O_sdram_dqm = 4'b0000; assign O_sdram_clk = clk_div;
    assign IO_sdram_dq = sdram_dqOe ? sdram_dqOut : 32'bz;
    assign led = ~chk[5:0];
endmodule
