// Whole-top RTL test of fpga/tangNano20k/bitnet_top.v (notes/bitnet-tang20k/board-top.md), Icarus Verilog, zero-delay RTL.
// Real parts: the Sparkle-generated sequencer + weight binding + SDRAM controller (small SYNTHETIC configuration), UART receiver
// (start-bit re-check variant) and transmitter, the hand-written link and reset logic.  Stubs: the rPLL (CLKOUT = CLKIN & clk_run, LOCK driven
// by the bench) and the SDRAM (sdram_model.v, assumed timings, loaded with the synthetic image).  The PC side is the byte stream of
// pc_host.py (vectors from make_vectors.py).  Every check increments `errors`; the last line says ALL PASS or FAIL.
`timescale 1ns/1ps
`include "vec_paths.svh"
module rPLL #(parameter FCLKIN="", DEVICE="", DYN_IDIV_SEL="", IDIV_SEL=0, DYN_FBDIV_SEL="", FBDIV_SEL=0, DYN_ODIV_SEL="", ODIV_SEL=0,
              PSDA_SEL="", DYN_DA_EN="", DUTYDA_SEL="", CLKOUT_FT_DIR=0, CLKOUTP_FT_DIR=0, CLKOUT_DLY_STEP=0, CLKOUTP_DLY_STEP=0,
              CLKFB_SEL="", CLKOUT_BYPASS="", CLKOUTP_BYPASS="", CLKOUTD_BYPASS="", DYN_SDIV_SEL=0, CLKOUTD_SRC="", CLKOUTD3_SRC="")
    (output CLKOUT, output LOCK, output CLKOUTP, output CLKOUTD, output CLKOUTD3, input CLKIN, input CLKFB, input RESET, input RESET_P,
     input [5:0] FBDSEL, input [5:0] IDSEL, input [5:0] ODSEL, input [3:0] PSDA, input [3:0] FDLY, input [3:0] DUTYDA);
    assign CLKOUT = CLKIN & tb_top.clk_run;
    assign LOCK = tb_top.lock_drv;
    assign CLKOUTP = 1'b0; assign CLKOUTD = 1'b0; assign CLKOUTD3 = 1'b0;
endmodule

module tb_top;
    parameter BD = 15;            // UART bit period = BD + 1 clock cycles (bitDiv)
    parameter DBNP = 400;         // debounce count of the bench build (the board value is 10 ms of clock)
    parameter LKNP = 255;
    parameter FULL = 0;           // 1: only the first and fourth case (board bit period); 2: only the first case, no reset sections (controls);
                                  // 3: the whole image loaded over the UART into an EMPTY SDRAM, checksum, readback, generation (cases_load.svh);
                                  // 4: 64 words loaded over the UART, checksum, readback (`LCFILE, controls: corrupted / incomplete load must be detected)
    parameter PRELOAD = 1;        // 1: the SDRAM model starts with the image ($readmemh); 0: filled with a constant pattern (the loader must write it)
    parameter TRCD_M = 2;         // tRCD of the SDRAM model (2 = as assumed for the controller at 40.5 MHz; 3 is a control that must be flagged)
    parameter MAXP = 48;          // KV positions of the generated top under test (48 small KV build, 16 internal-KV build)
    reg clk = 0, rst = 0, uart_rx_line = 1, clk_run = 1, lock_drv = 0;
    always #5 clk = ~clk;
    wire uart_tx; wire [5:0] led;
    wire O_sdram_clk, O_sdram_cke, O_sdram_cs_n, O_sdram_cas_n, O_sdram_ras_n, O_sdram_wen_n; wire [3:0] O_sdram_dqm;
    wire [10:0] O_sdram_addr; wire [1:0] O_sdram_ba; tri [31:0] IO_sdram_dq;
    bitnet_top #(.BITDIV(BD), .DBN(DBNP), .LKN(LKNP), .MAXPOS(MAXP), .VOCAB(16'd64)) dut(.clk(clk), .rst(rst), .uart_rx_line(uart_rx_line),
        .uart_tx(uart_tx), .led(led), .O_sdram_clk(O_sdram_clk), .O_sdram_cke(O_sdram_cke), .O_sdram_cs_n(O_sdram_cs_n),
        .O_sdram_cas_n(O_sdram_cas_n), .O_sdram_ras_n(O_sdram_ras_n), .O_sdram_wen_n(O_sdram_wen_n), .O_sdram_dqm(O_sdram_dqm),
        .O_sdram_addr(O_sdram_addr), .O_sdram_ba(O_sdram_ba), .IO_sdram_dq(IO_sdram_dq));
    sdram_model #(.TRCD(TRCD_M)) mdl(.clk(O_sdram_clk), .cke(O_sdram_cke), .cs_n(O_sdram_cs_n), .ras_n(O_sdram_ras_n), .cas_n(O_sdram_cas_n),
        .we_n(O_sdram_wen_n), .dqm(O_sdram_dqm), .addr(O_sdram_addr), .ba(O_sdram_ba), .dq(IO_sdram_dq));
    integer mi;
    initial begin
        if (PRELOAD) $readmemh(`IMAGE, mdl.mem, 0, 16383);   // the synthetic image (RoPE rows included) is 8584 words
        else for (mi = 0; mi < (1 << 21); mi = mi + 1) mdl.mem[mi] = 32'hA5A5A5A5;
    end

    integer errors = 0, checks = 0;
    task check(input cond, input string what); begin checks = checks + 1; if (!cond) begin errors = errors + 1; $display("FAIL: %0s (t=%0t)", what, $time); end end endtask
    integer cyc = 0; always @(posedge dut.clk_div) cyc <= cyc + 1;

    // ---------------- UART: send bytes to the DUT, collect what it transmits ----------------
    task send_byte(input [7:0] b); integer i; begin
        uart_rx_line = 0; repeat (BD + 1) @(posedge dut.clk_div);
        for (i = 0; i < 8; i = i + 1) begin uart_rx_line = b[i]; repeat (BD + 1) @(posedge dut.clk_div); end
        uart_rx_line = 1; repeat (BD + 1) @(posedge dut.clk_div); end endtask
    reg [7:0] rxbuf [0:4095]; integer rxn = 0;
    reg [7:0] txb; integer ti;
    initial forever begin
        @(negedge uart_tx);
        repeat ((BD + 1) / 2) @(posedge dut.clk_div);
        if (uart_tx == 0) begin                   // start bit still low at its middle
            for (ti = 0; ti < 8; ti = ti + 1) begin repeat (BD + 1) @(posedge dut.clk_div); txb[ti] = uart_tx; end
            repeat (BD + 1) @(posedge dut.clk_div);
            if (uart_tx != 1) begin errors = errors + 1; $display("FAIL: TX stop bit low (t=%0t)", $time); end
            rxbuf[rxn] = txb; rxn = rxn + 1;
        end
    end

    reg [7:0] vec [0:4095]; reg [7:0] expv [0:4095];
    integer ci, nsent, t0, t1;
    task do_case(input string reqf, input string expf, input integer nreq, input integer nexp, input string label);
        integer j, bad, tmo; begin
        $readmemh(reqf, vec, 0, nreq - 1); $readmemh(expf, expv, 0, nexp - 1);
        rxn = 0; t0 = cyc;
        for (j = 0; j < nreq; j = j + 1) send_byte(vec[j]);
        t1 = cyc; tmo = 0;
        while (rxn < nexp && tmo < 4000000) begin @(posedge dut.clk_div); tmo = tmo + 1; end
        repeat (4 * (BD + 1) * 10) @(posedge dut.clk_div);          // anything extra?
        bad = 0; for (j = 0; j < nexp; j = j + 1) if (rxbuf[j] !== expv[j]) bad = bad + 1;
        checks = checks + 1;
        if (rxn == nexp && bad == 0) $display("PASS  %0s: request %0d bytes (%0d cycles), response %0d bytes complete at cycle +%0d", label, nreq, t1 - t0, nexp, cyc - t0);
        else begin errors = errors + 1; $display("FAIL  %0s: got %0d bytes (expected %0d), %0d differ", label, rxn, nexp, bad);
            for (j = 0; j < rxn && j < 40; j = j + 1) $write("%02x ", rxbuf[j]); $write("\n"); end
        // wait for the link to be idle again (the model run may outlast the response)
        tmo = 0; while (dut.u_link.working && tmo < 4000000) begin @(posedge dut.clk_div); tmo = tmo + 1; end
        check(!dut.u_link.working, "link idle after the case");
    end endtask

    // ---------------- monitors written independently of the wrapper's counters ----------------
    integer pin_hi = 0, lock_hi = 0; reg rc_prev = 1;
    always @(posedge dut.clk_div) begin
        pin_hi <= rst ? pin_hi + 1 : 0; lock_hi <= lock_drv ? lock_hi + 1 : 0; rc_prev <= dut.rst_core;
        if (rc_prev && !dut.rst_core) begin   // M1: a release needs the key high >= DBN and LOCK high >= LKN clock cycles
            checks = checks + 1;
            if (!(pin_hi >= DBNP && lock_hi >= LKNP)) begin errors = errors + 1; $display("FAIL M1: release with key high %0d (DBN %0d) LOCK high %0d (LKN %0d)", pin_hi, DBNP, lock_hi, LKNP); end
        end
    end
    always @(negedge rst) begin #1; checks = checks + 1; if (dut.rst_core !== 1'b1) begin errors = errors + 1; $display("FAIL M2: rst_core not high 1 ns after a press (t=%0t)", $time); end end

    // the SDRAM model is told that the core was reset: refresh gaps up to the next mode register set are the reset's interruption (see sdram_model.v)
    always @(posedge dut.rst_core) if (cyc > 0) mdl.win <= 1;
    task press(input integer cycles); begin rst = 0; repeat (cycles) @(posedge clk); rst = 1; end endtask
    task wait_release(input integer maxc); integer w; begin w = 0; while (dut.rst_core && w < maxc) begin @(posedge dut.clk_div); w = w + 1; end
        check(!dut.rst_core, "reset released"); end endtask

    integer ta, sdr_viol_before;
    initial begin
        if (!$value$plusargs("NOP=%d", ta)) ta = 0;
        // ---- power-on: key pressed, LOCK low ----
        rst = 0; lock_drv = 0; repeat (20) @(posedge clk);
        check(dut.rst_core === 1'b1, "reset held at power-on");
        rst = 1; repeat (DBNP + 600) @(posedge clk);
        check(dut.rst_core === 1'b1, "S0: key released and debounce complete but LOCK low: still in reset");
        lock_drv = 1; ta = cyc;
        wait_release(LKNP + 60); $display("INFO  S0: LOCK rise to release: %0d cycles (LKN %0d)", cyc - ta, LKNP);
        check(cyc - ta >= LKNP + 3 && cyc - ta <= LKNP + 6, "S0: release LKN+3..LKN+6 cycles after the LOCK rise");
        repeat (8) @(posedge dut.clk_div);
        // ---- protocol cases ----
        if (FULL == 2) begin
`include "case_r1.svh"
        end else if (FULL == 3) begin
`include "cases_load.svh"
        end else if (FULL == 4) begin
`include `LCFILE
        end else if (FULL) begin
`include "cases_full.svh"
        end else begin
`include "cases.svh"
        end
        check(mdl.viol == 0, "SDRAM model: zero violations after the protocol cases");
        $display("INFO  SDRAM after the protocol cases: WR bursts %0d, ACT %0d PRE %0d REF %0d RD bursts %0d, MRS %0d, largest refresh gap %0d (limit 315), violations %0d",
                 mdl.nwr, mdl.nact, mdl.npre, mdl.nref, mdl.nrd, mdl.nmrs, mdl.maxgap, mdl.viol);
        if (FULL == 0) begin
        // ---- R1: key pressed in the middle of a generation; core reset at once; re-init of the SDRAM controller; next request correct ----
        rxn = 0; $readmemh(`REQ0, vec);
        $display("INFO  R1: key pressed during a generation");
        for (ci = 0; ci < 18; ci = ci + 1) send_byte(vec[ci]);
        repeat (30000) @(posedge dut.clk_div);
        check(dut.u_link.working, "R1: generation in progress before the press");
        press(7);
        check(dut.rst_core === 1'b1, "R1: rst_core high after the press");
        wait_release(DBNP + LKNP + 100);
        repeat (4) @(posedge dut.clk_div);
        check(!dut.u_link.working && dut.u_link.cst == 0 && dut.u_link.gst == 0, "R1: link back in idle after the reset");
        check(dut.sdram_initDone === 1'b0, "R1: SDRAM controller re-initialises (initDone low after reset)");
        rxn = 0;
        `include "case_r1.svh"
        check(mdl.viol == 0, "R1: SDRAM model: zero violations after the re-initialisation");
        $display("INFO  R1: refresh interrupted by the reset for %0d cycles (assumed retention %0d cycles)", mdl.resetgap, 6000000);
        check(mdl.resetgap_bad == 0, "R1: refresh interruption by the reset shorter than the assumed retention");
        // ---- R2: LOCK lost while idle: reset asserted again, a frame sent meanwhile gets no response ----
        $display("INFO  R2: PLL LOCK lost");
        ta = cyc; lock_drv = 0; repeat (8) @(posedge dut.clk_div);
        check(dut.rst_core === 1'b1, "R2: rst_core high within 8 edges of a LOCK loss"); $display("INFO  R2: rst_core high %0d cycles after LOCK fell", cyc - ta);
        rxn = 0; $readmemh(`REQ0, vec); for (ci = 0; ci < 18; ci = ci + 1) send_byte(vec[ci]);
        repeat (2000) @(posedge dut.clk_div);
        check(rxn == 0, "R2: no response while the core is in reset");
        lock_drv = 1; ta = cyc; wait_release(LKNP + 60); check(cyc - ta >= LKNP + 3 && cyc - ta <= LKNP + 6, "R2: release LKN+3..LKN+6 cycles after LOCK returns");
        repeat (8) @(posedge dut.clk_div);
        `include "case_r1.svh"
        // ---- R3: press with the clock stopped: asserted without a clock ----
        $display("INFO  R3: key pressed with the clock stopped");
        clk_run = 0; repeat (4) @(posedge clk); rst = 0; #1; check(dut.rst_core === 1'b1, "R3: rst_core high without a clock"); #20; rst = 1; clk_run = 1;
        wait_release(DBNP + LKNP + 100);
        repeat (8) @(posedge dut.clk_div);
        // ---- R4: an idle-line glitch (one clock cycle low) starts no frame; the next frame is parsed ----
        $display("INFO  R4: glitch on the idle RX line");
        rxn = 0; uart_rx_line = 0; repeat (1) @(posedge dut.clk_div); uart_rx_line = 1; repeat (4 * (BD + 1)) @(posedge dut.clk_div);
        check(dut.u_link.n == 0 && !dut.u_link.working, "R4: glitch started no frame");
        uart_rx_line = 0; repeat ((BD + 1) / 4) @(posedge dut.clk_div); uart_rx_line = 1; repeat (4 * (BD + 1)) @(posedge dut.clk_div);
        check(dut.u_link.n == 0 && !dut.u_link.working, "R4: quarter-bit glitch started no frame");
        `include "case_r1.svh"
        check(mdl.viol == 0, "R: SDRAM model: zero violations at the end");
        end
        $display("INFO  link status LEDs (active low) %b; binding violation bits %b", led, dut.bind_status);
        check(dut.bind_status == 2'b00, "binding violation flags clear");
        $display("SUMMARY %0d checks, %0d errors, %0d cycles: %0s", checks, errors, cyc, (errors == 0) ? "ALL PASS" : "FAIL");
        $finish;
    end
endmodule
