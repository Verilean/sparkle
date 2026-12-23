`timescale 1ns/1ps
// RTL test bench of the whole PQC board top (UART RX -> frame -> UART TX, with the reset logic), contract §5.1.
// DUT: -DTOP=pqc_top or pqc_narrow_top (the board wrapper, notes/pqc/io-boundary-top.md), simulated with
//   * the PLL replaced by a stub: CLKOUT = CLKIN while clk_run = 1 (this bench's clock IS clk_div; clk_run = 0
//     stops it, with the output low), LOCK = lock_in (bench-driven, independent of clk_run);
//   * the real Sparkle-generated RX, frame and TX modules;
//   * bit period BD+1 clk_div cycles (BD = 116 as on the board; -Ptb.BD=n for a faster serial line).
// +ACC=<hex file> +REJ=<hex file> add a VERIFY accept and a VERIFY reject (payload files of make_vectors.py);
// without them only the short sections run. +NOGLITCH skips the glitch section (control with the old RX).
// Response bytes: status, len_hi, len_lo, payload. Status 0 = ok (payload 1 accept / 0 reject), 2 = unknown cmd.
module rPLL #(parameter FCLKIN = "27.0", parameter DEVICE = "", parameter DYN_IDIV_SEL = "false",
    parameter IDIV_SEL = 0, parameter DYN_FBDIV_SEL = "false", parameter FBDIV_SEL = 0,
    parameter DYN_ODIV_SEL = "false", parameter ODIV_SEL = 0, parameter PSDA_SEL = "0000",
    parameter DYN_DA_EN = "false", parameter DUTYDA_SEL = "1000", parameter CLKOUT_FT_DIR = 1'b1,
    parameter CLKOUTP_FT_DIR = 1'b1, parameter CLKOUT_DLY_STEP = 0, parameter CLKOUTP_DLY_STEP = 0,
    parameter CLKFB_SEL = "internal", parameter CLKOUT_BYPASS = "false",
    parameter CLKOUTP_BYPASS = "false", parameter CLKOUTD_BYPASS = "false", parameter DYN_SDIV_SEL = 2,
    parameter CLKOUTD_SRC = "CLKOUT", parameter CLKOUTD3_SRC = "CLKOUT")
  (output CLKOUT, output LOCK, output CLKOUTP, output CLKOUTD, output CLKOUTD3, input CLKIN,
   input CLKFB, input RESET, input RESET_P, input [5:0] FBDSEL, input [5:0] IDSEL, input [5:0] ODSEL,
   input [3:0] PSDA, input [3:0] FDLY, input [3:0] DUTYDA);
  assign CLKOUT = CLKIN & tb.clk_run;
  assign LOCK = tb.lock_in;
endmodule

module tb;
  parameter BD = 116;
  localparam P = BD + 1;                       // cycles per bit
  reg clk = 0, lock_in = 0, btn = 1, rx = 1, clk_run = 1;   // btn = pin level, 1 released
  wire tx; wire [5:0] led;
  `TOP #(.BITDIV(BD)) dut(.clk(clk), .rst(btn), .uart_rx_line(rx), .uart_tx(tx), .led(led));
  always #5 clk = ~clk;
  integer cyc = 0, errors = 0, checks = 0;
  always @(posedge clk) cyc <= cyc + 1;

  // ---- reset monitors (independent of the wrapper's registers; counts are clk_div edges)
  //   M1 no early release: whenever rst_core falls, the button pin has been high for at least DBN clk_div edges and
  //      LOCK for at least LKN edges (counted from the last low level of the pin / LOCK, edges of clk_div only)
  //   M3 a LOCK loss is followed by reset within 8 running clk_div edges
  //   M2 asynchronous assert: 1 ns after the pin goes low rst_core is high, with or without a clock
  integer wcyc = 0, bcnt = 0, lkcnt = 0, m1bad = 0, m2bad = 0, rel_w = 0, nfall = 0, nrise = 0;
  reg [31:0] seed = 32'h1d872b41;                 // bounce-pattern generator seed (fixed: the patterns are reproducible)
  integer lklow = 0, m3bad = 0;
  always @(posedge dut.clk_div) begin
    wcyc <= wcyc + 1;
    bcnt <= btn ? bcnt + 1 : 0; lkcnt <= lock_in ? lkcnt + 1 : 0; lklow <= lock_in ? 0 : lklow + 1;
    // M3 reset follows a LOCK loss: with LOCK low for more than 8 running clk_div edges rst_core must be high
    if (dut.rst_core === 1'b0 && lklow > 8) begin m3bad = m3bad + 1; if (m3bad <= 3) $display("M3 core running with LOCK low for %0d edges", lklow); end
  end
  always @(negedge btn) begin bcnt = 0; #1; if (dut.rst_core !== 1'b1) begin m2bad = m2bad + 1; $display("M2 rst_core not high 1 ns after the press at %0t", $time); end end
  always @(negedge lock_in) lkcnt = 0;
  always @(negedge dut.rst_core) begin   // M1 checked at each release (a falling rst_core)
    rel_w = wcyc; nfall = nfall + 1;
    if (bcnt < dut.DBN || lkcnt < dut.LKN) begin m1bad = m1bad + 1; if (m1bad <= 3) $display("M1 early release at wrapper cycle %0d (btn count %0d, lock count %0d)", wcyc, bcnt, lkcnt); end
  end
  always @(posedge dut.rst_core) nrise = nrise + 1;
  function [31:0] lcg(input [31:0] s); lcg = s * 32'd1664525 + 32'd1013904223; endfunction

  // check passes only on a known 1: 0, X and Z all fail (ok !== 1'b1)
  task check(input ok, input [8*100-1:0] what);
    begin checks = checks + 1; if (ok !== 1'b1) begin errors = errors + 1; $display("FAIL: %0s (cycle %0d)", what, cyc); end
          else $display("ok:   %0s", what); end
  endtask

  // ---- TX monitor: decodes uart_tx at the bit period, collects bytes
  // +INJ=x / +INJ=z: negative control, forces data bit 3 of every sampled byte to X / Z (the bench must then FAIL)
  reg [7:0] resp [0:63]; integer nresp = 0, txbad = 0; integer k; reg [7:0] mb; reg [8*4-1:0] inj; integer injmode = 0;
  initial if ($value$plusargs("INJ=%s", inj)) injmode = (inj == "z") ? 2 : 1;
  initial forever begin
    @(negedge tx);
    repeat (P / 2) @(posedge clk);
    if (tx !== 1'b0) txbad = txbad + 1;
    for (k = 0; k < 8; k = k + 1) begin repeat (P) @(posedge clk); mb[k] = (k == 3 && injmode == 1) ? 1'bx : (k == 3 && injmode == 2) ? 1'bz : tx; end
    repeat (P) @(posedge clk);
    if (tx !== 1'b1) txbad = txbad + 1;
    if ((^mb) === 1'bx) begin txbad = txbad + 1; $display("TX data bits contain X/Z: %b", mb); end   // unknown payload bit
    if (nresp < 64) resp[nresp] = mb; nresp = nresp + 1;
  end

  // ---- RX driver
  integer i;
  task send_byte(input [7:0] b);
    begin
      rx <= 0; repeat (P) @(posedge clk);
      for (i = 0; i < 8; i = i + 1) begin rx <= b[i]; repeat (P) @(posedge clk); end
      rx <= 1; repeat (P) @(posedge clk);
    end
  endtask
  task idle(input integer n); begin rx <= 1; repeat (n) @(posedge clk); end endtask
  task send_hdr(input [7:0] cmd, input integer len);
    begin send_byte(cmd); send_byte(len >> 8); send_byte(len & 255); end
  endtask
  task send_unknown;                  // cmd 0x07, 3 payload bytes -> status 2
    begin send_hdr(8'h07, 3); send_byte(8'h11); send_byte(8'h22); send_byte(8'h33); end
  endtask
  task wait_resp(input integer n, input integer maxcyc);   // wait for n bytes, then 12 bit times of quiet
    integer c;
    begin c = 0; while (nresp < n && c < maxcyc) begin @(posedge clk); c = c + 1; end
          repeat (12 * P) @(posedge clk); end
  endtask
  task expect_unknown(input [8*100-1:0] what);
    begin wait_resp(nresp + 3, 60 * P);
      if (!(nresp == 3 && resp[0] == 2 && resp[1] == 0 && resp[2] == 0 && txbad == 0))
        $display("  response: %0d bytes: %h %h %h %h, txbad %0d", nresp, resp[0], resp[1], resp[2], resp[3], txbad);
      check(nresp == 3 && resp[0] == 2 && resp[1] == 0 && resp[2] == 0 && txbad == 0, what); end
  endtask
  task clear_resp; begin nresp = 0; txbad = 0; end endtask
  task press(input integer n); begin btn <= 0; repeat (n) @(posedge clk); btn <= 1; end endtask

  reg [7:0] mem [0:8191]; reg [8*1024-1:0] file; integer n, t0, lockrise, relcyc;
  task send_verify(input integer nbytes);
    begin send_hdr(8'h01, 6852); for (n = 0; n < nbytes; n = n + 1) send_byte(mem[n]); end
  endtask

  // ---- helpers for the reset sections
  integer dbn, lkn, ni, nf0, nr0;
  task wait_rel(input integer maxcyc);      // wait until rst_core is low (checked at clk_div edges), at most maxcyc edges
    integer c;
    begin c = 0; while (dut.rst_core !== 1'b0 && c < maxcyc) begin @(posedge clk); c = c + 1; end end
  endtask
  task pin_lo(input integer n); begin btn <= 0; repeat (n) @(posedge clk); end endtask
  task pin_hi(input integer n); begin btn <= 1; repeat (n) @(posedge clk); end endtask
  task lock_lo(input integer n); begin lock_in <= 0; repeat (n) @(posedge clk); end endtask
  task lock_hi(input integer n); begin lock_in <= 1; repeat (n) @(posedge clk); end endtask
  function integer rnd(input integer maxv);   // next value of the seeded generator, 1..maxv
    begin seed = lcg(seed); rnd = 1 + ((seed >> 8) % maxv); end
  endfunction
  // ---- probes of the asynchronous-clear and synchronous-reset groups (names filled in by run_top.sh)
  `ifdef KPROBE
  wire [63:0] kprobe = dut.u_frame.`KPROBE;
  `else
  wire [63:0] kprobe = 64'd0;
  `endif
  reg [8*100-1:0] note;

  initial begin
    dbn = dut.DBN; lkn = dut.LKN;
    // ---- S0: LOCK low hold, long after the debounce count has completed
    idle(dbn + 2000);
    check(dut.rst_core === 1'b1 && dut.dcnt === dut.DBN, "S0 LOCK low: core held in reset after the debounce count completed");
    send_unknown; idle(12 * P);
    check(dut.rst_core === 1'b1 && nresp == 0 && txbad == 0 && tx === 1'b1, "S0 frame sent while LOCK low: no response, TX idle");
    check(dut.rx_valid === 1'b0 && dut.u_frame.phase === 3'd0, "S0 LOCK low: RX and frame layer idle");
    @(negedge clk); lock_in = 1; lockrise = wcyc;
    wait_rel(lkn + 50);
    $display("reset released %0d cycles after LOCK rose", rel_w - lockrise);
    check(dut.rst_core === 1'b0 && rel_w - lockrise >= lkn + 2 && rel_w - lockrise <= lkn + 8, "S0 release LKN+2..LKN+8 cycles after LOCK rose (stable count)");
    idle(4 * P);
    check(nresp == 0, "S0 the frame sent during the LOCK hold was not processed");
    // ---- S1: error frames
    send_unknown; expect_unknown("S1 unknown cmd 0x07 -> status 2, no payload");
    clear_resp; send_hdr(8'h03, 40); for (n = 0; n < 40; n = n + 1) send_byte(n); expect_unknown("S1 SIGN cmd 0x03 len 40 -> status 2");
    // ---- S2: reset button during a frame (running clock): async assert, release only after the debounce count
    clear_resp; mem[0] = 0;
    send_hdr(8'h01, 6852); for (n = 0; n < 50; n = n + 1) send_byte(8'hA5);
    check(dut.u_frame.phase !== 3'd0, "S2 frame layer is mid-frame before the button");
    @(negedge clk); btn = 0; #2;
    check(dut.rst_core === 1'b1, "S2 press: rst_core high 2 ns after the pin fell, before any clock edge");
    check(dut.u_frame.phase !== 3'd0, "S2 press: synchronous-reset frame flops (phase) not yet cleared before the next clock edge");
    @(posedge clk); #1;
    check(dut.u_frame.phase === 3'd0 && tx === 1'b1, "S2 press: frame layer idle and TX idle after the first clock edge in reset");
    repeat (19) @(posedge clk); btn <= 1; lockrise = wcyc;
    wait_rel(dbn + 50);
    $display("reset released %0d cycles after the button was released", rel_w - lockrise);
    check(rel_w - lockrise >= dbn + 2 && rel_w - lockrise <= dbn + 8, "S2 release DBN+2..DBN+8 cycles after the pin rose (debounce)");
    idle(2 * P); send_unknown; expect_unknown("S2 after reset mid-frame the next frame parses from the start");
    // ---- S3: LOCK drops during a frame
    clear_resp; send_hdr(8'h01, 6852); for (n = 0; n < 50; n = n + 1) send_byte(8'h5A);
    @(negedge clk); lock_in = 0; lockrise = wcyc; ni = 0;
    while (dut.rst_core !== 1'b1 && ni < 50) begin @(posedge clk); ni = ni + 1; end
    $display("S3 LOCK fell; rst_core high after %0d clk_div edges", ni);
    check(ni >= 1 && ni <= 8, "S3 LOCK low mid-frame: rst_core asserted within 8 clk_div edges");
    repeat (12) @(posedge clk);
    check(dut.rst_core === 1'b1 && tx === 1'b1 && dut.u_frame.phase === 3'd0, "S3 core reset, frame dropped, TX idle");
    send_unknown; idle(8 * P);
    check(nresp == 0, "S3 a frame sent while LOCK is low again is not processed");
    @(negedge clk); lock_in = 1; lockrise = wcyc; wait_rel(lkn + 50);
    check(dut.rst_core === 1'b0 && rel_w - lockrise >= lkn + 2 && rel_w - lockrise <= lkn + 8, "S3 LOCK back: reset released after the stable count");
    idle(2 * P);
    send_unknown; expect_unknown("S3 after LOCK returns the next frame parses from the start");
    // ---- S4: glitches on the idle RX line
    if (!$test$plusargs("NOGLITCH")) begin
      clear_resp;
      rx <= 0; repeat (1) @(posedge clk); rx <= 1; idle(2 * P);          // one clk_div cycle low: passes both sync flops
      rx <= 0; repeat (P / 4) @(posedge clk); rx <= 1; idle(2 * P);      // a quarter bit low
      check(dut.u_frame.phase === 3'd0 && dut.rx_valid === 1'b0, "S4 idle-line glitches (1 cycle, 1/4 bit): no frame started");
      idle(12 * P);                                                      // a spurious byte would arrive within 10 bits
      send_unknown; expect_unknown("S4 frame after the glitches parses from the start (no byte swallowed)");
    end
    // ---- S6: press with a bounce pattern (seeded), release with a bounce pattern
    nf0 = nfall; nr0 = nrise;
    @(negedge clk); btn = 0; #2;
    check(dut.rst_core === 1'b1, "S6 first contact of the pin: rst_core high 2 ns later (asynchronous, no debounce on press)");
    // press bounce: 14 alternations, low 1..400 cycles, high 1..400 cycles (each high far below DBN)
    for (ni = 0; ni < 14; ni = ni + 1) begin pin_lo(rnd(400)); pin_hi(rnd(400)); end
    pin_lo(3000);                                     // settled press
    check(dut.rst_core === 1'b1 && nfall == nf0, "S6 press bounce: reset stayed high throughout, no release");
    // release bounce: highs up to 3 x the press-bounce size, still far below DBN, ending in a final high
    for (ni = 0; ni < 14; ni = ni + 1) begin pin_hi(rnd(1200)); pin_lo(rnd(30)); end
    check(dut.rst_core === 1'b1 && nfall == nf0, "S6 release bounce: still in reset after the bouncing highs");
    btn <= 1; lockrise = wcyc;
    wait_rel(dbn + 50);
    check(nfall == nf0 + 1 && rel_w - lockrise >= dbn + 2 && rel_w - lockrise <= dbn + 8, "S6 released once, DBN+2..DBN+8 cycles after the last rising edge of the pin");
    $display("S6 last high to release: %0d cycles", rel_w - lockrise);
    // ---- S7: a high just below DBN, a short dip, the final high: the dip restarts the count in full
    @(negedge clk); btn = 0; repeat (200) @(posedge clk);
    pin_hi(dbn - 40);
    check(dut.rst_core === 1'b1, "S7 button high for DBN-40 cycles: still in reset");
    pin_lo(2); btn <= 1; lockrise = wcyc;
    repeat (dbn - 40) @(posedge clk);
    check(dut.rst_core === 1'b1, "S7 after the dip another DBN-40 cycles do not release (count restarted)");
    wait_rel(200);
    check(dut.rst_core === 1'b0 && rel_w - lockrise >= dbn + 2 && rel_w - lockrise <= dbn + 8, "S7 release DBN+2..DBN+8 cycles after the dip");
    idle(2 * P); clear_resp; send_unknown; expect_unknown("S7 frame after the reset parses from the start");
    // ---- S8: LOCK flapping with the button settled
    nf0 = nfall;
    for (ni = 0; ni < 5; ni = ni + 1) begin lock_lo(rnd(20) + 3); lock_hi(lkn - 20 - rnd(100)); end
    check(dut.rst_core === 1'b1 && nfall == nf0 && m1bad == 0, "S8 LOCK flapping (highs shorter than LKN): reset asserted and never released");
    lock_lo(20); @(negedge clk); lock_in = 1; lockrise = wcyc; wait_rel(lkn + 50);
    check(rel_w - lockrise >= lkn + 2 && rel_w - lockrise <= lkn + 8, "S8 steady LOCK: release LKN+2..LKN+8 cycles after the last rise");
    idle(2 * P); clear_resp; send_unknown; expect_unknown("S8 frame after the flapping parses from the start");
    // ---- S9: a short glitch on the pin (3 ns, between clock edges) resets the core (the cost of no debounce on press)
    clear_resp; nf0 = nfall;
    @(negedge clk); #1 btn = 0; #3 btn = 1; lockrise = wcyc;
    check(dut.rst_core === 1'b1, "S9 3 ns low pulse on the pin: rst_core high (core reset by a pin glitch)");
    wait_rel(dbn + 50);
    check(nfall == nf0 + 1 && rel_w - lockrise >= dbn && rel_w - lockrise <= dbn + 8, "S9 after the glitch the full debounce time passes before release");
    $display("S9 glitch to release: %0d cycles", rel_w - lockrise);
    idle(2 * P); clear_resp; send_unknown; expect_unknown("S9 frame after the glitch reset parses from the start");
    // ---- S5: VERIFY accept / reject through the whole top
    if ($value$plusargs("ACC=%s", file)) begin
      $readmemh(file, mem); clear_resp; t0 = cyc;
      send_verify(6852); wait_resp(4, 400000);
      $display("accept: sent in %0d cycles, response at %0d", cyc - t0, cyc);
      check(nresp == 4 && resp[0] == 0 && resp[1] == 0 && resp[2] == 1 && resp[3] == 1 && txbad == 0, "S5 VERIFY accept -> status 0, payload 1");
    end
    // ---- S11: press while clk_div is STOPPED (PLL output absent, LOCK low)
    idle(2 * P); clear_resp; send_unknown; @(negedge tx); @(negedge clk);   // TX low, response in flight
    nf0 = kprobe !== 64'd0;
    lock_in = 0; clk_run = 0; #50;
    check(dut.rst_core === 1'b0, "S11 LOCK lost with the clock stopped: wrapper cannot assert reset (limit, rst_core still low)");
    btn = 0; #2;
    check(dut.rst_core === 1'b1, "S11 press with the clock stopped: rst_core high without a clock");
    `ifdef KPROBE
    if (nf0) check(kprobe === 64'd0, "S11 press with the clock stopped: async-clear Keccak state register cleared");
    else $display("S11 note: Keccak probe register already zero, async-clear effect not exercised");
    `endif
    check(tx === 1'b0, "S11 press with the clock stopped: UART TX NOT forced idle (sync reset needs an edge)");
    #200 btn = 1; #200;                                   // press and release while the clock is stopped
    check(dut.rst_core === 1'b1 && tx === 1'b0, "S11 pin released, clock still stopped: stays in reset, TX not defined yet");
    @(negedge clk); lock_in = 1; lockrise = wcyc; clk_run = 1;    // clock and LOCK return together
    @(posedge clk); @(posedge clk); #1;
    check(tx === 1'b1 && dut.u_frame.phase === 3'd0, "S11 clock restarted: TX idle and frame layer idle after the first edges in reset");
    wait_rel(dbn + 200);
    check(nfall >= 1 && m1bad == 0 && rel_w - lockrise >= dbn, "S11 release no earlier than DBN edges after the clock restarted (no stale count)");
    $display("S11 clock restart to release: %0d cycles", rel_w - lockrise);
    idle(2 * P); clear_resp; send_unknown; expect_unknown("S11 frame after the stopped-clock press parses from the start");
    if ($value$plusargs("REJ=%s", file)) begin
      $readmemh(file, mem); clear_resp; t0 = cyc;
      send_verify(6852); wait_resp(4, 400000);
      $display("reject: sent in %0d cycles, response at %0d", cyc - t0, cyc);
      check(nresp == 4 && resp[0] == 0 && resp[1] == 0 && resp[2] == 1 && resp[3] == 0 && txbad == 0, "S5 VERIFY reject -> status 0, payload 0");
      clear_resp; send_unknown; expect_unknown("S5 error frame after a verify");
    end
    // ---- S10: press with a RUNNING clock, per block (after a VERIFY the Keccak state registers are non-zero)
    // The Keccak core (generated submodule) has asynchronous-clear flops; the frame layer, UART RX and UART TX
    // flops use synchronous reset. Response being sent: wait until the TX line is low (a data bit or start bit).
    clear_resp; send_unknown; @(negedge tx); @(negedge clk);
    `ifdef KPROBE
    check(kprobe !== 64'd0 || !$test$plusargs("EXPECT_KSTATE"), "S10 precondition: Keccak state register non-zero (needs +ACC)");
    `endif
    nf0 = kprobe !== 64'd0;
    btn = 0; #2;
    check(dut.rst_core === 1'b1, "S10 press, running clock: rst_core high before the next clock edge");
    `ifdef KPROBE
    if (nf0) check(kprobe === 64'd0, "S10 press, running clock: async-clear Keccak state register cleared before any clock edge");
    else $display("S10 note: Keccak probe register already zero, async-clear effect not exercised");
    `endif
    check(tx === 1'b0, "S10 press, running clock: UART TX (sync reset) still low before the next clock edge");
    @(posedge clk); #1;
    check(tx === 1'b1 && dut.u_frame.phase === 3'd0, "S10 press, running clock: after the first clock edge TX idle, frame layer idle");
    btn = 1; wait_rel(dbn + 50);
    // ---- S12: LOCK lost while the clock is stopped, clock returns with LOCK still low
    @(negedge clk); lock_in = 0; clk_run = 0; #100; clk_run = 1; repeat (12) @(posedge clk);
    check(dut.rst_core === 1'b1, "S12 clock returns with LOCK low: reset asserted within 12 cycles");
    @(negedge clk); lock_in = 1; wait_rel(lkn + 50); idle(2 * P);
    check(m1bad == 0 && m2bad == 0 && m3bad == 0, "monitors: no early release (M1), async assert on every press (M2), reset follows LOCK loss (M3)");
    if ($test$plusargs("CHECKX")) check(1'bx, "control: check(X) must fail");     // negative control of check()
    if ($test$plusargs("CHECKZ")) check(1'bz, "control: check(Z) must fail");
    $display("RESULT %0s checks=%0d errors=%0d cycles=%0d", (errors == 0) ? "PASS" : "FAIL", checks, errors, cyc);
    $finish;
  end
  integer tmo = 300000000;                       // ns of simulated time (30 M clock cycles); +TMO=n overrides
  initial begin if ($value$plusargs("TMO=%d", tmo)) ; #tmo; $display("RESULT FAIL timeout"); $finish; end
endmodule
