`timescale 1ns/1ps
// RTL test bench of the whole PQC board top (UART RX -> frame -> UART TX, with the reset logic), contract §5.1.
// DUT: -DTOP=pqc_top or pqc_narrow_top (the board wrapper, notes/pqc/io-boundary-top.md), simulated with
//   * the PLL replaced by a stub: CLKOUT = CLKIN (this bench's clock IS clk_div), LOCK = lock_in (bench-driven);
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
  assign CLKOUT = CLKIN;
  assign LOCK = tb.lock_in;
endmodule

module tb;
  parameter BD = 116;
  localparam P = BD + 1;                       // cycles per bit
  reg clk = 0, lock_in = 0, btn = 1, rx = 1;   // btn = pin level, 1 released
  wire tx; wire [5:0] led;
  `TOP #(.BITDIV(BD)) dut(.clk(clk), .rst(btn), .uart_rx_line(rx), .uart_tx(tx), .led(led));
  always #5 clk = ~clk;
  integer cyc = 0, errors = 0, checks = 0;
  always @(posedge clk) cyc <= cyc + 1;

  // ---- reset model (io-boundary-plan §2.2): R(t+1) = ~Q2 | POR | ~B2 with two-stage LOCK and button
  reg q1 = 0, q2 = 0, b1 = 1, b2 = 1, r = 1; integer rmis = 0;
  always @(posedge clk) begin
    if (dut.rst_core !== r) begin rmis = rmis + 1; if (rmis <= 3) $display("reset model mismatch at cycle %0d", cyc); end
    r <= ~q2 | dut.por | ~b2; q2 <= q1; q1 <= lock_in; b2 <= b1; b1 <= btn;
  end

  task check(input ok, input [8*72-1:0] what);
    begin checks = checks + 1; if (!ok) begin errors = errors + 1; $display("FAIL: %0s (cycle %0d)", what, cyc); end
          else $display("ok:   %0s", what); end
  endtask

  // ---- TX monitor: decodes uart_tx at the bit period, collects bytes
  reg [7:0] resp [0:63]; integer nresp = 0, txbad = 0; integer k; reg [7:0] mb;
  initial forever begin
    @(negedge tx);
    repeat (P / 2) @(posedge clk);
    if (tx !== 1'b0) txbad = txbad + 1;
    for (k = 0; k < 8; k = k + 1) begin repeat (P) @(posedge clk); mb[k] = tx; end
    repeat (P) @(posedge clk);
    if (tx !== 1'b1) txbad = txbad + 1;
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
  task expect_unknown(input [8*72-1:0] what);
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

  initial begin
    // ---- S0: LOCK low hold (long after the power-on count would have expired)
    idle(2000);
    check(dut.rst_core === 1'b1, "S0 LOCK low: core held in reset after power-on count expired");
    check(dut.por === 1'b0, "S0 power-on count has expired while LOCK is low");
    send_unknown; idle(12 * P);
    check(dut.rst_core === 1'b1 && nresp == 0 && txbad == 0 && tx === 1'b1, "S0 frame sent while LOCK low: no response, TX idle");
    check(dut.rx_valid === 1'b0 && dut.u_frame.phase === 3'd0, "S0 LOCK low: RX and frame layer idle");
    @(negedge clk); lock_in = 1; lockrise = cyc;
    while (dut.rst_core !== 1'b0 && cyc - lockrise < 20) @(posedge clk);
    relcyc = cyc - lockrise;
    $display("reset released %0d cycles after LOCK rose", relcyc);
    check(relcyc >= 3 && relcyc <= 4, "S0 reset released 3..4 cycles after LOCK high (two stages + register)");
    idle(4 * P);
    check(nresp == 0, "S0 the frame sent during the LOCK hold was not processed");
    // ---- S1: error frames
    send_unknown; expect_unknown("S1 unknown cmd 0x07 -> status 2, no payload");
    clear_resp; send_hdr(8'h03, 40); for (n = 0; n < 40; n = n + 1) send_byte(n); expect_unknown("S1 SIGN cmd 0x03 len 40 -> status 2");
    // ---- S2: reset button during a frame
    clear_resp; mem[0] = 0;
    send_hdr(8'h01, 6852); for (n = 0; n < 50; n = n + 1) send_byte(8'hA5);
    check(dut.u_frame.phase !== 3'd0, "S2 frame layer is mid-frame before the button");
    @(negedge clk); t0 = cyc; fork press(20); join_none
    repeat (8) @(posedge clk);
    check(dut.rst_core === 1'b1 && tx === 1'b1, "S2 button pressed: core in reset, TX idle");
    repeat (20) @(posedge clk);
    check(dut.rst_core === 1'b0 && dut.u_frame.phase === 3'd0, "S2 button released: reset deasserted, frame layer idle");
    idle(2 * P); send_unknown; expect_unknown("S2 after reset mid-frame the next frame parses from the start");
    // ---- S3: LOCK drops during a frame
    clear_resp; send_hdr(8'h01, 6852); for (n = 0; n < 50; n = n + 1) send_byte(8'h5A);
    @(negedge clk); lock_in = 0; repeat (10) @(posedge clk);
    check(dut.rst_core === 1'b1 && tx === 1'b1 && dut.u_frame.phase === 3'd0, "S3 LOCK low mid-frame: core reset, frame dropped");
    send_unknown; idle(8 * P);
    check(nresp == 0, "S3 a frame sent while LOCK is low again is not processed");
    @(negedge clk); lock_in = 1; repeat (8) @(posedge clk); idle(2 * P);
    check(dut.rst_core === 1'b0, "S3 LOCK back: reset released");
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
    // ---- S5: VERIFY accept / reject through the whole top
    if ($value$plusargs("ACC=%s", file)) begin
      $readmemh(file, mem); clear_resp; t0 = cyc;
      send_verify(6852); wait_resp(4, 400000);
      $display("accept: sent in %0d cycles, response at %0d", cyc - t0, cyc);
      check(nresp == 4 && resp[0] == 0 && resp[1] == 0 && resp[2] == 1 && resp[3] == 1 && txbad == 0, "S5 VERIFY accept -> status 0, payload 1");
    end
    if ($value$plusargs("REJ=%s", file)) begin
      $readmemh(file, mem); clear_resp; t0 = cyc;
      send_verify(6852); wait_resp(4, 400000);
      $display("reject: sent in %0d cycles, response at %0d", cyc - t0, cyc);
      check(nresp == 4 && resp[0] == 0 && resp[1] == 0 && resp[2] == 1 && resp[3] == 0 && txbad == 0, "S5 VERIFY reject -> status 0, payload 0");
      clear_resp; send_unknown; expect_unknown("S5 error frame after a verify");
    end
    check(rmis == 0, "reset register equals the template model on every cycle");
    $display("RESULT %0s checks=%0d errors=%0d cycles=%0d", (errors == 0) ? "PASS" : "FAIL", checks, errors, cyc);
    $finish;
  end
  initial begin #2000000000; $display("RESULT FAIL timeout"); $finish; end
endmodule
