`timescale 1ns/1ps
// RTL test bench of the generated verifier core (IP.PQC.VerifierHW, module verifierTop).
//   +HEX=<pk||m||sig hex file, 6852 bytes>  +EXP=<expected accept 0/1>  +CYC=<expected cycles, or absent>
//   +MODE=0  one verify
//   +MODE=1  back to back: a second start right after done, without reset or reload; both must agree
//   +MODE=2  reset mid-run: start, raise rst 7000 cycles later (busy must be 1 before, busy and done 0
//            after), reload, start again; the second run must give the expected result and cycles
// Prints one line: RESULT ... PASS|FAIL.
module tb;
  reg clk = 0, rst = 1, start = 0, loadEn = 0;
  reg [12:0] loadAddr = 0; reg [7:0] loadData = 0;
  wire busy, done, accept; wire [5:0] stage; wire [1:0] layer; wire [63:0] mLo, mMid; wire [31:0] mHi;
  verifierTop dut(._gen_start(start), ._gen_loadEn(loadEn), ._gen_loadAddr(loadAddr), ._gen_loadData(loadData),
                  .clk(clk), .rst(rst), .busy(busy), .done(done), .accept(accept), .stage(stage), .layer(layer),
                  .mLo(mLo), .mMid(mMid), .mHi(mHi));
  always #5 clk = ~clk;
  reg [7:0] mem [0:6851];
  integer i, cyc, expv, expc, mode, a1, c1, a2, c2, ok, busyBefore, busyAfter, doneAfter;
  reg [8*1024-1:0] file;   // long enough for nix-develop temp paths
  task load; begin
    for (i = 0; i < 6852; i = i + 1) begin
      loadEn <= 1; loadAddr <= i; loadData <= mem[i]; @(posedge clk);
    end
    loadEn <= 0; @(posedge clk);
  end endtask
  // start, wait for done; returns accept in a1 and cycles in c1 (cycles = -1 on timeout)
  task verify; begin
    start <= 1; @(posedge clk); start <= 0;
    cyc = 1;
    while (!done && cyc < 400000) begin @(posedge clk); cyc = cyc + 1; end
    @(posedge clk);
    a1 = accept; c1 = (done || cyc < 400000) ? cyc : -1;
  end endtask
  initial begin
    if (!$value$plusargs("HEX=%s", file)) $finish;
    if (!$value$plusargs("EXP=%d", expv)) expv = -1;
    if (!$value$plusargs("CYC=%d", expc)) expc = -1;
    if (!$value$plusargs("MODE=%d", mode)) mode = 0;
    $readmemh(file, mem);
    repeat (4) @(posedge clk); rst <= 0; @(posedge clk);
    load;
    if (mode == 2) begin
      start <= 1; @(posedge clk); start <= 0;
      repeat (7000) @(posedge clk);
      busyBefore = busy;
      rst <= 1; repeat (2) @(posedge clk); #1;
      busyAfter = busy; doneAfter = done;
      @(posedge clk); rst <= 0; @(posedge clk);
      load;
    end
    verify;
    ok = (c1 >= 0) && (a1 == expv) && (expc < 0 || c1 == expc);
    if (mode == 1) begin
      a2 = a1; c2 = c1;
      verify;
      ok = ok && (a1 == a2) && (c1 == c2);
      $display("RESULT back-to-back accept=%0d,%0d expected=%0d cycles=%0d,%0d expected=%0d %s",
               a2, a1, expv, c2, c1, expc, ok ? "PASS" : "FAIL");
    end else if (mode == 2) begin
      ok = ok && busyBefore == 1 && busyAfter == 0 && doneAfter == 0;
      $display("RESULT reset-mid-run busy %0d->%0d done %0d, then accept=%0d expected=%0d cycles=%0d expected=%0d %s",
               busyBefore, busyAfter, doneAfter, a1, expv, c1, expc, ok ? "PASS" : "FAIL");
    end else
      $display("RESULT accept=%0d expected=%0d cycles=%0d expected=%0d %s", a1, expv, c1, expc, ok ? "PASS" : "FAIL");
    $finish;
  end
endmodule
