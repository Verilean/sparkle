`timescale 1ns/1ps
// RTL test bench of the generated WOTS public-key unit (IP.PQC.WotsHW, module wotsTop).
//   +HEX=<P||S, 52 bytes, one hex byte per line> +LAYER= +TREE= +LEAF= +EXP=<expected pk, 40 hex digits>
//   +CYC=<expected cycles, or absent> +MODE=0 one run | 1 back to back (second start right after done,
//   no reset or reload, both must agree) | 2 reset mid-run (busy must be 1 before; busy and done 0 after two clock edges
//   with rst high), reload, run again.
// Cycles = clock edges from the start edge (counted) until done is visible, the JIT test's count.
// Prints one line: RESULT ... PASS|FAIL.
module tb_wots;
  reg clk = 0, rst = 1, start = 0, loadEn = 0;
  reg [7:0] loadData = 0, layer = 0; reg [63:0] tree = 0; reg [31:0] leaf = 0;
  wire busy, done; wire [4:0] stage; wire [63:0] pkLo, pkMid; wire [31:0] pkHi;
  wotsTop dut(._gen_start(start), ._gen_loadEn(loadEn), ._gen_loadData(loadData), ._gen_layer(layer),
              ._gen_tree(tree), ._gen_leaf(leaf), .clk(clk), .rst(rst), .busy(busy), .done(done),
              .stage(stage), .pkLo(pkLo), .pkMid(pkMid), .pkHi(pkHi));
  always #5 clk = ~clk;
  reg [7:0] mem [0:51];
  integer i, cyc, expc, mode, c1, c2, ok, busyBefore, busyAfter, doneAfter, lay, trl, lf;
  reg [159:0] expv, pk1, pk2;
  reg [8*1024-1:0] file;
  task load; begin
    for (i = 0; i < 52; i = i + 1) begin loadEn <= 1; loadData <= mem[i]; @(posedge clk); end
    loadEn <= 0; @(posedge clk);
  end endtask
  task run; begin
    layer <= lay; tree <= trl; leaf <= lf;
    start <= 1; @(posedge clk); start <= 0; #1;
    cyc = 1;
    while (!done && cyc < 400000) begin @(posedge clk); #1; cyc = cyc + 1; end
    c1 = done ? cyc : -1; pk1 = {pkHi, pkMid, pkLo};
    @(posedge clk);
  end endtask
  initial begin
    if (!$value$plusargs("HEX=%s", file)) begin $display("ERROR: no +HEX"); $finish; end
    if (!$value$plusargs("EXP=%h", expv)) begin $display("ERROR: no +EXP"); $finish; end
    if (!$value$plusargs("LAYER=%d", lay)) lay = 0;
    if (!$value$plusargs("TREE=%d", trl)) trl = 0;
    if (!$value$plusargs("LEAF=%d", lf)) lf = 0;
    if (!$value$plusargs("CYC=%d", expc)) expc = -1;
    if (!$value$plusargs("MODE=%d", mode)) mode = 0;
    $readmemh(file, mem);
    repeat (4) @(posedge clk); rst <= 0; @(posedge clk);
    load;
    if (mode == 2) begin
      layer <= lay; tree <= trl; leaf <= lf;
      start <= 1; @(posedge clk); start <= 0;
      repeat (3000) @(posedge clk);
      busyBefore = busy;
      rst <= 1; repeat (2) @(posedge clk); #1;   // the top-level registers reset synchronously
      busyAfter = busy; doneAfter = done;
      @(posedge clk); rst <= 0; @(posedge clk);
      load;
    end
    run;
    ok = (c1 >= 0) && (pk1 == expv) && (expc < 0 || c1 == expc);
    if (mode == 1) begin
      pk2 = pk1; c2 = c1;
      run;
      ok = ok && (pk1 == pk2) && (c1 == c2);
      $display("RESULT back-to-back pk=%h,%h expected=%h cycles=%0d,%0d expected=%0d %s", pk2, pk1, expv, c2, c1, expc, ok ? "PASS" : "FAIL");
    end else if (mode == 2) begin
      ok = ok && busyBefore == 1 && busyAfter == 0 && doneAfter == 0;
      $display("RESULT reset-mid-run busy %0d->%0d done %0d, then pk=%h expected=%h cycles=%0d expected=%0d %s",
               busyBefore, busyAfter, doneAfter, pk1, expv, c1, expc, ok ? "PASS" : "FAIL");
    end else
      $display("RESULT pk=%h expected=%h cycles=%0d expected=%0d %s", pk1, expv, c1, expc, ok ? "PASS" : "FAIL");
    $finish;
  end
endmodule
