`timescale 1ns/1ps
// RTL test bench of the generated keygen tree unit (IP.PQC.KeygenHW, module keygenTop).
//   +SEED=<32 bytes, one hex byte per line> +MAN=<manifest> +B=<b> +CYC=<expected cycles> +MODE=0|2
//   +NEQ=<pk hex the result must differ from, optional> +LIM=<cycle limit>
//   manifest: line 1 pk (P||root) hex, then `level idx nbytes hex` lines; every one is read through the read
//   port (idle) and compared (kept nodes, surrogates, P, prf, root).
//   +MODE=2 reset mid-run: 20000 cycles after start (busy must be 1), rst for two clock edges (busy, done 0
//   after; the top-level registers reset synchronously), reload, run again.
// Cycles = clock edges from the start edge (counted) until done is visible, the JIT test's count.
// Prints one line: RESULT ... PASS|FAIL.
module tb_keygen;
  reg clk = 0, rst = 1, start = 0, loadEn = 0;
  reg [3:0] bIn = 0; reg [7:0] loadData = 0; reg [4:0] rdLevel = 0; reg [9:0] rdIdx = 0; reg [4:0] rdByte = 0;
  wire busy, done; wire [5:0] stage; wire [63:0] pLo, pMid, rootLo, rootMid; wire [31:0] pHi, rootHi; wire [7:0] rdData;
  keygenTop dut(._gen_start(start), ._gen_bIn(bIn), ._gen_loadEn(loadEn), ._gen_loadData(loadData),
                ._gen_rdLevel(rdLevel), ._gen_rdIdx(rdIdx), ._gen_rdByte(rdByte), .clk(clk), .rst(rst),
                .busy(busy), .done(done), .stage(stage), .pLo(pLo), .pMid(pMid), .pHi(pHi),
                .rootLo(rootLo), .rootMid(rootMid), .rootHi(rootHi), .rdData(rdData));
  always #5 clk = ~clk;
  reg [7:0] mem [0:31];
  integer i, k, cyc, lim, expc, mode, b, c1, ok, busyBefore, busyAfter, doneAfter, fd, r, lvl, idx, n, nEnt, bad, nodes, haveNeq;
  reg [319:0] expPk, gotPk, neqPk;
  reg [255:0] ev; reg [7:0] got, want;
  reg [8*1024-1:0] file, manf;
  task load; begin
    for (i = 0; i < 32; i = i + 1) begin loadEn <= 1; loadData <= mem[i]; @(posedge clk); end
    loadEn <= 0; @(posedge clk);
  end endtask
  task run; begin
    bIn <= b; start <= 1; @(posedge clk); start <= 0; #1;
    cyc = 1;
    while (!done && cyc < lim) begin @(posedge clk); #1; cyc = cyc + 1; end
    c1 = done ? cyc : -1; gotPk = {pHi, pMid, pLo, rootHi, rootMid, rootLo};
    @(posedge clk);
  end endtask
  initial begin
    if (!$value$plusargs("SEED=%s", file)) begin $display("ERROR: no +SEED"); $finish; end
    if (!$value$plusargs("MAN=%s", manf)) begin $display("ERROR: no +MAN"); $finish; end
    if (!$value$plusargs("B=%d", b)) begin $display("ERROR: no +B"); $finish; end
    if (!$value$plusargs("CYC=%d", expc)) expc = -1;
    if (!$value$plusargs("LIM=%d", lim)) lim = 3000000;
    if (!$value$plusargs("MODE=%d", mode)) mode = 0;
    haveNeq = $value$plusargs("NEQ=%h", neqPk);
    $readmemh(file, mem);
    fd = $fopen(manf, "r");
    if (fd == 0) begin $display("ERROR: cannot open manifest"); $finish; end
    r = $fscanf(fd, "%h\n", expPk);
    if (r != 1) begin $display("ERROR: bad manifest pk"); $finish; end
    repeat (4) @(posedge clk); rst <= 0; @(posedge clk);
    load;
    busyBefore = -1; busyAfter = -1; doneAfter = -1;
    if (mode == 2) begin
      bIn <= b; start <= 1; @(posedge clk); start <= 0;
      repeat (20000) @(posedge clk);
      busyBefore = busy;
      rst <= 1; repeat (2) @(posedge clk); #1;
      busyAfter = busy; doneAfter = done;
      @(posedge clk); rst <= 0; @(posedge clk);
      load;
    end
    run;
    // the pk is P || root: pLo/pMid/pHi are the 160-bit P, rootLo/rootMid/rootHi the 160-bit root
    ok = (c1 >= 0) && (gotPk[319:0] == expPk) && (expc < 0 || c1 == expc);
    if (haveNeq) ok = ok && (gotPk != neqPk);
    bad = 0; nEnt = 0; nodes = 0;
    while (!$feof(fd)) begin
      r = $fscanf(fd, "%d %d %d %h\n", lvl, idx, n, ev);
      if (r == 4) begin
        nEnt = nEnt + 1; if (lvl < 11) nodes = nodes + 1;
        for (k = 0; k < n; k = k + 1) begin
          rdLevel <= lvl; rdIdx <= idx; rdByte <= k;
          repeat (6) @(posedge clk); #1;
          got = rdData; want = ev[8*(n-1-k) +: 8];
          if (got !== want) begin
            bad = bad + 1;
            if (bad <= 5) $display("ERROR: entry level %0d idx %0d byte %0d: got %h want %h", lvl, idx, k, got, want);
          end
        end
      end
    end
    ok = ok && bad == 0 && nEnt > 0;
    if (mode == 2) ok = ok && busyBefore == 1 && busyAfter == 0 && doneAfter == 0;
    $display("RESULT b=%0d mode=%0d pk=%h expected=%h cycles=%0d expected=%0d entries=%0d (nodes %0d) bad bytes=%0d reset busy %0d->%0d done %0d %s",
             b, mode, gotPk, expPk, c1, expc, nEnt, nodes, bad, busyBefore, busyAfter, doneAfter, ok ? "PASS" : "FAIL");
    $finish;
  end
endmodule
