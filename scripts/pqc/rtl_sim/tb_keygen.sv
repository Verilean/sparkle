`timescale 1ns/1ps
// RTL test bench of the generated keygen tree unit (IP.PQC.KeygenHW, module keygenTop).
//   +SEED=<32 bytes, one hex byte per line> +MAN=<manifest> +B=<b> +CYC=<expected cycles> +MODE=0|2
//   +NEQ=<pk hex the result must differ from, optional> +LIM=<cycle limit, default 3,000,000>
//   +SEED2=<second seed file> +PK2=<pk of the second seed, hex> +CTL=1|2   (output-holding control, below)
//   manifest: line 1 pk (P||root) hex, then `level idx nbytes hex` lines; every one is read through the read
//   port (idle) and compared (kept nodes, surrogates, P, prf, root). The set of entries must be exactly the
//   expected one for b (2^(b+1)-1 tree nodes, 20-b surrogates, P, prf, root: 2060 entries for b = 10): a
//   missing, duplicated or out-of-range entry fails the run (not only nEnt > 0).
//   Every entry has 20 bytes (32 for prf, level 13); another count, a short or malformed line fails the run.
//   +CYC absent: the cycle count is not checked and the RESULT line says "cycles not checked".
//   +MODE=2 reset mid-run: 20000 cycles after start (busy must be 1), rst for two clock edges (busy, done 0
//   after; the top-level registers reset synchronously), reload, run again.
//   +CTL=1 (needs SEED2 and PK2) output-holding control, after the completed run and its entry check:
//     (a) load 1 byte of the second seed, no start: pk outputs and kept P / root / node (0,0) unchanged;
//     (b) load all 32 bytes of the second seed, no start: the same;
//     (c) start: pk must equal PK2 (differs from the first pk), cycles equal the first run's (or +CYC).
//     +CTL=2 adds (d): a run in which the 32nd byte of a third load (the first seed again) is presented in the
//     same cycle as start: pk must equal the first pk (the byte is taken).
// Read port latency is measured, not assumed: after the run the address is changed from P byte k to root byte k
// (different values) and the number of clock edges until rdData shows the new byte is LAT (the old byte is shown
// for fewer); every read of the bench waits exactly LAT edges. LAT must be 2 (the contract): another value fails.
// Cycles = clock edges from the start edge (counted) until done is visible, the JIT test's count.
// Prints one line: RESULT ... PASS|FAIL, and ends with $fatal (nonzero vvp exit) on FAIL.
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
  reg [7:0] mem2 [0:31];
  reg seenN [0:2047]; reg seenS [0:19]; reg [14:12] seenX;
  integer i, k, cyc, lim, expc, mode, b, c1, c2, c3, ok, busyBefore, busyAfter, doneAfter, fd, r, lvl, idx, n, nEnt, bad, nodes, haveNeq;
  integer malformed, badLen, stop, c0, ctl, lat, latOk, nExp, nodeN, surN, missing, dups, unknown, off, okA, okB, okC, okD, sameLoad, sameByte, valid;
  reg [319:0] pk0, expPk, gotPk, neqPk, pk2, gotPk2, gotPk3;
  reg [479:0] snap0, snap1; reg [319:0] snapPk0, snapPk1;
  reg [255:0] ev; reg [7:0] got, want, vOld, vNew;
  reg [8*1024-1:0] file, manf, file2;
  task load; begin
    for (i = 0; i < 32; i = i + 1) begin loadEn <= 1; loadData <= mem[i]; @(posedge clk); end
    loadEn <= 0; @(posedge clk);
  end endtask
  task loadSeed2(input integer cnt); begin    // the first cnt bytes of the second seed, no start
    for (i = 0; i < cnt; i = i + 1) begin loadEn <= 1; loadData <= mem2[i]; @(posedge clk); end
    loadEn <= 0; @(posedge clk);
  end endtask
  task run; begin
    bIn <= b; start <= 1;
    if (sameLoad) begin loadEn <= 1; loadData <= sameByte; end   // a byte loaded in the start cycle
    @(posedge clk); start <= 0; loadEn <= 0; #1;
    cyc = 1;
    while (!done && cyc < lim) begin @(posedge clk); #1; cyc = cyc + 1; end
    c1 = done ? cyc : -1; gotPk = {pHi, pMid, pLo, rootHi, rootMid, rootLo};
    @(posedge clk);
  end endtask
  task rd(input integer l, input integer ix, input integer by); begin
    rdLevel <= l; rdIdx <= ix; rdByte <= by;
    repeat (lat) @(posedge clk); #1; got = rdData;
  end endtask
  task snap; begin            // pk outputs and read-port bytes of P, root, node (0,0)
    snapPk1 = {pHi, pMid, pLo, rootHi, rootMid, rootLo};
    for (k = 0; k < 20; k = k + 1) begin
      rd(12, 0, k); snap1[8*k +: 8] = got;
      rd(14, 0, k); snap1[160 + 8*k +: 8] = got;
      rd(0, 0, k);  snap1[320 + 8*k +: 8] = got;
    end
  end endtask
  initial begin
    if (!$value$plusargs("SEED=%s", file)) begin $display("ERROR: no +SEED"); $fatal(1, "no +SEED"); end
    if (!$value$plusargs("MAN=%s", manf)) begin $display("ERROR: no +MAN"); $fatal(1, "no +MAN"); end
    if (!$value$plusargs("B=%d", b)) begin $display("ERROR: no +B"); $fatal(1, "no +B"); end
    if (!$value$plusargs("CYC=%d", expc)) expc = -1;
    if (!$value$plusargs("LIM=%d", lim)) lim = 3000000;
    if (!$value$plusargs("MODE=%d", mode)) mode = 0;
    if (!$value$plusargs("CTL=%d", ctl)) ctl = 0;
    haveNeq = $value$plusargs("NEQ=%h", neqPk);
    if (ctl != 0) begin
      if (!$value$plusargs("SEED2=%s", file2)) begin $display("ERROR: CTL needs +SEED2"); $fatal(1, "no +SEED2"); end
      if (!$value$plusargs("PK2=%h", pk2)) begin $display("ERROR: CTL needs +PK2"); $fatal(1, "no +PK2"); end
      $readmemh(file2, mem2);
    end
    if (b < 1 || b > 10) begin $display("ERROR: b out of range"); $fatal(1, "bad b"); end
    $readmemh(file, mem);
    fd = $fopen(manf, "r");
    if (fd == 0) begin $display("ERROR: cannot open manifest"); $fatal(1, "no manifest"); end
    r = $fscanf(fd, "%h\n", expPk);
    if (r != 1) begin $display("ERROR: bad manifest pk"); $fatal(1, "bad manifest"); end
    nodeN = (1 << (b + 1)) - 1; surN = 20 - b; nExp = nodeN + surN + 3;
    lat = 6; sameLoad = 0; sameByte = 0;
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
    run; c0 = c1; pk0 = gotPk;
    // the pk is P || root: pLo/pMid/pHi are the 160-bit P, rootLo/rootMid/rootHi the 160-bit root
    ok = (c0 >= 0) && (pk0[319:0] == expPk) && (expc < 0 || c0 == expc);
    if (haveNeq) ok = ok && (pk0 != neqPk);
    // read port latency: P byte k -> root byte k, k with different values
    latOk = 0; lat = 12;
    for (k = 0; k < 20 && !latOk; k = k + 1) begin
      vOld = expPk[319 - 8*k -: 8]; vNew = expPk[159 - 8*k -: 8];
      if (vOld !== vNew) begin
        rd(12, 0, k); if (got !== vOld) begin $display("ERROR: latency probe: P byte %0d got %h want %h", k, got, vOld); end
        rdLevel <= 14; rdIdx <= 0; rdByte <= k; #1;
        n = 0;
        while (n < 11 && rdData !== vNew) begin @(posedge clk); #1; n = n + 1; end
        repeat (4) begin @(posedge clk); #1; if (rdData !== vNew) n = 99; end
        if (n < 11) begin lat = n; latOk = 1; end
      end
    end
    if (!latOk) begin $display("ERROR: read latency not measurable"); ok = 0; end
    else if (lat != 2) begin $display("ERROR: read latency %0d clock edges, the contract is 2", lat); ok = 0; end
    bad = 0; nEnt = 0; nodes = 0; missing = 0; dups = 0; unknown = 0;
    for (i = 0; i < 2048; i = i + 1) seenN[i] = 0;
    for (i = 0; i < 20; i = i + 1) seenS[i] = 0;
    seenX = 3'b000;
    malformed = 0; badLen = 0; stop = 0;
    while (!stop && !$feof(fd)) begin
      r = $fscanf(fd, "%d %d %d %h\n", lvl, idx, n, ev);
      if (r != 4) begin
        // a clean end of file after the last entry gives r = -1 with feof set; anything else is malformed
        if (!(r == -1 && $feof(fd))) begin
          malformed = malformed + 1; stop = 1;
          $display("ERROR: malformed manifest line (fscanf matched %0d of 4 fields)", r);
        end
      end else begin
        nEnt = nEnt + 1; if (lvl < 11) nodes = nodes + 1;
        valid = 0;
        if (lvl >= 0 && lvl <= b && idx >= 0 && idx < (1 << (b - lvl))) begin
          off = (1 << (b + 1)) - (1 << (b + 1 - lvl)) + idx; valid = 1;
          if (seenN[off]) dups = dups + 1; seenN[off] = 1;
        end else if (lvl == 11 && idx >= 0 && idx < surN) begin
          valid = 1; if (seenS[idx]) dups = dups + 1; seenS[idx] = 1;
        end else if ((lvl == 12 || lvl == 13 || lvl == 14) && idx == 0) begin
          valid = 1; if (seenX[lvl]) dups = dups + 1; seenX[lvl] = 1;
        end
        // byte count: 32 for prf (level 13), 20 for nodes, surrogates, P and root; checked before the bytes are read
        if (n != ((lvl == 13) ? 32 : 20)) begin
          badLen = badLen + 1;
          $display("ERROR: entry level %0d idx %0d has %0d bytes, expected %0d", lvl, idx, n, (lvl == 13) ? 32 : 20);
        end
        if (!valid) unknown = unknown + 1;
        else if (n == ((lvl == 13) ? 32 : 20)) for (k = 0; k < n; k = k + 1) begin
          rd(lvl, idx, k); want = ev[8*(n-1-k) +: 8];
          if (got !== want) begin
            bad = bad + 1;
            if (bad <= 5) $display("ERROR: entry level %0d idx %0d byte %0d: got %h want %h", lvl, idx, k, got, want);
          end
        end
      end
    end
    for (i = 0; i < nodeN; i = i + 1) if (!seenN[i]) missing = missing + 1;
    for (i = 0; i < surN; i = i + 1) if (!seenS[i]) missing = missing + 1;
    for (i = 12; i <= 14; i = i + 1) if (!seenX[i]) missing = missing + 1;
    if (malformed != 0 || badLen != 0) $display("ERROR: manifest: %0d malformed line, %0d entries with a wrong byte count", malformed, badLen);
    if (missing != 0 || dups != 0 || unknown != 0 || nEnt != nExp)
      $display("ERROR: entry set: %0d entries read, %0d expected; missing %0d duplicate %0d out of range %0d", nEnt, nExp, missing, dups, unknown);
    ok = ok && malformed == 0 && badLen == 0 && bad == 0 && missing == 0 && dups == 0 && unknown == 0 && nEnt == nExp;
    if (mode == 2) ok = ok && busyBefore == 1 && busyAfter == 0 && doneAfter == 0;
    okA = -1; okB = -1; okC = -1; okD = -1; c2 = -1; c3 = -1;
    if (ctl != 0) begin
      snap; snap0 = snap1; snapPk0 = snapPk1;
      loadSeed2(1); snap;                       // (a)
      okA = (snap1 == snap0) && (snapPk1 == snapPk0);
      loadSeed2(32); snap;                      // (b)
      okB = (snap1 == snap0) && (snapPk1 == snapPk0);
      run; c2 = c1; gotPk2 = gotPk;             // (c)
      okC = (c2 >= 0) && (gotPk2 == pk2) && (gotPk2 != snapPk0) && (c2 == (expc >= 0 ? expc : c0));
      if (ctl >= 2) begin                       // (d) the byte loaded in the start cycle is taken
        for (i = 0; i < 31; i = i + 1) begin loadEn <= 1; loadData <= mem[i]; @(posedge clk); end
        loadEn <= 0; sameLoad = 1; sameByte = mem[31]; run; sameLoad = 0; c3 = c1; gotPk3 = gotPk;
        okD = (c3 >= 0) && (gotPk3 == snapPk0);
      end
      ok = ok && okA == 1 && okB == 1 && okC == 1 && (ctl < 2 || okD == 1);
    end
    $display("RESULT b=%0d mode=%0d pk=%h expected=%h cycles=%0d %s entries=%0d/%0d (nodes %0d) bad bytes=%0d missing=%0d dup=%0d unknown=%0d read latency=%0d reset busy %0d->%0d done %0d hold(a,b,c,d)=%0d,%0d,%0d,%0d %s",
             b, mode, pk0, expPk, c0, expc < 0 ? "(cycles not checked)" : "(expected exact)", nEnt, nExp, nodes, bad, missing, dups, unknown,
             lat, busyBefore, busyAfter, doneAfter, okA, okB, okC, okD, ok ? "PASS" : "FAIL");
    if (!ok) $fatal(1, "RESULT FAIL");
    $finish;
  end
endmodule
