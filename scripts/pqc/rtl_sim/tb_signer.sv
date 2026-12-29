`timescale 1ns/1ps
`include "warm_names.svh"
// RTL test bench of the generated whole-signature top (IP.PQC.SignerTopHW; module signerTop with the reduction ports, or
// signerProfile with them tied when compiled with -DPROFILE). Needs `warm_names.svh` (written by run_signer.sh: the
// hierarchical names of the keygen kept array KEPT and the key-valid register KVALID in the generated Verilog).
//   +SEED=<32 bytes, one hex byte per line> +MSG=<40 bytes> +EXP=<expected stream, one byte per line>
//   +PK=<40 bytes, public key P || root> +B=<b> +BD=<bDig> +H=<h> +NT=<nT>   (ignored for -DPROFILE)
//   +KEPT=<65,536 lines, the kept image>   warm: load the kept memory by $readmemh and set the key-valid register
//        (a backdoor into the generated Verilog: also the keygen's latched b; the keygen is NOT run in that run: `warm` is stated in RESULT)
//   +DUMPKEPT=<file> (cold) write the kept memory after the keygen ($writememh; reusable as +KEPT)
//   +OUT=<file> the captured stream, one byte per line   +STALL=1 a back-pressure pattern on outReady
//   +LIM=<cycle limit of the sign>   +KLIM=<cycle limit of the keygen, default 100000000>   +CAPN=<attemptCap, default 2^32>
//   +INJ=<1..8> an injection into the observed signals (negative controls, each must give RESULT FAIL; see the wires below)
//   +SEEDCHK=1 after the stream: load one changed seed byte, keyValid must drop and a sign must be refused (err code 3)
// Checks: the public key output after the keygen (cold), every stream byte equals EXP, the stream length, outData = 0 and
// outLast = 0 whenever outValid = 0 (no byte before the commit), valid/data/last unchanged from a stalled cycle to the
// accepting edge, outLast = 1 exactly on the final handshake, no output after the last byte, exactly one done within 200
// cycles of the last byte (else timeout), busy low again within 20,000 cycles of the end of the stream (the sweep), no err,
// and the stage at the valid bytes is the stream stage (18). The monitor keeps watching through the sweep and 64 cycles
// after it. Prints the keygen cycles (cold), the sign cycles up to the first valid byte (the commit) and up to the last
// byte, a PHASE line per stage change, and one RESULT line.
module tb_signer;
  reg clk = 0, rst = 1, kgStart = 0, signStart = 0, clr = 0, loadEn = 0, mLoadEn = 0, outReady = 1;
  reg [7:0] loadData = 0; reg [3:0] bIn = 0; reg [4:0] bDig = 0, hIn = 0, nTIn = 0; reg [32:0] capIn = 33'h100000000;
  wire busy, keyValid, err, done, outValid, outLast; wire [2:0] errCode; wire [4:0] stage; wire [7:0] outData;
  wire [31:0] pHi, rootHi; wire [63:0] pMid, pLo, rootMid, rootLo;
`ifdef PROFILE
  signerProfile dut(._gen_kgStart(kgStart), ._gen_signStart(signStart), ._gen_clr(clr), ._gen_loadEn(loadEn),
    ._gen_loadData(loadData), ._gen_mLoadEn(mLoadEn), ._gen_outReady(outReady), .clk(clk), .rst(rst),
`else
  signerTop dut(._gen_kgStart(kgStart), ._gen_signStart(signStart), ._gen_clr(clr), ._gen_loadEn(loadEn),
    ._gen_loadData(loadData), ._gen_mLoadEn(mLoadEn), ._gen_bIn(bIn), ._gen_bDig(bDig), ._gen_hIn(hIn),
    ._gen_nTIn(nTIn), ._gen_cap(capIn), ._gen_outReady(outReady), .clk(clk), .rst(rst),
`endif
    .busy(busy), .keyValid(keyValid), .err(err), .errCode(errCode), .done(done), .stage(stage), .outValid(outValid),
    .outData(outData), .outLast(outLast), .pHi(pHi), .pMid(pMid), .pLo(pLo), .rootHi(rootHi), .rootMid(rootMid),
    .rootLo(rootLo));
  always #5 clk = ~clk;
  reg [7:0] seed [0:31]; reg [7:0] msg [0:39]; reg [7:0] pkm [0:39]; reg [7:0] exp [0:8191]; reg [7:0] got [0:8191];
  reg [8*1024-1:0] fSeed, fMsg, fExp, fPk, fKept, fOut;
  integer i, b, bd, h, nt, lim, klim, stall, warm, haveOut, haveExp, havePk, n, cyc, kgCyc, first, last, bad, gateBad, holdBad;
  integer commitBad, errSeen, lenExp, signCyc, fd, prevStage, mism, ready_i, stCount, waitc, idleN;
  reg [7:0] held; reg haveHeld;
  reg [319:0] pkGot, pkWant;
  integer inj = 0, seedchk = 0, errMon = 0, doneCnt = 0, lateCnt = 0, lateBad = 0, lastBad = 0, sinceFinal = 0, seedBad = 0;
  reg afterSign = 0, heldPrev = 0, finalSeen = 0, timeoutBad = 0, sweepBad = 0, heldL = 0; reg [7:0] heldD = 0;
  // observed signals: the DUT's, with the injections of +INJ (negative controls of the bench: each must make RESULT FAIL)
  //   1 done suppressed   2 outLast early (byte 3)   3 outLast never   4 busy stuck after the stream (sweep stall)
  //   5 late valid bytes after done   6 stale key after a seed load (with +SEEDCHK)   7 data flips while stalled   8 done delayed beyond 200 cycles after the last byte
  reg donePend = 0, doneRel = 0;   // injection 8: the done pulse is held back until 260 cycles after the last byte
  always @(posedge clk) begin
    if (inj == 8 && done) donePend <= 1;
    doneRel <= (inj == 8) && donePend && sinceFinal >= 260 && !doneRel;
    if (doneRel) donePend <= 0;
  end
  wire doneO = (inj == 8) ? doneRel : (done & ~(inj == 1));
  wire outLastO = (inj == 3) ? 1'b0 : (outLast | (inj == 2 && outValid && n == 3));
  wire busyO = busy | (inj == 4 && afterSign);
  wire lateW = (inj == 5 && lateCnt >= 1 && lateCnt <= 3);
  wire outValidO = outValid | lateW;
  wire [7:0] outDataO = lateW ? 8'h55 : (outData ^ ((inj == 7 && heldPrev && outValid) ? 8'h01 : 8'h00));
  task pushByte(input [7:0] v); begin loadData <= v; @(posedge clk); end endtask
  initial begin
    if (!$value$plusargs("SEED=%s", fSeed)) $fatal(1, "no +SEED");
    if (!$value$plusargs("MSG=%s", fMsg)) $fatal(1, "no +MSG");
    haveExp = $value$plusargs("EXP=%s", fExp);
    havePk = $value$plusargs("PK=%s", fPk);
    warm = $value$plusargs("KEPT=%s", fKept);
    haveOut = $value$plusargs("OUT=%s", fOut);
    if (!$value$plusargs("INJ=%d", inj)) inj = 0;
    if (!$value$plusargs("SEEDCHK=%d", seedchk)) seedchk = 0;
    if (!$value$plusargs("B=%d", b)) b = 10;
    if (!$value$plusargs("BD=%d", bd)) bd = 10;
    if (!$value$plusargs("H=%d", h)) h = 5;
    if (!$value$plusargs("NT=%d", nt)) nt = 17;
    if (!$value$plusargs("LIM=%d", lim)) lim = 40000000;
    if (!$value$plusargs("KLIM=%d", klim)) klim = 100000000;
    if (!$value$plusargs("STALL=%d", stall)) stall = 0;
    if (!$value$plusargs("CAPN=%h", capIn)) capIn = 33'h100000000;
    $readmemh(fSeed, seed); $readmemh(fMsg, msg);
    if (haveExp) $readmemh(fExp, exp);
    if (havePk) $readmemh(fPk, pkm);
    for (i = 0; i < 8192; i = i + 1) got[i] = 8'hxx;
    lenExp = 20 + 220 * nt + 2 * (804 + 20 * h) + 1204;
`ifdef PROFILE
    lenExp = 6772;
`endif
    bad = 0; gateBad = 0; holdBad = 0; commitBad = 0; errSeen = 0; first = -1; last = -1; kgCyc = -1; n = 0;
    repeat (4) @(posedge clk);
    rst <= 0;
    @(posedge clk); #1;
    // the reset sweep of the signature buffer
    waitc = 0; while (busy && waitc < 20000) begin @(posedge clk); #1; waitc = waitc + 1; end
    if (busy) begin $display("ERROR: busy after the reset sweep"); bad = bad + 1; end
    $display("reset sweep: idle after %0d cycles", waitc);
    // the seed
    for (i = 0; i < 32; i = i + 1) begin loadEn <= 1; pushByte(seed[i]); end
    loadEn <= 0; @(posedge clk);
    bIn <= b; bDig <= bd; hIn <= h; nTIn <= nt;
    if (warm) begin
      #1;                                   // after the edge's non-blocking updates: no race with the register
      $readmemh(fKept, dut.`KEPT);
      dut.`KVALID = 1'b1;
      dut.`KGB = b;                         // the keygen's latched b (the kept address map depends on it)
      dut.`KGB2 = b;                        // the top's b register (latched at kgStart only; layer 2 reads it)
      @(posedge clk); #1;
      if (!keyValid) begin $display("ERROR: warm: keyValid not set"); bad = bad + 1; end
      $display("WARM: kept memory loaded from %0s by $readmemh and keyValid forced (keygen not run in this simulation)", fKept);
    end else begin
      kgStart <= 1; @(posedge clk); kgStart <= 0; #1;
      cyc = 1;
      while (busy && cyc < klim) begin
        @(posedge clk); #1; cyc = cyc + 1;
        if (cyc % 10000000 == 0) begin $display("KEYGEN progress %0d cycles", cyc); $fflush; end
      end
      kgCyc = cyc;
      pkGot = {pHi, pMid, pLo, rootHi, rootMid, rootLo};
      for (i = 0; i < 40; i = i + 1) pkWant[319 - 8*i -: 8] = pkm[i];
      $display("KEYGEN cycles %0d keyValid %0d", kgCyc, keyValid);
      if ($value$plusargs("DUMPKEPT=%s", fKept)) begin
        $writememh(fKept, dut.`KEPT); $display("kept memory written to %0s", fKept);
      end
      if (!keyValid) begin $display("ERROR: no keyValid after the keygen"); bad = bad + 1; end
      if (havePk && pkGot !== pkWant) begin $display("ERROR: public key output differs from the reference"); bad = bad + 1; end
      else if (havePk) $display("public key output equals the reference");
    end
    // the message, then the sign
    for (i = 0; i < 40; i = i + 1) begin mLoadEn <= 1; pushByte(msg[i]); end
    mLoadEn <= 0; @(posedge clk);
    signStart <= 1; @(posedge clk); signStart <= 0; #1;
    cyc = 1; prevStage = -1; haveHeld = 0; mon = 1; mcyc = 1;
    while (!doneO && !err && cyc < lim && sinceFinal <= 200) begin
      outReady <= (stall == 0) ? 1'b1 : ((cyc % 5 != 3) && (cyc % 7 != 0));
      @(posedge clk); #1; cyc = cyc + 1;
    end
    signCyc = cyc;
    errSeen = err;
    timeoutBad = (cyc >= lim) || (sinceFinal > 200);   // also: done arrived late (never within 200 cycles of the last byte)
    afterSign = 1;
    outReady <= 1;
    // the sweep after the stream: bounded return to idle, the monitor keeps watching (no more output, one done)
    waitc = 0; while (busyO && waitc < 20000) begin @(posedge clk); #1; waitc = waitc + 1; end
    sweepBad = busyO;
    repeat (64) @(posedge clk);
    #1; mon = 0;
    $display("SIGN cycles: first valid byte (commit) %0d, last byte %0d, bytes %0d, sweep afterwards %0d", first, last, n, waitc);
    mism = 0;
    if (haveExp) for (i = 0; i < lenExp && i < 8192; i = i + 1) if (got[i] !== exp[i]) mism = mism + 1;
    if (n != lenExp) begin $display("ERROR: stream length %0d, expected %0d", n, lenExp); bad = bad + 1; end
    if (haveExp && mism != 0) begin $display("ERROR: %0d stream bytes differ from the reference", mism); bad = bad + 1; end
    if (!haveExp) begin $display("ERROR: no +EXP"); bad = bad + 1; end
    if (timeoutBad) begin $display("ERROR: timeout (sign limit %0d cycles, or done later than 200 cycles after the last byte: %0d)", lim, sinceFinal); bad = bad + 1; end
    if (errSeen || errMon != 0) begin $display("ERROR: err code %0d", errCode); bad = bad + 1; end
    if (doneCnt != 1) begin $display("ERROR: done seen %0d times (must be exactly 1, within 200 cycles of the last byte)", doneCnt); bad = bad + 1; end
    if (sweepBad) begin $display("ERROR: busy still high %0d cycles after the stream (the sweep did not return to idle)", waitc); bad = bad + 1; end
    if (lastBad != 0) begin $display("ERROR: outLast wrong (must be 1 exactly on the final handshake): %0d cycles", lastBad); bad = bad + 1; end
    if (lateBad != 0) begin $display("ERROR: outValid after the last byte or outside the stream: %0d cycles", lateBad); bad = bad + 1; end
    if (gateBad != 0) begin $display("ERROR: outData nonzero while outValid = 0 (%0d cycles)", gateBad); bad = bad + 1; end
    if (holdBad != 0) begin $display("ERROR: valid/data/last changed while stalled (%0d)", holdBad); bad = bad + 1; end
    if (commitBad != 0) begin $display("ERROR: outValid outside the stream stage (%0d)", commitBad); bad = bad + 1; end
    if (haveOut) begin
      fd = $fopen(fOut, "w");
      for (i = 0; i < n && i < 8192; i = i + 1) $fwrite(fd, "%02x\n", got[i]);
      $fclose(fd);
    end
    // seed generation: a loaded byte of a new seed drops keyValid and a sign is refused (err code 3, no byte)
    if (seedchk) begin
      loadEn <= 1; pushByte(seed[0] ^ 8'h01); loadEn <= 0; @(posedge clk);
      if (inj == 6) begin #1; dut.`KVALID = 1'b1; end    // injection: the stale key stays valid
      @(posedge clk); #1;
      if (keyValid) begin $display("ERROR: seed byte loaded but keyValid still 1"); bad = bad + 1; end
      signStart <= 1; @(posedge clk); signStart <= 0; #1;
      seedBad = 0;
      repeat (12) begin @(posedge clk); #1; if (outValid) seedBad = 1; end
      if (!(err && errCode == 3) || seedBad) begin $display("ERROR: sign after a changed seed was not refused (err %0d code %0d valid %0d)", err, errCode, seedBad); bad = bad + 1; end
      else $display("seed change: keyValid dropped, sign refused (err code 3, no byte)");
    end
    if (bad == 0) $display("RESULT PASS %0s stream %0d bytes equal the reference, mismatches %0d, keygen cycles %0d, sign cycles to commit %0d, to last byte %0d", warm ? "warm" : "cold", n, mism, kgCyc, first, last);
    else begin $display("RESULT FAIL %0d problems, mismatches %0d, bytes %0d", bad, mism, n); $fatal(1, "FAIL"); end
    $finish;
  end
  // monitor: samples the values in force at each clock edge (the DUT's own view)
  reg mon = 0; integer mcyc = 0;
  always @(posedge clk) if (mon) begin
    mcyc = mcyc + 1;
    if (stage != prevStage) begin $display("PHASE stage %0d at cycle %0d", stage, mcyc); $fflush; prevStage = stage; end
    if (!outValidO && (outDataO !== 8'h00 || outLastO)) gateBad = gateBad + 1;
    if (outValidO && stage != 18) commitBad = commitBad + 1;
    if (outValidO && n >= lenExp) lateBad = lateBad + 1;
    if (outLastO !== (outValidO && n == lenExp - 1)) lastBad = lastBad + 1;
    if (outValidO && first < 0) first = mcyc;
    if (heldPrev && !(outValidO && outDataO === heldD && outLastO === heldL)) holdBad = holdBad + 1;
    if (doneO) doneCnt = doneCnt + 1;
    if (doneCnt > 0) lateCnt = lateCnt + 1;
    if (err) errMon = errMon + 1;
    heldPrev = outValidO && !outReady; heldD = outDataO; heldL = outLastO;
    if (outValidO && outReady) begin
      if (n < 8192) got[n] = outDataO; n = n + 1; last = mcyc;
      if (n == lenExp) finalSeen = 1;
    end
    if (finalSeen) sinceFinal = sinceFinal + 1;
  end
endmodule
