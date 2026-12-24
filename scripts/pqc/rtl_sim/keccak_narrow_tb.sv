`timescale 1ns/1ps
// RTL test bench of the generated narrow Keccak-f core (module keccakNarrowTop, notes/pqc/keccak-narrow.md).
//   +VEC=<file from keccak_narrow_vectors.py>  +NV=<number of vectors>
// Cycle 0 = the cycle where start is high. Checks: reset values; every vector back to back (start on the done
// cycle, inputs replaced by their complement while busy) with `done` exactly once at +101, lanes = expected at
// done and unchanged for 5 cycles; start while busy ignored (second start at +37 with other inputs); reset in
// the middle of a run (idle, done 0, lanes 0, no done for 130 cycles) followed by a full call.
// Prints one line: RESULT ... PASS|FAIL, and ERROR lines.
module keccak_narrow_tb;
  reg clk = 0, rst = 1, start = 0;
  reg [63:0] in [0:24];
  wire [63:0] l [0:24];
  wire [4:0] round; wire done;
  keccakNarrowTop dut(._gen_start(start),
    ._gen_i0(in[0]), ._gen_i1(in[1]), ._gen_i2(in[2]), ._gen_i3(in[3]), ._gen_i4(in[4]), ._gen_i5(in[5]),
    ._gen_i6(in[6]), ._gen_i7(in[7]), ._gen_i8(in[8]), ._gen_i9(in[9]), ._gen_i10(in[10]), ._gen_i11(in[11]),
    ._gen_i12(in[12]), ._gen_i13(in[13]), ._gen_i14(in[14]), ._gen_i15(in[15]), ._gen_i16(in[16]),
    ._gen_i17(in[17]), ._gen_i18(in[18]), ._gen_i19(in[19]), ._gen_i20(in[20]), ._gen_i21(in[21]),
    ._gen_i22(in[22]), ._gen_i23(in[23]), ._gen_i24(in[24]), .clk(clk), .rst(rst),
    .l0(l[0]), .l1(l[1]), .l2(l[2]), .l3(l[3]), .l4(l[4]), .l5(l[5]), .l6(l[6]), .l7(l[7]), .l8(l[8]),
    .l9(l[9]), .l10(l[10]), .l11(l[11]), .l12(l[12]), .l13(l[13]), .l14(l[14]), .l15(l[15]), .l16(l[16]),
    .l17(l[17]), .l18(l[18]), .l19(l[19]), .l20(l[20]), .l21(l[21]), .l22(l[22]), .l23(l[23]), .l24(l[24]),
    .round(round), .done(done));
  always #5 clk = ~clk;
  reg [63:0] mem [0:2999];
  integer nv, errors, i, k, v, lat, ndone, w, fl;
  reg [8*1024-1:0] file;
  task cyc; begin @(posedge clk); #1; end endtask
  task setin(input integer vec, input integer inv); integer j; begin
    for (j = 0; j < 25; j = j + 1) in[j] = inv ? ~mem[50*vec + j] : mem[50*vec + j];
  end endtask
  function lanes_eq(input integer vec); integer j; begin
    lanes_eq = 1;
    for (j = 0; j < 25; j = j + 1) if (l[j] !== mem[50*vec + 25 + j]) lanes_eq = 0;
  end endfunction
  // Start vector `vec` in the current cycle (cycle 0), inputs complemented while busy; wait for done.
  // Leaves the sim in the done cycle (sampled) with lat = done cycle; checks done once and the lanes.
  task run_vec(input integer vec); begin
    setin(vec, 0); start = 1; cyc; start = 0; setin(vec, 1);
    lat = 1; ndone = 0;
    while (!done && lat < 200) begin cyc; lat = lat + 1; end
    if (lat != 101) begin errors = errors + 1; $display("ERROR vec %0d: done at +%0d (expected +101)", vec, lat); end
    if (!lanes_eq(vec)) begin errors = errors + 1; $display("ERROR vec %0d: lanes differ at done", vec); end
  end endtask
  initial begin
    if (!$value$plusargs("VEC=%s", file)) $finish;
    if (!$value$plusargs("NV=%d", nv)) nv = 21;
    $readmemh(file, mem);
    errors = 0; setin(0, 0);
    repeat (4) cyc; rst = 0; cyc;
    if (done !== 0) begin errors = errors + 1; $display("ERROR done high after reset"); end
    // back to back: each next start on the done cycle of the previous
    for (v = 0; v < nv; v = v + 1) begin
      run_vec(v);
      // done must be a single pulse (checked on the following cycle only when no start follows);
      if (v == nv - 1) begin
        fl = 1;
        for (k = 0; k < 6; k = k + 1) begin
          cyc;
          if (k == 0 && done) begin errors = errors + 1; $display("ERROR done wider than one cycle"); end
          if (!lanes_eq(v)) fl = 0;
        end
        if (!fl) begin errors = errors + 1; $display("ERROR lanes not stable after done"); end
      end
    end
    // start while busy: vector 0, second start (vector 1 inputs) at +37
    setin(0, 0); start = 1; cyc; start = 0; setin(0, 1); lat = 1; ndone = 0;
    for (k = 1; k < 140; k = k + 1) begin
      if (k == 37) begin setin(1, 0); start = 1; end else begin start = 0; setin(1, 1); end
      if (done) begin ndone = ndone + 1; if (k != 101) begin errors = errors + 1; $display("ERROR busy-start: done at +%0d", k); end
        if (!lanes_eq(0)) begin errors = errors + 1; $display("ERROR busy-start: lanes not vector 0"); end end
      cyc;
    end
    start = 0;
    if (ndone != 1) begin errors = errors + 1; $display("ERROR busy-start: %0d done pulses", ndone); end
    // reset in the middle of a run: vector 2, reset after 60 cycles
    setin(2, 0); start = 1; cyc; start = 0; setin(2, 1);
    repeat (59) cyc;
    rst = 1; repeat (2) cyc; rst = 0;
    ndone = done; fl = 1; for (k = 0; k < 25; k = k + 1) if (l[k] !== 64'd0) fl = 0;
    if (ndone != 0 || !fl || round !== 5'd0) begin errors = errors + 1; $display("ERROR after reset: done=%0d lanes0=%0d round=%0d", ndone, fl, round); end
    for (k = 0; k < 130; k = k + 1) begin cyc; if (done) begin errors = errors + 1; $display("ERROR done after reset at +%0d", k); end end
    run_vec(3);
    if (errors == 0) $display("RESULT %0d vectors back to back + busy start + reset mid-run: PASS", nv);
    else $display("RESULT %0d errors: FAIL", errors);
    $finish;
  end
endmodule
