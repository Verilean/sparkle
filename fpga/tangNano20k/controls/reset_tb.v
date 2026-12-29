// Bounded functional control of the reset template (notes/fpga/io-boundary-plan.md §2.2 C4).
// The wrapper's core reset is compared every cycle with the template model:
//   Q1(t+1) = LOCK(t), Q2(t+1) = Q1(t), B1(t+1) = btn(t), B2(t+1) = B1(t),
//   R(t+1) = ~Q2(t) | POR(t) | ~B2(t)            (button pin active low)
// with initial Q1 = Q2 = 0, B1 = B2 = 1, R = 1, and POR taken from the wrapper.
// +RUN=n selects the stimulus; the run prints PASS or the first mismatching cycle.
`timescale 1ns/1ps
module reset_tb;
  reg clk = 0, lock_in = 0, btn = 1;   // btn = pin level: 1 released, 0 pressed
  wire tx; wire [5:0] led;
  matvec_top dut(.clk(clk), .rst(btn), .uart_rx_line(1'b1), .uart_tx(tx), .led(led));
  reg q1 = 0, q2 = 0, b1 = 1, b2 = 1, r = 1;
  integer t = 0, run = 0, errors = 0, porLow = -1;
  always #5 clk = ~clk;

  // stimulus per run, applied at negedge so it is stable at the next posedge
  always @(negedge clk) begin
    case (run)
      0: lock_in <= (t >= 20);                                         // LOCK rises once
      1: lock_in <= (t >= 20) && !(porLow >= 0 && (t == porLow + 30)) // 1-cycle dropout after POR
                    && !(porLow >= 0 && t >= porLow + 60 && t < porLow + 70); // 10-cycle dropout
      2: lock_in <= 1;                                                 // POR alone
      3: begin lock_in <= 1;                                           // button alone
           btn <= !(porLow >= 0 && ((t == porLow + 20) || (t >= porLow + 40 && t < porLow + 45)));
         end
      4: begin lock_in <= (t >= 5) && !(t >= 280 && t < 285);          // all overlapping
           btn <= !(t >= 283 && t < 290);
         end
      5: lock_in <= (porLow >= 0 && t >= porLow + 50);                 // LOCK low until after POR expiry
    endcase
  end

  always @(posedge clk) begin
    // compare before the update: the wrapper's register and the model hold the same cycle
    if (dut.u_core.rst !== r) begin
      errors = errors + 1;
      if (errors <= 3) $display("run %0d cycle %0d: rst %b, model %b", run, t, dut.u_core.rst, r);
    end
    if (porLow < 0 && dut.por === 1'b0) porLow = t;
    r  <= ~q2 | dut.por | ~b2;
    q2 <= q1;  q1 <= lock_in;
    b2 <= b1;  b1 <= btn;
    t = t + 1;
  end

  initial begin
    if (!$value$plusargs("RUN=%d", run)) run = 0;
    repeat (1600) @(posedge clk);
    if (errors == 0) $display("run %0d PASS (%0d cycles)", run, t);
    else $display("run %0d FAIL (%0d mismatches)", run, errors);
    $finish;
  end
endmodule
