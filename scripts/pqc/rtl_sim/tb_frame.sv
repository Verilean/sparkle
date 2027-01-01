`timescale 1ns/1ps
// RTL test bench of the framed verifier (contract §5.1, VERIFY only): sends one frame over the
// valid/ready byte stream and collects the response until done.
//   +HEX=<payload hex file>  +CMD=<cmd byte> +LEN=<len field> +EXP=<expected status*256+payload or -1>
// The DUT module is chosen with -DFRAME_DUT=<name> (run_frame.sh sets it from the generated file):
// verifierFrameRtl (baseline core) or verifierFrameNarrowRtl (narrow Keccak core).
`ifndef FRAME_DUT
`define FRAME_DUT verifierFrameRtl
`endif
module tb;
  reg clk = 0, rst = 1, inValid = 0, outReady = 1;
  reg [7:0] inData = 0;
  wire inReady, outValid, busy, done; wire [7:0] outData; wire [2:0] phase;
  `FRAME_DUT dut(._gen_inValid(inValid), ._gen_inData(inData), ._gen_outReady(outReady),
                       .clk(clk), .rst(rst), .inReady(inReady), .outValid(outValid), .outData(outData),
                       .busy(busy), .done(done), .phase(phase));
  always #5 clk = ~clk;
  reg [7:0] mem [0:8191];
  reg [7:0] frame [0:8199];
  reg [7:0] resp [0:15];
  integer i, n, len, cmd, expv, cyc, nresp, sent, got;
  reg [8*1024-1:0] file;   // long enough for nix-develop temp paths
  initial begin
    for (i = 0; i < 8192; i = i + 1) mem[i] = 8'h01;   // padding bytes equal to a cmd code
    if ($value$plusargs("HEX=%s", file)) $readmemh(file, mem);
    if (!$value$plusargs("CMD=%d", cmd)) cmd = 1;
    if (!$value$plusargs("LEN=%d", len)) len = 6852;
    if (!$value$plusargs("EXP=%d", expv)) expv = -1;
    frame[0] = cmd; frame[1] = len >> 8; frame[2] = len & 255;
    for (i = 0; i < len; i = i + 1) frame[3 + i] = mem[i];
    n = 3 + len;
    repeat (4) @(posedge clk); rst <= 0; @(posedge clk);
    sent = 0; nresp = 0; cyc = 0; got = 0;
    while (!got && cyc < 400000) begin
      inValid <= (sent < n); inData <= frame[sent];
      @(posedge clk); cyc = cyc + 1;
      if (inValid && inReady) sent = sent + 1;
      if (outValid && outReady) begin resp[nresp] = outData; nresp = nresp + 1; end
      if (done) got = 1;
    end
    if (!got) $display("RESULT timeout cycles=%0d sent=%0d", cyc, sent);
    else if (expv < 0) $display("RESULT status=%0d len=%0d resp=%0d bytes cycles=%0d", resp[0], {resp[1], resp[2]}, nresp, cyc);
    else $display("RESULT status=%0d len=%0d payload=%0d cycles=%0d %s", resp[0], {resp[1], resp[2]},
                  (nresp > 3) ? resp[3] : -1, cyc,
                  ((nresp > 3 ? resp[0] * 256 + resp[3] : resp[0] * 256 + 255) == expv && sent == n) ? "PASS" : "FAIL");
    $finish;
  end
endmodule
