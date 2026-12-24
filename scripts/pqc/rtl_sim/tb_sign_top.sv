`timescale 1ns/1ps
`include "warm_names.svh"
// Whole-top RTL bench of the signer demo (fpga/tangNano20k/pqc_sign_top.v: PLL stub, reset/LOCK gating, UART RX, SIGN frame,
// signerProfile, UART TX). Drives a request file over the serial line and writes the bytes the top sends to a response file.
//   +REQ=<hex file, one byte per line> +REQN=<bytes> +RESP=<out file> +KEPT=<kept image> (warm: the kept memory is loaded by
//   $readmemh and the key-valid and keygen-b registers are forced, a backdoor; absent: the first KEYGEN runs the real keygen)
//   +NFRAMES=<number of response frames expected, default 1>   +MAXCYC=<cycle limit>   -Ptb.BD=<bit period - 1> (default 16: 17 clk_div cycles per bit)
// Response framing is decoded here only to know when to stop (status, len, then len bytes).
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
  parameter BD = 16;
  localparam P = BD + 1;
  reg clk = 0, lock_in = 0, btn = 1, rx = 1;
  wire tx; wire [5:0] led;
  pqc_sign_top #(.BITDIV(BD)) dut(.clk(clk), .rst(btn), .uart_rx_line(rx), .uart_tx(tx), .led(led));
  always #5 clk = ~clk;
  integer cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;
  integer lastst = -1;
  always @(posedge clk) if (dut.u_frame.st !== lastst) begin lastst = dut.u_frame.st; $display("  frame state %0d at cycle %0d", lastst, cyc); $fflush; end
  reg [7:0] req [0:8191]; reg [7:0] resp [0:8191];
  reg [8*1024-1:0] fReq, fResp, fKept;
  integer flen, m, got, nf, nfr, nw, reqn, nresp = 0, txbad = 0, k, i, maxcyc, warm, fd, respLen, rel, bad = 0, t0;
  reg [7:0] mb; integer kk;
  // TX monitor
  initial forever begin
    @(negedge tx);
    repeat (P / 2) @(posedge clk);
    if (tx !== 1'b0) txbad = txbad + 1;
    for (kk = 0; kk < 8; kk = kk + 1) begin repeat (P) @(posedge clk); mb[kk] = tx; end
    repeat (P) @(posedge clk);
    if (tx !== 1'b1) txbad = txbad + 1;
    if ((^mb) === 1'bx) txbad = txbad + 1;
    if (nresp < 8192) resp[nresp] = mb; nresp = nresp + 1;
  end
  task send_byte(input [7:0] b);
    begin
      rx <= 0; repeat (P) @(posedge clk);
      for (i = 0; i < 8; i = i + 1) begin rx <= b[i]; repeat (P) @(posedge clk); end
      rx <= 1; repeat (P) @(posedge clk);
    end
  endtask
  integer j, c;
  initial begin
    if (!$value$plusargs("REQ=%s", fReq)) $fatal(1, "no +REQ");
    if (!$value$plusargs("REQN=%d", reqn)) $fatal(1, "no +REQN");
    if (!$value$plusargs("RESP=%s", fResp)) $fatal(1, "no +RESP");
    if (!$value$plusargs("MAXCYC=%d", maxcyc)) maxcyc = 400000000;
    if (!$value$plusargs("NFRAMES=%d", nfr)) nfr = 1;
    warm = $value$plusargs("KEPT=%s", fKept);
    $readmemh(fReq, req);
    lock_in = 0;
    repeat (50) @(posedge clk);
    lock_in = 1;
    // wait for the board's reset release (debounce + LOCK count) and the signer's reset sweep
    c = 0; while (dut.rst_core !== 1'b0 && c < 400000) begin @(posedge clk); c = c + 1; end
    rel = c; $display("reset released after %0d cycles", rel);
    if (dut.rst_core !== 1'b0) begin $display("ERROR: reset never released"); $fatal(1, "FAIL"); end
    c = 0; while (dut.u_frame.s_busy && c < 20000) begin @(posedge clk); c = c + 1; end
    $display("signer idle %0d cycles after the release", c);
    if (warm) begin
      #1;
      $readmemh(fKept, dut.u_frame.sg.`KEPT);
      dut.u_frame.sg.`KVALID = 1'b1;
      dut.u_frame.sg.`KGB = 4'd10;
      @(posedge clk); #1;
      $display("WARM: kept memory loaded from %0s, keyValid forced (the keygen is not run in this simulation); keyValid=%0d", fKept, dut.u_frame.s_keyValid);
    end
    t0 = cyc;
    // one request frame at a time: the UART has no flow control and the frame layer takes no byte between the first
    // response byte and the end of Clear (contract 5.1), so the host waits for the whole response and for busy to fall
    j = 0; nw = 0;
    while (j + 3 <= reqn) begin
      flen = {req[j+1], req[j+2]};
      for (m = 0; m < 3 + flen; m = m + 1) send_byte(req[j + m]);
      $display("frame %0d (cmd %0h len %0d) sent at cycle %0d", nw, req[j], flen, cyc);
      j = j + 3 + flen; nw = nw + 1;
      // wait for the response frame
      c = 0; got = 0;
      while (!got && c < maxcyc) begin
        @(posedge clk); c = c + 1;
        k = 0; nf = 0;
        while (k + 3 <= nresp && k + 3 + {resp[k+1], resp[k+2]} <= nresp) begin k = k + 3 + {resp[k+1], resp[k+2]}; nf = nf + 1; end
        if (nf == nw && k == nresp) got = 1;
      end
      if (!got) begin $display("ERROR: no complete response to frame %0d after %0d cycles", nw - 1, c); end
      c = 0; while (dut.u_frame.busy && c < 100000) begin @(posedge clk); c = c + 1; end
      $display("frame %0d answered: %0d response bytes so far, cycle %0d, busy low after %0d more", nw - 1, nresp, cyc, c);
      repeat (4 * P) @(posedge clk);
    end
    $display("response %0d bytes at cycle %0d, TX framing errors %0d, phase %0d, busy %0d", nresp, cyc, txbad, dut.u_frame.phase, dut.u_frame.busy);
    fd = $fopen(fResp, "w");
    for (j = 0; j < nresp && j < 8192; j = j + 1) $fwrite(fd, "%02x\n", resp[j]);
    $fclose(fd);
    if (txbad != 0) begin $display("RESULT FAIL TX framing"); $fatal(1, "FAIL"); end
    $display("RESULT DONE");
    $finish;
  end
endmodule
