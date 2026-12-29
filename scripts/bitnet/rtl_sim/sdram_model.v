// Behavioural SDR SDRAM model for the whole-top RTL test of the BitNet board top (notes/bitnet-tang20k/board-top.md).
// A Verilog counterpart of IP/BitNet/SDRAM/Model.lean for the commands the controller issues (ACT, READ, PRE, REF, MRS),
// (WRITE: the data beats are captured from `dq` on the command edge and the following BL-1 edges, wrapped inside the burst like the reads; a PRECHARGE
// less than BL-1+TWR edges after a WRITE, a PRECHARGE or READ during a write burst are violations `tWR` / `writeTrunc` / `wrToRd`.)
// with the same ASSUMED timings (clock.md, 40.5 MHz: tRCD 2, tRP 2, tRC 4, tRAS 3, tRFC 4, tMRD 2, max refresh gap 315 cycles, CL/BL from the
// mode register).  Not a vendor model.  Counts violations; `viol` must stay 0.  Word address {row(11), bank(2), col(8)}.
module sdram_model #(parameter TRCD = 2, TWR = 2, TRP = 2, TRC = 4, TRAS = 3, TRFC = 4, TMRD = 2, REFMAX = 315, RETENTION = 2430000) (
    input clk, input cke, input cs_n, input ras_n, input cas_n, input we_n, input [3:0] dqm,
    input [10:0] addr, input [1:0] ba, inout [31:0] dq
);
    reg [31:0] mem [0:(1<<21)-1];
    // `win`: set by the bench when the core was reset (the controller restarts its power-up sequence) and cleared by the next mode register set.
    // A refresh gap longer than REFMAX inside this window is not a protocol violation of the controller but the interruption by the reset: it is recorded
    // (`resetgap`) and must stay below RETENTION cycles (ASSUMED data retention, 60 ms = 2,430,000 cycles at 40.5 MHz; no datasheet value) or the stored image is lost.
    reg win = 0; integer resetgap = 0, resetgap_bad = 0;
    integer cyc = 0, viol = 0, nact = 0, npre = 0, nref = 0, nrd = 0, nwr = 0, nmrs = 0, maxgap = 0, refgap_bad = 0;
    reg mrs_done = 0; integer cl = 3, bl = 8;
    reg open_ [0:3]; reg [10:0] orow [0:3]; integer t_act [0:3]; integer t_pre [0:3]; integer t_rd [0:3];
    integer t_ref = -1000, t_mrs = -1000, last_ref = -1, first_ref_after_mrs = 0;
    // read data pipeline: schedule[cyc mod 32] = word address or -1
    integer sched [0:31]; integer k;
    reg [31:0] dq_drv = 32'd0; reg dq_oe = 0;
    assign dq = dq_oe ? dq_drv : 32'bz;
    initial begin for (k = 0; k < 4; k = k + 1) begin open_[k] = 0; orow[k] = 0; t_act[k] = -1000; t_pre[k] = -1000; t_rd[k] = -1000; t_wr[k] = -1000; end
                  for (k = 0; k < 32; k = k + 1) sched[k] = -1; end
    task bad(input [255:0] what); begin viol = viol + 1; $display("SDRAM VIOLATION %0s at cycle %0d (ba %0d addr %0h)", what, cyc, ba, addr); end endtask
    wire [2:0] cmd = {ras_n, cas_n, we_n};
    integer b, wa, burst_end;
    integer wr_left = 0, wr_i = 0, wr_base = 0; integer t_wr [0:3];
    always @(posedge clk) begin
        cyc <= cyc + 1;
        // write data of this edge (beat 0 is the one on the WRITE command edge, handled below)
        if (wr_left > 0) begin
            wa = (wr_base & ~(bl - 1)) | ((wr_base + wr_i) & (bl - 1)); mem[wa] = dq; wr_i = wr_i + 1; wr_left = wr_left - 1;
        end
        // read data of this edge: the first beat of a READ issued at edge s is driven after edge s + CL - 1
        if (sched[cyc % 32] >= 0) begin dq_drv <= mem[sched[cyc % 32]]; dq_oe <= 1; sched[cyc % 32] = -1; end
        else dq_oe <= 0;
        if (cke && !cs_n && cmd != 3'b111) begin
            if (cyc - t_mrs < TMRD && t_mrs >= 0 && cmd != 3'b000) bad("tMRD");
            if (cyc - t_ref < TRFC && cmd != 3'b111) bad("tRFC");
            case (cmd)
            3'b000: begin  // MODE REGISTER SET
                if (open_[0] | open_[1] | open_[2] | open_[3]) bad("refBankOpen(MRS)");
                cl = addr[6:4]; bl = (addr[2:0] == 3'd3) ? 8 : (addr[2:0] == 3'd2) ? 4 : (addr[2:0] == 3'd1) ? 2 : 1;
                t_mrs = cyc; mrs_done = 1; nmrs = nmrs + 1; win <= 0; end
            3'b011: begin  // ACTIVATE
                if (!mrs_done) bad("initOrder(ACT before MRS)");
                if (open_[ba]) bad("rowOpen");
                if (cyc - t_pre[ba] < TRP) bad("tRP");
                if (cyc - t_act[ba] < TRC) bad("tRC");
                open_[ba] = 1; orow[ba] = addr; t_act[ba] = cyc; nact = nact + 1; end
            3'b101: begin  // READ
                if (!mrs_done) bad("initOrder(READ before MRS)");
                if (!open_[ba]) bad("rowClosed");
                if (cyc - t_act[ba] < TRCD) bad("tRCD");
                if (wr_left > 0) bad("wrToRd");
                t_rd[ba] = cyc; nrd = nrd + 1;
                for (b = 0; b < bl; b = b + 1) begin
                    wa = {orow[ba], ba, addr[7:0]};
                    wa = (wa & ~(bl - 1)) | ((wa + b) & (bl - 1));
                    sched[(cyc + cl - 1 + b) % 32] = wa;
                end end
            3'b100: begin  // WRITE
                if (!mrs_done) bad("initOrder(WRITE before MRS)");
                if (!open_[ba]) bad("rowClosed");
                if (cyc - t_act[ba] < TRCD) bad("tRCD(WR)");
                if (wr_left > 0) bad("writeOverlap");
                t_wr[ba] = cyc; nwr = nwr + 1;
                wr_base = {orow[ba], ba, addr[7:0]}; wr_i = 0; wr_left = bl;
                wa = (wr_base & ~(bl - 1)) | ((wr_base + wr_i) & (bl - 1)); mem[wa] = dq; wr_i = wr_i + 1; wr_left = wr_left - 1; end
            3'b010: begin  // PRECHARGE (addr[10]: all banks)
                for (b = 0; b < 4; b = b + 1) if ((addr[10] || ba == b) && open_[b]) begin
                    if (cyc - t_act[b] < TRAS) bad("tRAS");
                    if (cyc - t_rd[b] < bl) bad("readTrunc");
                    if (wr_left > 0) bad("writeTrunc");
                    if (cyc - t_wr[b] < bl - 1 + TWR) bad("tWR");
                    open_[b] = 0; t_pre[b] = cyc;
                end
                npre = npre + 1; end
            3'b001: begin  // AUTO REFRESH
                if (open_[0] | open_[1] | open_[2] | open_[3]) bad("refBankOpen");
                for (b = 0; b < 4; b = b + 1) if (cyc - t_pre[b] < TRP) bad("tRP(REF)");
                if (last_ref >= 0 && mrs_done && t_mrs > last_ref) ; // first refresh after MRS: no gap check
                if (last_ref >= 0 && last_ref > t_mrs) begin
                    if (cyc - last_ref > maxgap) maxgap = cyc - last_ref;
                    if (cyc - last_ref > REFMAX) begin
                        if (win) begin if (cyc - last_ref > resetgap) resetgap = cyc - last_ref; if (cyc - last_ref > RETENTION) resetgap_bad = resetgap_bad + 1; end
                        else begin refgap_bad = refgap_bad + 1; bad("refreshMissed"); end
                    end
                end
                last_ref = cyc; t_ref = cyc; nref = nref + 1; end
            default: ;
            endcase
        end
    end
endmodule
