// Behavioural models of the Gowin GW2A block RAM primitives DPX9B and SDPX9B as the pinned yosys (0.55, brams_map.v) instantiates them
// (READ_MODE 0 = no output register, OCE ignored; the 9-bit-wide forms x9 / x18 / x36 only).  techlibs/gowin/cells_sim.v of that yosys has NO model of
// them (only the GW1N SP/SDP/DP, which the GW2A mapping does not use), so the gate-level simulation of the mapped netlist
// (scripts/bitnet/rtl_sim/run_top_gl.sh) needs these.  WRITTEN FROM THE DOCUMENTED BEHAVIOUR, NOT FROM A VENDOR MODEL: a model error would show as a mismatch
// against the RTL run, a consistent error would not.  Address decoding as brams_map.v `addrbe_always`: x9 word = AD[13:3]; x18 word = AD[13:4], byte
// enables AD[1:0]; x36 word = AD[13:5], byte enables AD[3:0].  The 18 kbit array is 2048 cells of 9 bit; a word of x18 / x36 is 2 / 4 consecutive cells.
// Both ports sample the old array contents at a clock edge (writes are non-blocking).  For simulation only.
module DPX9B (DOA, DOB, DIA, DIB, BLKSELA, BLKSELB, ADA, ADB, WREA, WREB, CLKA, CLKB, CEA, CEB, OCEA, OCEB, RESETA, RESETB);
    parameter READ_MODE0 = 1'b0, READ_MODE1 = 1'b0;
    parameter WRITE_MODE0 = 2'b00, WRITE_MODE1 = 2'b00;      // 0 normal (output holds during a write), 1 write-through, 2 read-before-write
    parameter BIT_WIDTH_0 = 18, BIT_WIDTH_1 = 18;
    parameter BLK_SEL_0 = 3'b000, BLK_SEL_1 = 3'b000;
    parameter RESET_MODE = "SYNC";
    parameter [287:0] INIT_RAM_00 = 0, INIT_RAM_01 = 0, INIT_RAM_02 = 0, INIT_RAM_03 = 0, INIT_RAM_04 = 0, INIT_RAM_05 = 0, INIT_RAM_06 = 0, INIT_RAM_07 = 0,
        INIT_RAM_08 = 0, INIT_RAM_09 = 0, INIT_RAM_0A = 0, INIT_RAM_0B = 0, INIT_RAM_0C = 0, INIT_RAM_0D = 0, INIT_RAM_0E = 0, INIT_RAM_0F = 0,
        INIT_RAM_10 = 0, INIT_RAM_11 = 0, INIT_RAM_12 = 0, INIT_RAM_13 = 0, INIT_RAM_14 = 0, INIT_RAM_15 = 0, INIT_RAM_16 = 0, INIT_RAM_17 = 0,
        INIT_RAM_18 = 0, INIT_RAM_19 = 0, INIT_RAM_1A = 0, INIT_RAM_1B = 0, INIT_RAM_1C = 0, INIT_RAM_1D = 0, INIT_RAM_1E = 0, INIT_RAM_1F = 0,
        INIT_RAM_20 = 0, INIT_RAM_21 = 0, INIT_RAM_22 = 0, INIT_RAM_23 = 0, INIT_RAM_24 = 0, INIT_RAM_25 = 0, INIT_RAM_26 = 0, INIT_RAM_27 = 0,
        INIT_RAM_28 = 0, INIT_RAM_29 = 0, INIT_RAM_2A = 0, INIT_RAM_2B = 0, INIT_RAM_2C = 0, INIT_RAM_2D = 0, INIT_RAM_2E = 0, INIT_RAM_2F = 0,
        INIT_RAM_30 = 0, INIT_RAM_31 = 0, INIT_RAM_32 = 0, INIT_RAM_33 = 0, INIT_RAM_34 = 0, INIT_RAM_35 = 0, INIT_RAM_36 = 0, INIT_RAM_37 = 0,
        INIT_RAM_38 = 0, INIT_RAM_39 = 0, INIT_RAM_3A = 0, INIT_RAM_3B = 0, INIT_RAM_3C = 0, INIT_RAM_3D = 0, INIT_RAM_3E = 0, INIT_RAM_3F = 0;
    output reg [17:0] DOA = 18'b0, DOB = 18'b0;
    input [17:0] DIA, DIB;
    input [2:0] BLKSELA, BLKSELB;
    input [13:0] ADA, ADB;
    input WREA, WREB, CLKA, CLKB, CEA, CEB, OCEA, OCEB, RESETA, RESETB;
    wire [18431:0] INIT = {INIT_RAM_3F, INIT_RAM_3E, INIT_RAM_3D, INIT_RAM_3C, INIT_RAM_3B, INIT_RAM_3A, INIT_RAM_39, INIT_RAM_38, INIT_RAM_37, INIT_RAM_36, INIT_RAM_35,
        INIT_RAM_34, INIT_RAM_33, INIT_RAM_32, INIT_RAM_31, INIT_RAM_30, INIT_RAM_2F, INIT_RAM_2E, INIT_RAM_2D, INIT_RAM_2C, INIT_RAM_2B, INIT_RAM_2A, INIT_RAM_29,
        INIT_RAM_28, INIT_RAM_27, INIT_RAM_26, INIT_RAM_25, INIT_RAM_24, INIT_RAM_23, INIT_RAM_22, INIT_RAM_21, INIT_RAM_20, INIT_RAM_1F, INIT_RAM_1E, INIT_RAM_1D,
        INIT_RAM_1C, INIT_RAM_1B, INIT_RAM_1A, INIT_RAM_19, INIT_RAM_18, INIT_RAM_17, INIT_RAM_16, INIT_RAM_15, INIT_RAM_14, INIT_RAM_13, INIT_RAM_12, INIT_RAM_11,
        INIT_RAM_10, INIT_RAM_0F, INIT_RAM_0E, INIT_RAM_0D, INIT_RAM_0C, INIT_RAM_0B, INIT_RAM_0A, INIT_RAM_09, INIT_RAM_08, INIT_RAM_07, INIT_RAM_06, INIT_RAM_05,
        INIT_RAM_04, INIT_RAM_03, INIT_RAM_02, INIT_RAM_01, INIT_RAM_00};
    reg [8:0] mem [0:2047];
    integer i;
    initial for (i = 0; i < 2048; i = i + 1) mem[i] = INIT[i * 9 +: 9];
    function [17:0] rd(input integer w, input [13:0] ad);
        integer l, base;
        begin rd = 18'b0;
            if (w == 9) rd[8:0] = mem[ad[13:3]];
            else begin base = 2 * ad[13:4]; for (l = 0; l < 2; l = l + 1) rd[9 * l +: 9] = mem[base + l]; end
        end
    endfunction
    // port A
    // an asynchronous reset acts on its own rising edge only in ASYNC mode; in SYNC mode (and for the clock branch) the reset is sampled at the
    // clock edge.  (A single always block sensitive to both let a reset that rises just after the clock edge, as in zero-delay gate-level simulation,
    // trigger an early synchronous reset and read.)
    always @(posedge RESETA) if (RESET_MODE == "ASYNC") DOA <= 18'b0;
    always @(posedge CLKA) begin
        if (1'b1) begin
            if (RESETA) DOA <= 18'b0;
            else if (CEA) begin
                if (WREA) begin
                    if (BIT_WIDTH_0 == 9) mem[ADA[13:3]] <= DIA[8:0];
                    else begin if (ADA[0]) mem[2 * ADA[13:4]] <= DIA[8:0]; if (ADA[1]) mem[2 * ADA[13:4] + 1] <= DIA[17:9]; end
                    if (WRITE_MODE0 == 1) DOA <= DIA; else if (WRITE_MODE0 == 2) DOA <= rd(BIT_WIDTH_0, ADA);
                end else DOA <= rd(BIT_WIDTH_0, ADA);
            end
        end
    end
    // port B
    // an asynchronous reset acts on its own rising edge only in ASYNC mode; in SYNC mode (and for the clock branch) the reset is sampled at the
    // clock edge.  (A single always block sensitive to both let a reset that rises just after the clock edge, as in zero-delay gate-level simulation,
    // trigger an early synchronous reset and read.)
    always @(posedge RESETB) if (RESET_MODE == "ASYNC") DOB <= 18'b0;
    always @(posedge CLKB) begin
        if (1'b1) begin
            if (RESETB) DOB <= 18'b0;
            else if (CEB) begin
                if (WREB) begin
                    if (BIT_WIDTH_1 == 9) mem[ADB[13:3]] <= DIB[8:0];
                    else begin if (ADB[0]) mem[2 * ADB[13:4]] <= DIB[8:0]; if (ADB[1]) mem[2 * ADB[13:4] + 1] <= DIB[17:9]; end
                    if (WRITE_MODE1 == 1) DOB <= DIB; else if (WRITE_MODE1 == 2) DOB <= rd(BIT_WIDTH_1, ADB);
                end else DOB <= rd(BIT_WIDTH_1, ADB);
            end
        end
    end
endmodule

// SDPX9B: write port A (CLKA, CEA is the write enable, DI, ADA, width BIT_WIDTH_0), read port B (CLKB, CEB, ADB, width BIT_WIDTH_1)
module SDPX9B (DO, DI, BLKSELA, BLKSELB, ADA, ADB, CEA, CEB, CLKA, CLKB, OCE, RESETA, RESETB);
    parameter READ_MODE = 1'b0;
    parameter BIT_WIDTH_0 = 36, BIT_WIDTH_1 = 36;
    parameter BLK_SEL_0 = 3'b000, BLK_SEL_1 = 3'b000;
    parameter RESET_MODE = "SYNC";
    parameter [287:0] INIT_RAM_00 = 0, INIT_RAM_01 = 0, INIT_RAM_02 = 0, INIT_RAM_03 = 0, INIT_RAM_04 = 0, INIT_RAM_05 = 0, INIT_RAM_06 = 0, INIT_RAM_07 = 0,
        INIT_RAM_08 = 0, INIT_RAM_09 = 0, INIT_RAM_0A = 0, INIT_RAM_0B = 0, INIT_RAM_0C = 0, INIT_RAM_0D = 0, INIT_RAM_0E = 0, INIT_RAM_0F = 0,
        INIT_RAM_10 = 0, INIT_RAM_11 = 0, INIT_RAM_12 = 0, INIT_RAM_13 = 0, INIT_RAM_14 = 0, INIT_RAM_15 = 0, INIT_RAM_16 = 0, INIT_RAM_17 = 0,
        INIT_RAM_18 = 0, INIT_RAM_19 = 0, INIT_RAM_1A = 0, INIT_RAM_1B = 0, INIT_RAM_1C = 0, INIT_RAM_1D = 0, INIT_RAM_1E = 0, INIT_RAM_1F = 0,
        INIT_RAM_20 = 0, INIT_RAM_21 = 0, INIT_RAM_22 = 0, INIT_RAM_23 = 0, INIT_RAM_24 = 0, INIT_RAM_25 = 0, INIT_RAM_26 = 0, INIT_RAM_27 = 0,
        INIT_RAM_28 = 0, INIT_RAM_29 = 0, INIT_RAM_2A = 0, INIT_RAM_2B = 0, INIT_RAM_2C = 0, INIT_RAM_2D = 0, INIT_RAM_2E = 0, INIT_RAM_2F = 0,
        INIT_RAM_30 = 0, INIT_RAM_31 = 0, INIT_RAM_32 = 0, INIT_RAM_33 = 0, INIT_RAM_34 = 0, INIT_RAM_35 = 0, INIT_RAM_36 = 0, INIT_RAM_37 = 0,
        INIT_RAM_38 = 0, INIT_RAM_39 = 0, INIT_RAM_3A = 0, INIT_RAM_3B = 0, INIT_RAM_3C = 0, INIT_RAM_3D = 0, INIT_RAM_3E = 0, INIT_RAM_3F = 0;
    output reg [35:0] DO = 36'b0;
    input [35:0] DI;
    input [2:0] BLKSELA, BLKSELB;
    input [13:0] ADA, ADB;
    input CEA, CEB, CLKA, CLKB, OCE, RESETA, RESETB;
    wire [18431:0] INIT = {INIT_RAM_3F, INIT_RAM_3E, INIT_RAM_3D, INIT_RAM_3C, INIT_RAM_3B, INIT_RAM_3A, INIT_RAM_39, INIT_RAM_38, INIT_RAM_37, INIT_RAM_36, INIT_RAM_35,
        INIT_RAM_34, INIT_RAM_33, INIT_RAM_32, INIT_RAM_31, INIT_RAM_30, INIT_RAM_2F, INIT_RAM_2E, INIT_RAM_2D, INIT_RAM_2C, INIT_RAM_2B, INIT_RAM_2A, INIT_RAM_29,
        INIT_RAM_28, INIT_RAM_27, INIT_RAM_26, INIT_RAM_25, INIT_RAM_24, INIT_RAM_23, INIT_RAM_22, INIT_RAM_21, INIT_RAM_20, INIT_RAM_1F, INIT_RAM_1E, INIT_RAM_1D,
        INIT_RAM_1C, INIT_RAM_1B, INIT_RAM_1A, INIT_RAM_19, INIT_RAM_18, INIT_RAM_17, INIT_RAM_16, INIT_RAM_15, INIT_RAM_14, INIT_RAM_13, INIT_RAM_12, INIT_RAM_11,
        INIT_RAM_10, INIT_RAM_0F, INIT_RAM_0E, INIT_RAM_0D, INIT_RAM_0C, INIT_RAM_0B, INIT_RAM_0A, INIT_RAM_09, INIT_RAM_08, INIT_RAM_07, INIT_RAM_06, INIT_RAM_05,
        INIT_RAM_04, INIT_RAM_03, INIT_RAM_02, INIT_RAM_01, INIT_RAM_00};
    reg [8:0] mem [0:2047];
    integer i, l;
    initial for (i = 0; i < 2048; i = i + 1) mem[i] = INIT[i * 9 +: 9];
    always @(posedge CLKA) if (CEA) begin
        if (BIT_WIDTH_0 == 9) mem[ADA[13:3]] <= DI[8:0];
        else if (BIT_WIDTH_0 == 18) begin if (ADA[0]) mem[2 * ADA[13:4]] <= DI[8:0]; if (ADA[1]) mem[2 * ADA[13:4] + 1] <= DI[17:9]; end
        else for (l = 0; l < 4; l = l + 1) if (ADA[l]) mem[4 * ADA[13:5] + l] <= DI[9 * l +: 9];
    end
    // an asynchronous reset acts on its own rising edge only in ASYNC mode; in SYNC mode (and for the clock branch) the reset is sampled at the
    // clock edge.  (A single always block sensitive to both let a reset that rises just after the clock edge, as in zero-delay gate-level simulation,
    // trigger an early synchronous reset and read.)
    always @(posedge RESETB) if (RESET_MODE == "ASYNC") DO <= 36'b0;
    always @(posedge CLKB) begin
        if (1'b1) begin
            if (RESETB) DO <= 36'b0;
            else if (CEB) begin
                DO <= 36'b0;
                if (BIT_WIDTH_1 == 9) DO[8:0] <= mem[ADB[13:3]];
                else if (BIT_WIDTH_1 == 18) begin DO[8:0] <= mem[2 * ADB[13:4]]; DO[17:9] <= mem[2 * ADB[13:4] + 1]; end
                else for (l = 0; l < 4; l = l + 1) DO[9 * l +: 9] <= mem[4 * ADB[13:5] + l];
            end
        end
    end
endmodule
