# PQC hardware signer: public test-key demo (Issue sparkle-pqc-release)

Labels: **measured** = a tool or simulation result of this tree; **estimate** = arithmetic. The VERIFY-only
place-and-route of `fit-report.md` is NOT signer fit and is never used as such here.

## 1. Synthesis of the signer top alone (step 1)

Input: `signerProfile` (official profile b = bDig = 10, h = 5, nT = 17 tied), generated Verilog from
`Tests/PQC/SignerTopHWVerilog.lean` at head 91999b51; the generated Verilog sha256 is
`d621965bbb18cd6df98111459b4f2f0bb9a8c406727b06cbc84dc730b335cae9` (equal to the one of the Icarus run in signer-plan.md section 12).
Flow: the pinned flake `fpga/tangNano20k/nix` (nixos-25.11 lock, yosys 0.55, nextpnr 0.9, apycula 0.28),
`yosys -p "read_verilog -sv F; synth_gowin -top signerProfile -json s.json"` (3 min 36 s, 8.9 GB peak).

**Measured** (yosys cell statistics, flattened; the generator inlines every unit, so there is no per-unit
breakdown, only the totals):

| resource | signer top | GW2AR-18 | ratio |
|---|---|---|---|
| LUT1+2+3+4 | 77,556 (4,129 + 9,074 + 16,886 + 47,467) | 20,736 | 3.74x |
| ALU (carry) cells | 1,065 | (in the same slices) | |
| MUX2_LUT5/6/7/8 | 28,676 (25,663 + 2,130 + 632 + 251) | (wide-mux resources of the slices) | |
| flip-flops (DFF*) | 32,496 | 15,552 | 2.09x |
| BSRAM (DPB 42 + DPX9B 5) | 47 | 46 | 1.02x |
| DSP | 0 | 48 | |

**It does not fit**: LUT4 misses by 3.7x (about 56,800 LUT over), FF by 2.1x (about 16,900 over), BSRAM by one block.
This is a yosys logic count; no placement or routing was run (nothing to route on a device this far over).

Top contributors (**estimate**, arithmetic from `fit-report.md` measured wrappers, not a breakdown of this netlist):
the top has seven Keccak-f sponges (keygen 1, digest 1, FORS 1, layer 4). A baseline sponge + core was measured
at about 10.8k LUT, 3.3k FF (fit-report), so seven are about 75k LUT and 23k FF, i.e. nearly all of the 77.6k LUT
and 70 % of the FF. The rest (about 3k LUT) is the sequencers and byte feeders.
