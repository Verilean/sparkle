# PQC fit on Tang Nano 20K (GW2AR-18): measurements and next candidate

Status: **not routed**. Every result below is "not completed within these limits", not a proof that the
design cannot route. Causes named here (theta/rho/pi wiring, wrapper muxes) are hypotheses.

`#verify_fpga` reports a logic-resource estimate only. Routing is not evaluated. Area fit and
routed+timing-met are separate gates.

## Conditions

- Netlists: yosys 0.55 (pinned flake, PR #239 branch), `synth_gowin`. Same `core.json` for every
  router run below.
- Place and route: nextpnr-himbaechel, GW2AR-LV18QN88C8/I7, 13.5 MHz constraint, 8 threads, seed 1.
  - "0.9" = pinned flake (nextpnr 0.9, apycula 0.28).
  - "0.11.1" = `fpga/tangNano20k/nix-next` (nixos-unstable, nextpnr 0.11.1, apycula 0.35). Experiment
    only; not the board flow.
- Diagnosis wrappers (`core_wrap.v`, `sponge_wrap.v`) drive inputs from an LFSR and fold outputs to a
  parity bit, so pins do not limit the design. They are for diagnosis only.

## Resources (yosys)

| design | LUT | MUX2 | FF | LUT % of 20,736 |
|---|---|---|---|---|
| Keccak core alone (wrapper) | 6,448 LUT4-equivalent (5.9k LUT) | 1.7k | 1,671 | 31 % |
| sponge + core (wrapper) | about 10.8k | 4.5k | 3.3k | 52 % |
| board top (verifier, frame, UARTs) | 12.4k | 1.7k | 1.6k | 60 % |

Cost split of the board top: Keccak core about 5.9k LUT, sponge wrapper about 4.7k LUT and 2.8k MUX2,
verifier + frame + UARTs about 1.8k LUT.

## Routing

| design | tool / router | cap | result |
|---|---|---|---|
| board top | 0.9 router1 | 4 h | not completed, about 5.6k overused wires |
| sponge + core | 0.9 router1 | 60 min | not completed, about 21.6k overused |
| core | 0.9 router1 | 60 min | not completed, about 5.3k overused |
| core | 0.9 router2 | 15 min | not completed, 4,237 overused (iter 17) |
| core | 0.11.1 router1 | 15 min | not completed, about 6.0k overused (placement 84 s) |
| core | 0.11.1 router2 | 15 min | not completed, 2,609 overused (iter 26) |
| core | 0.11.1 router2 | 60 min | not completed (exit 124); 2,530 at iter 30, 1,625 at 50, 1,410 at 70, 1,213 at 100, 1,203 at 122; flat at 1.1k–1.3k since about iter 95 |

Fmax from placement estimates (0.9): 98–104 MHz for the core. No routed timing exists.

Reading: with this seed, constraint, toolchain and 60-minute cap, the core alone (31 % LUT, in its
diagnosis wrapper) did not complete routing and its improvement flattened. That is not a proof that it
cannot route, and the diagnosis wrapper differs from the real top; placement and routing are not
linear in size. It is enough operational reason to try one different core configuration instead of
extending the same run further.

## Next candidate: a narrower permutation (estimate only, not built)

The contract allows "a faster permutation step" and other microarchitectures; one round per cycle is
not a fixed requirement. "Reuse the existing Keccak" means the baseline and the reference/test asset.
Any new core is an unapproved candidate with its own SHA and full re-verification against the same
references.

Permutation counts are from `contract.md` §4 (verify 920, sign about 85k, keygen about 629k).
The measured verifier already spends about 155 cycles per permutation (142,648 / 920), mostly loading at
2 cycles per byte, so the permutation step is not the only cost.

| candidate | cycles / perm (rough) | logic (rough) | state | sign at 13.5 MHz | keygen at 13.5 MHz |
|---|---|---|---|---|---|
| today: 1 round / cycle | 24 | 5.9k LUT | 1,600 FF | 0.15 s | 1.1 s |
| slice-parallel, 16 or 32 slices per cycle | about 50–100 | about 1.5–3k LUT (guess) | 1,600 FF or LUTRAM | 0.3–0.6 s | 2.3–4.7 s |
| slice-serial, a few slices per cycle | about 200–400 | under 1k LUT (guess) | 1,600 FF or BSRAM | 1.3–2.5 s | 9–19 s |
| lane-serial, 64-bit lanes in BSRAM | about 1,200–2,000 | under 1k LUT (guess) | 2 BSRAM | 7.5–12.6 s | 56–93 s |

Cycles here are the permutation alone at the counted permutations; logic sizes are guesses, to be
replaced by a yosys run of each candidate. The 100 ms / 1 s targets stay unconfirmed in every row.

Proposed order:

1. Build one slice-parallel candidate (16 or 32 slices per cycle), keep the same port contract as the
   current core, and check it against the current core's KATs and the Foundry vectors in JIT and RTL.
2. Measure it with `--no-route` (resources, placement Fmax), then a 15-minute router2 cap; extend only
   if overuse falls.
3. Only if it routes: sponge + core, then the board top, same settings.

## Narrow candidate: slice-parallel, 16 slices per cycle (built and measured)

Candidate, unapproved: `IP/Crypto/Keccak256Narrow.lean` (design and contract: notes/pqc/keccak-narrow.md;
baseline `keccakF1600HW` unchanged). 101 cycles per permutation (baseline 25). It matches the Lean
reference and the baseline core in JIT and the generated Verilog in Icarus (list in the note's test section);
this section is only the physical screening.

Conditions as above: yosys 0.55 `synth_gowin -top core_wrap` (pinned flake), nextpnr-himbaechel 0.11.1
(`nix-next`), GW2AR-LV18QN88C8/I7, 13.5 MHz, 8 threads, seed 1, `--router router2`. The wrapper
`scripts/pqc/fit/core_wrap.v` (+ `core.cst`) is **re-created from the description** (LFSR inputs, parity of all
outputs; the earlier wrapper file was not available in this checkout), so it is checked against the baseline
(next table).

Resources (yosys, same wrapper for both; baseline = `keccakF1600HW` regenerated and run through the same flow):

| design | LUT4 (yosys) | MUX2 | FF | note |
|---|---|---|---|---|
| baseline core, this wrapper | 6,428 | 2,022 | 1,680 | the earlier table has 6,448 LUT4-eq, 1,671 FF: the wrapper is equivalent |
| narrow candidate, this wrapper | 5,594 (nextpnr: 5,610, 27 % of 20,736) | 2,144 | 3,444 (22 % of 15,552) | -13 % LUT, 2.05x FF; no BSRAM |

The saving in logic is small: the ring needs a 3-way input select on every state bit (load / last-cycle new data /
rotate, plus hold as a clock enable). Flip-flops roughly double (state + the new-state collectors).

Placement (`--no-route`, 38 s): done, Fmax estimate **71.8 MHz** (PASS at 13.5 MHz). Not comparable to the
98 to 104 MHz in the baseline row (that was nextpnr 0.9; no 0.11.1 placement Fmax was recorded for the baseline).

Routing, 0.11.1 router2, 900 s cap (`timeout 900`), one run, not extended:

| iteration | 1 | 5 | 10 | 26 | 50 | 100 | 150 | 200 | 300 | 400 | 419 (last) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| overused wires | 8,041 | 1,027 | 810 | 727 | 457 | 265 | 283 | 269 | 202 | 115 | 171 |

Result: **not routed**, exit 124 after 900 s, 419 iterations, lowest overuse 106 (iteration 401), 171 at the last
iteration. No routed Fmax. The overuse fell steadily with noise (not flat) but did not reach zero in the cap. For
comparison the baseline core under the same tool and router: 2,609 at iteration 26, 1,213 at 100, flat 1.1k to 1.3k
at 60 minutes (table above); this candidate had 727 at 26 and 265 at 100.

Reading: with this seed, toolchain and a 15-minute cap, the narrow core came much closer (about 5x fewer overused
wires at the same iteration, about 7x at the end of 15 minutes (171 against 1,203 at the end of the baseline's 60 minutes)) but did not finish. That is not
a proof either way: one seed, one cap, the diagnosis wrapper, and the baseline's 15-minute and 60-minute numbers come
from different runs. The next step, if any, is a decision for the parent: a longer cap on this same netlist, or the
32-slice variant, or a cheaper register input select; none was run.

Record (files under the Job's report directory, not in the source tree): `narrow/pqc_keccak_narrow.sv`,
`narrow/fit/{core_wrap.v,core.cst,core.json,yosys.log,stat.txt,nextpnr_noroute.log,nextpnr_route.log,route.result,run_route.sh}`,
`narrow/baseline_same_wrapper/`.

| file | sha256 |
|---|---|
| generated RTL (`keccakNarrowTop`, from commit b8cc05ca2) | 50dfb072d61483460c16f1e483446dc34e35e74e4ef8a21c9fb6988f46c55bf8 |
| wrapper `core_wrap.v` | 71e13004af05ca37607d685897462e317d877d55905274136537d18936769e48 |
| netlist `core.json` (yosys 0.55) | 1d523c872cb625ff225c81648201a0af4ae0942504f0e1edd4fee110a149e588 |
| baseline RTL (regenerated, same wrapper) | f0d33fa5b8b176cddd023331272202f77aa62ec480334578b227bdee9622ae32 |
| baseline netlist | ff9de33fcc316bd8288ef3612255ec364633047ebe712c47866a7cd0775e6a45 |

### Narrow candidate, longer cap: routed

One extension of the same netlist (`core.json` sha256 1d523c87…), same settings, 60-minute cap, run as a cluster
job with 8 dedicated cores (`kjob-run-sparkle-pqcfit-7e38`). A first attempt on the shared host got 38 % CPU and
reached only iteration 29; it is kept as `route60_local_contended.log` and not used. The router is deterministic
here: iteration 26 gave 727 overused wires in both runs. (The baseline core's 60-minute run was on the same shared
host, so its wall-clock time is not comparable; compare by iteration.)

| iteration | 100 | 300 | 500 | 800 | 950 | 1,400 | 2,000 | 2,350 | 2,650 | 2,747 |
|---|---|---|---|---|---|---|---|---|---|---|
| overused wires | 265 | 202 | 130 | 56 | 26 | 154 | 85 | 19 | 14 | 0 |

Result: **routing complete**, exit 0, 33 min 14 s wall, 2,747 router2 iterations, peak RSS 346 MB.
Routed Fmax **49.76 MHz (PASS at 13.5 MHz)**; placement estimate was 71.83 MHz. Utilisation after routing:
LUT4 5,610 / 20,736 (27 %), MUX2_LUT5 2,109, DFF 3,444 / 15,552 (22 %), no BSRAM.

This is the core alone in the diagnosis wrapper, one seed, one toolchain (nextpnr 0.11.1, not the pinned board
flow). It is not a fit of the sponge or the board top. Routed `routed60.json` sha256
f433707c064659d8c3684ec787512d1d9d84ee5431d445cae4252d768e6a46c5 (kept outside the tree in pqc-rtl-out).

Next: sponge + narrow core, then the board top, same settings. The sponge keeps its own 25-lane copy of the state
(s0..s24); with the narrow core the result already sits in the core's registers after `done`, so removing that
copy is the first wrapper cut to try, measured separately.

## Sponge + narrow core (variant A: core swapped, sponge logic unchanged)

Built: `IP/PQC/SpongeHWNarrow.lean` (generated by `gen_sponge_hw.py --core narrow`), the verifier on it
(`gen_verifier_hw.py --core narrow`). Interface check, JIT KATs, Foundry vectors and the per-hash cycle change:
notes/pqc/sponge-narrow.md (all pass; +76 cycles per permutation, verifier 142,648 -> 212,567 cycles).

Conditions as above: yosys 0.55 `synth_gowin -top sponge_wrap` (pinned store path), nextpnr-himbaechel 0.11.1,
GW2AR-LV18QN88C8/I7, GW2A-18C, `--freq 13.5`, 8 threads, seed 1, `--router router2`. Wrapper
`scripts/pqc/fit/sponge_wrap.v` (+ `core.cst`): LFSR drives every sponge input (irregular stalls, varying
`inLast`, domain byte, output length), `start` whenever idle, all outputs folded into one parity bit. It is a
diagnosis wrapper and was not checked for functional coverage beyond keeping the logic alive (9.9k LUT remain).

| design | LUT4 | MUX2 (LUT5+6+7+8) | FF | placement Fmax | routing |
|---|---|---|---|---|---|
| baseline sponge + core (wrapper) | about 10.8k (52 %) | 4.5k | 3.3k | n/a | not completed (0.9 router1, 60 min, about 21.6k overused) |
| narrow core alone | 5,610 (27 %) | 2,109 | 3,444 | 71.83 MHz | routed, 33 min 14 s, 2,747 iterations, 49.76 MHz |
| **sponge + narrow core (variant A)** | **9,895 (47 %)** | 4,840 | 5,082 (32 %) | 66.96 MHz (`--no-route`, 96 s) | **routed, 184 s, 84 iterations, routed Fmax 96.77 MHz** |

Overused wires by iteration (router2, one run, `timeout 900` not reached): 1: 12,813; 5: 384; 10: 133; 20: 46;
30: 38; 40: 19; 50: 11; 60: 8; 70: 9; 80: 8; 84: 0. Exit 0. BSRAM 0/46.

Reading: with this seed and toolchain the sponge + narrow core routed in about 3 minutes, much faster than the
narrow core alone did (33 min) in its own wrapper, so the routing difficulty is not simply additive in LUTs.
Do not read that as a general result: one seed, one tool version (not the pinned board flow's nextpnr 0.9, which
was not run on this netlist), a wrapper with LFSR inputs, and the baseline sponge + core was only tried with
router1 (so the comparison with the baseline row mixes router and tool differences). The 96.77 MHz is the
router's own estimate at 13.5 MHz target, not a timing sign-off of the board top. Variant B (drop the
sponge's `s0..s24` copy) was not built: the plan only called for it if variant A did not route.

Record (under the Job's report directory, not in the tree): `sponge/pqc_sponge_narrow.sv`,
`A/{sponge_wrap.v,sponge.cst,sponge.json,yosys.log,stat.txt,nextpnr_noroute.log,nextpnr_route.log,route.result,run_yosys.sh,run_pnr.sh}`,
`spongeA_jit.log`, `spongeBase_jit.log`, `verifierA_foundry.log`.

| file | sha256 |
|---|---|
| generated RTL `spongeNarrowRtl` | e1db239ff4fe4da781898bb2138492921f6eade445db7db1b2dbd9e086cf2dd8 |
| wrapper `sponge_wrap.v` | bada8123cc63fc7c5884daec3c32e1767723a96028ccf12e4d0721d2af73ef0e |
| netlist `sponge.json` (yosys 0.55) | 189260533aaaff7b75f3f02536e47d9cebe6d94b9f5fe0cb2578cc3e5a7ee425 |

Next: the board top (verifier + frame + UARTs) on `VerifierHWNarrow`, same settings.
