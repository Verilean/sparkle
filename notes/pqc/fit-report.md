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
