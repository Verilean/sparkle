# Shared sponge: port protocol, arbiter, and what was measured (stage C)

Status: candidate, not approved. Revision 2 (section 10): ALL seven sponges of the signer top are on the one narrow shared sponge. The default files (`SignerTopHW`, `DigestHW`, `ForsSignHW`, ...) are unchanged and
byte-identical to the generators' default output. Everything here is behind generator options.
"Measured" means a run in this job; "estimate" means arithmetic.

## 1. Why a port

The seven sponges of the signer top (keygen 1, digest 1, FORS 1, layer 4) are never busy together: the top runs
the units one after another (signer-plan.md section 12), and every unit already waits for its own sponge's
`inReady` / `outValid` / `done`. Each sponge carries a 1,600-bit state and a Keccak-f core, which is the dominant
area (sign-demo.md: 77,556 LUT4 unshared). One sponge, time-multiplexed, keeps the units as they are and replaces
only the sponge instance by a port.

## 2. The port

One client at a time. The client adapter `IP.PQC.SpPort.spClient` returns one record `SpPort.SpCli` holding the client's
request signals (`req`, `ds`, `outLen`, `inValid`, `inByte`, `inLast`) next to the four response signals it passes through; the
arbiter's answers reach each client as four plain signals (`inReady`, `outValid`, `outByte`, `done`), not as a structure:

| signal | direction | meaning |
|---|---|---|
| `req` | client -> arbiter | level: set the cycle after the client's own one-cycle `start` pulse, cleared the cycle after its `done` |
| `ds` (8), `outLen` (16) | client -> arbiter | domain byte and output length, latched by the client at its `start` pulse, held while `req` is high |
| `inValid`, `inByte`, `inLast` | client -> arbiter | the absorb byte stream, exactly as the private sponge took it |
| `inReady` | arbiter -> client | 0 unless this client owns the grant AND the shared sponge has started AND the byte can be taken (see 3) |
| `outValid`, `outByte` | arbiter -> client | the squeeze stream; `outValid` is 0 unless this client owns the grant; `outByte` is meaningful only with `outValid` |
| `done` | arbiter -> client | one cycle, with the last squeezed byte; 0 unless this client owns the grant |

There is no `outReady`: every unit of this tree ties the sponge's `outReady` to true (read in the generated files:
the last argument of every `spongeHW` call is `Signal.pure true`), so the squeeze stream cannot be stalled by a
client. A client that needed back-pressure would need a response buffer; none does.

Protocol, one request:
1. The client pulses its own `start` (it has latched `ds` and `outLen`). `req` is high from the next cycle.
2. The arbiter, when no grant is held, grants the lowest-numbered requesting client (fixed priority), records the
   owner, `ds`, `outLen`, and pulses the shared sponge's `start` one cycle later.
3. From the cycle after that pulse (`started`) the owner's `inReady` is high whenever the arbiter's one-byte input
   register is empty or being emptied (`!bufV || sponge.inReady`). A byte accepted by the owner (`inValid && inReady`)
   is stored in the register and offered to the sponge on the next cycle; the sponge takes it when its own `inReady`
   is high. This register is what breaks the combinational path client -> sponge -> client in the Signal DSL: the
   shared sponge's inputs are registers only.
4. The squeeze stream goes from the sponge to the owner combinationally (gated by the grant).
5. The sponge's `done` releases the grant (owner, `started` cleared) and clears the client's `req`. The next grant can
   be given in the cycle after `done`; the sponge is idle again in that cycle, and the next `start` pulse comes one
   cycle later.

Invariants (what the arbiter and the Lean proof rely on):
- I1 at most one client has `inReady`, `outValid` or `done` high (they are all ANDed with the one-hot owner).
- I2 the sponge's `start` pulse only happens when no request is in flight (it follows a grant, and a grant needs
  `!act`; `act` is cleared only by the sponge's `done`, after which the sponge is idle).
- I3 the byte stream the sponge sees is the owner's byte stream, in order, with no byte lost or duplicated
  (a byte is stored only on `inValid && inReady`, and `bufV` is cleared only when the sponge takes it).
- I4 a request is always answered (assumption on the sponge: a started request with at least one input byte ends
  with `done`); a client that abandons a request in flight would hold the grant forever. No unit does: each runs its
  hash to `done` (the top has no path that resets a unit between `start` and `done` except the global reset).

Latency per request (estimate by reading the logic, checked by the cycle counts in section 6): start -> grant 2
cycles, first byte 1 cycle later than the private sponge, 1 cycle on the last byte, 1 cycle after `done`. About 3 to
5 cycles per request over the private sponge.

## 3. Generator options (default off = committed files byte for byte)

- `gen_digest_hw.py --port > IP/PQC/DigestHWPort.lean`, `gen_fors_sign_hw.py --port > IP/PQC/ForsSignHWPort.lean`:
  the unit takes the extra argument `spResp`, calls `SpPort.spClient` (the client half: `req`, latched `ds`/`outLen`)
  instead of `spongeHW`, and returns the request signals as extra flat outputs. The transformation is
  `scripts/pqc/sp_port_xform.py` (asserts every replacement it makes).
- `gen_signer_top_hw.py --shared > IP/PQC/SignerTopHWShared.lean`: the top calls the one shared narrow sponge
  (`SpongeHWNarrow`) from the arbiter registers, builds `respD` / `respF`, and assigns the arbiter registers after the
  units. The other units (layers, keygen) keep their private baseline sponge in this first revision.

## 4. Scope

Revision 1 converted DigestHW and ForsSignHW (partial sharing: one narrow shared sponge for two units, five private
baseline sponges). Revision 2 (this job, section 10) converts the other five: KeygenHW, WotsEncodeHW, WotsSignHW, WotsHW
(the three units inside the layer) and the layer's own node-hash sponge, so the signer top has ONE sponge for all seven
clients (`gen_signer_top_hw.py --shared-all`).

One finding that changed the arbiter (measured, JIT): `ForsSignHW` keeps `inValid` high after the byte it flagged
`inLast` (the private sponge stops it by dropping `inReady` while it pads). A first arbiter that only buffered one byte
let those extra bytes in and the signature was wrong (the FORS port unit test failed, the digest one passed, because the
digest has an end flag of its own). The arbiter now stops accepting after the accepted last byte until the next grant
(`aEndR`; the client's `inReady` is 0 in that window, exactly as the private sponge's was), and the arbiter test has
a scenario where clients keep `inValid` high after their last byte.

## 5. Tests (all JIT, measured in this job)

| test (`kjob lake exe ...`) | what | result |
|---|---|---|
| `pqc-sp-arbiter-jit-test` | 3 clients + the arbiter + ONE narrow sponge, byte feeders played by the bench; each client's bytes compared with `Shake256.sponge` of its own request; 8 scenarios (each alone; all three start in one cycle; staggered starts while another request absorbs or squeezes; one client twice in a row while another waits; clients that keep `inValid` high after their last byte; priority by index), a per-cycle monitor (at most one of `inReady`/`outValid`/`done`, no response to a client without a request) | ALL PASS, 0 monitor violations |
| same, control 1 | the arbiter also grants while a request is in flight (`mutGrant`): clients B and C receive wrong bytes | detected |
| same, control 2 | bit 0 of the response byte is inverted (`mutFlip`): all three clients wrong | detected |
| `pqc-digest-hw-port-jit-test` | the whole `DigestHW` unit test (28 checks incl. the official vector, 877 tries) with the unit in port form on one narrow sponge (generated test) | ALL PASS |
| `pqc-fors-sign-hw-port-jit-test` | the whole `ForsSignHW` unit test (25 checks) in port form | ALL PASS |
| `pqc-signer-top-hw-shared-jit-test` | the whole-signature top test (37 checks: reset sweep, keygen b = 1, 3,092-byte stream equal to the reference with back-pressure, message-bit control, error codes, seed/clr/keyValid controls, 8 meta/injection checks) with digest and FORS on the shared sponge | ALL PASS |

The two generated unit tests are the committed unit tests with only the top function replaced (scripts/pqc/
gen_port_unit_test.py); every original check, including its negative controls and meta-controls, runs unchanged.

### Cycles (measured, reduced parameters b = 1, bDig = 14, h = 1, nT = 1 for the top)

| | private (committed top, baseline core) | shared digest + FORS (narrow core), this job |
|---|---|---|
| whole signature, first byte / last byte (signer top, with back-pressure) | 1,455,824 / 1,472,468 (signer-plan.md section 12) | 1,646,514 / 1,671,351 |
| difference | | +190,690 / +198,883 |
| FORS unit, 2 trees, whole run (FORS unit test) | 769,013 (measured here, committed test) | 1,149,998 |
| arbiter alone, 74 B -> 52 B SHAKE256, start to done | 231 on the narrow sponge directly (sponge-narrow.md) | 233: the port adds 2 cycles for this request (measured, arbiter test) |
| keygen b = 1 | 150,520 | 150,520 (keygen is unchanged, still private) |

The difference is mostly the narrow core (+76 cycles per permutation, sponge-narrow.md), not the handshake: the
handshake costs about 2 cycles per request in the arbiter test.

The digest cycle question of revision 1 is answered in section 10.3: it was a test-infrastructure artifact (two tests
with the same `#sim` name), not a property of the design. The private DigestHW unit test measures 156,270 cycles for the
official vector (877 tries, 178 per try); revision 1's "225,632" for the private unit was the narrow port form's file.

## 6. What the arbiter's proof says (Lean, kernel-checked)

`IP/PQC/Proof/SpArbiter.lean` (main tree, no Mathlib, no `sorry`):
- `Arb.transparency`: if a client is granted at cycle `g` (the arbiter was free and the client requested), the register
  that buffers one byte is empty at `g`, the sponge's first `done` after the grant is at cycle `d`, and the pairs
  (byte, last) the client got accepted are well-formed, then over the cycles `g+1 .. d` the bytes the client receives are
  `F ds len ins`, where `ds`/`len` are the client's values at the grant and `ins` the list of pairs the client itself got
  accepted. `F` is a hypothesis: the sponge is an abstract service (`Svc`, `Svc.OK`): its contract is a busy flag with
  the handshake discipline (start accepted when idle, no response while idle, `done` only after an accepted pair with the
  last flag) and "a well-formed request returns `F ds len ins`". A private sponge with the same contract returns the same
  `F ds len ins` for the same request; that is the function-preservation statement. The theorem also shows that the list
  the shared sponge accepts equals the client's list (no byte lost, added or reordered) and that the buffer is empty after `d`.
- `Arb.inv` (the sponge is busy only while a grant is held; a `start` pulse only reaches an idle sponge with a grant
  held), `Arb.window` (the grant stays with the client until the first `done`, inclusive), `Arb.buffer_inv` (client list =
  sponge list ++ the pending byte), `Arb.excl_rdy/ov/dn` (at most one client sees `inReady`/`outValid`/`done`),
  `Arb.waiting_silent` (a client without the grant sees none of them, however long it waits).
- `#print axioms` (recorded by the build in the same file): `transparency` and `buffer_inv` and `window` depend on
  `propext`, `Quot.sound`; `inv` and `excl_rdy` on `propext` only. No `sorryAx`, no `Classical.choice`.

N clients (revision 2): `transparency` was already stated for any owner width `w` and any family of clients (the clients are
functions of the index), so it was never 2- or 3-client specific. What the Spec left abstract is the select `sel`. Added
in `SpArbiter.lean`: `prioAux` (the generated fixed-priority mux chain over clients `0 .. n-1`: the lowest requesting client,
else the last), `prioAux_bounds`, `prioAux_req` (the chain returns a requesting client if any client in range requests),
`prioAux_min` (no lower-numbered client requests), and `transparency_N`: for the `n`-client instance (owner register `w` bits,
`n <= 2^w`, no request from an index `>= n`, `sel = prioAux ...`), at a grant the selected client requests, no
lower-numbered client requests, and the transparency statement holds for it. The top of revision 2 is the instance `n = 7`,
`w = 3` (clients K, D, F, E, S, P, L). `#print axioms`: `transparency_N`, `prioAux_req`, `prioAux_min` depend on `propext`
and `Quot.sound` only; no `sorry`. The `hsel` hypothesis (the select is the chain) and `Spec` are transcriptions of the
generated text (same status as before).

`Arb.Spec` is a transcription: its fields are the arbiter's register equations (and the wiring of the sponge's inputs),
one per register of the generated arbiter (`sp_port_xform.py` `arb_tail`), written over `Signal.val`. **That the
generated Lean circuit satisfies `Spec` is not a theorem here**: the equations were written from the generator text and
the same text is what the JIT tests and the synthesis run, but there is no machine-checked bridge from
`signerTopHWShared` (a `circuit do` with the sponge inside the loop) to `Spec`. I started that bridge on the small
client adapter (`spClient`, three registers; the loop unfolds with `Signal.loopGo_eq`) and did not finish it for the
arbiter.

Not proved: Keccak/SHAKE (that is `F`), liveness (that a request is granted or answered; the theorem is about requests
that are granted and answered), the units' own functions, the signature. This is not a proof of the signature scheme.

## 7. Synthesis (measured, pinned flow of sign-demo.md: yosys 0.55, `synth_gowin -top signerProfile`, no placement)

The same flow on both designs, same head, profile top (b = bDig = 10, h = 5, nT = 17 tied); Verilog sha256
`7ff93d26...302911b` (unshared, committed top) and `c201cb2a...d444ad` (digest + FORS shared); about 4 min each.

| | LUT4 (LUT1+2+3+4) | ALU | MUX2 (LUT5..8) | FF | BSRAM | DSP |
|---|---|---|---|---|---|---|
| unshared top, 7 baseline sponges | 77,607 | 1,071 | 28,499 | 32,503 | 47 (DPB 42 + DPX9B 5) | 0 |
| shared digest + FORS (narrow), keygen and layers private | 67,098 | 1,032 | 24,683 | 31,065 | 47 | 0 |
| difference | -10,509 (-13.5 %) | | | -1,438 | 0 | |
| GW2AR-18 | 20,736 | | | 15,552 | 46 | 48 |

Partial sharing does **not** fit: 3.2x the LUTs, 2.0x the FFs, one BSRAM over. The 10.5 k LUT saved is about what the
arithmetic of two baseline sponges (about 10.8 k each) replaced by one narrow sponge (about 9.9 k) plus an arbiter predicts.

**Estimate (arithmetic from the two rows, not measured):** with all seven sponges on the one narrow sponge, using
the measured per-sponge figures of fit-report.md (baseline sponge + core 10.8 k LUT, 3.3 k FF; narrow 9.9 k LUT, 5.1 k FF)
the top would be about 77.6 k - 7 x 10.8 k + 9.9 k + about 0.5 k (arbiter) = 12.4 k LUT up to about 77.6 k - 7 x 10.1 k + 9.2 k
+ 0.5 k = 16.6 k LUT if the sponges in this netlist cost less than the standalone wrappers (the measured saving of
10.5 k for a net of one sponge points to about 10.1 k each); 15 k to 17 k is a fair range (about 72 to 82 %). FF about
32.5 k - 7 x 3.3 k + 5.1 k + 0.1 k = 14.6 k (94 % of 15,552; tight). BSRAM stays 47 (sharing does not touch the memories);
one over until a re-packing (signer-plan.md section 2: the 3 x 16,384 kept depth, about -8, estimate). So by arithmetic
the full sharing might fit LUT and FF, FF with almost no margin, and BSRAM needs the re-pack. Whether it places and routes
is unknown: no nextpnr was run.

## 8. RTL (Icarus 12.0, measured, reduced parameters b = 1, bDig = 14, h = 1, nT = 1)

Verilog of the shared reduced top (`signerTop` of `Tests/PQC/SignerTopHWSharedVerilog.lean`, sha256
`ed3e5c4c...2af74`), `scripts/pqc/rtl_sim/run_signer.sh ... --sv <that file>` with the Icarus 12.0 of the pinned store
path, cold (keygen in the run), no stall pattern; the reference stream from `pqc-signer-ref dump`:

| run | result |
|---|---|
| normal | `RESULT PASS`: cold stream of 3,092 bytes equal to the reference, 0 mismatches; keygen 150,521 cycles; first valid byte 1,646,515, last byte 1,661,970 cycles (the JIT run with back-pressure: 1,646,514 / 1,671,351; the first byte agrees); 630 s wall |
| `--mutate` (first expected byte corrupted) | `RESULT FAIL`, 1 mismatch (as it must) |
| `--inject 8` (done delayed beyond 200 cycles after the last byte; the new bench injection of step 0) | `RESULT FAIL` with "timeout ... or done later than 200 cycles after the last byte" (as it must). The first version of the injection delivered the delayed `done` as a two-cycle pulse (the bench also reported "done seen 2 times"); fixed to one cycle and re-run: `RESULT FAIL 1 problems` (the timeout/late-done error only; mismatches 0, bytes 3,092) |

Not run: the official-profile warm run (about 35 min for the unshared top; the shared top is slower per permutation) and the
seven bench injections 1 to 7 on the shared top. They are not needed for what this revision claims (the stream equals
the reference at reduced parameters) and were left for time.

## 9. The plan of revision 1 for the other five sponges: done in revision 2 (section 10)

What was planned was done as written: `--port` for the four unit generators and the layer (four clients: the three sub-units
and the layer's own node hash), `--shared-all` for the top (seven clients, owner register 3 bits), generated port-form unit
tests, the arbiter harness kept at three clients. Check 4 of the plan (units that abandon a request between `start` and
`done`, units that keep `inValid` high after `inLast`) was done by running every unit's full test in port form (section 10.1);
no unit hung the arbiter, and the `aEndR` rule of revision 1 covers the late-`inValid` case.

## 10. Revision 2: all seven sponges on one shared narrow sponge (this job)

"Measured" = run in this job. "Estimate" = arithmetic. Generators (defaults reproduce the committed files byte for byte,
checked): `gen_keygen_hw.py --port`, `gen_wots_hw.py --port`, `gen_wots_sign_hw.py --port`, `gen_wots_encode_hw.py --port`,
`gen_ht_layer_hw.py --port`, `gen_signer_top_hw.py --shared-all` (module `SignerTopHWSharedAll`), `--shared-all --kept3`
(module `SignerTopHWSharedAllKept3`, the candidate), `gen_keygen_hw.py --kept3` (the kept memory as three banks).

### 10.1 Tests (all JIT, measured; `kjob lake exe TARGET`; every target also builds)

| target | what | result |
|---|---|---|
| `pqc-wots-encode-hw-port-jit-test`, `pqc-wots-hw-port-jit-test`, `pqc-wots-sign-hw-port-jit-test`, `pqc-keygen-hw-port-jit-test`, `pqc-ht-layer-hw-port-jit-test` (and the revision 1 `pqc-digest-hw-port-jit-test`, `pqc-fors-sign-hw-port-jit-test`) | the unit's whole committed test (all checks incl. negative controls), generated (`gen_port_unit_test.py UNIT`): only the top function changes to the unit's port form + the arbiter (1 client; the layer: 4 clients E, S, P, L) + ONE narrow sponge | ALL PASS, 0 failed checks, every pk / signature byte / kept entry equal to the reference |
| `pqc-signer-top-hw-shared-all-jit-test` | the whole-signature top test (37 checks, as the unshared top) with all seven sponges on the shared sponge | ALL PASS: 3,092 bytes equal the reference; cold keygen b = 1 249,186 cycles; first byte 2,350,124, last 2,374,961 cycles (with back-pressure) |
| `pqc-signer-top-hw-shared-all-kept3-jit-test` | the same top with the keygen kept memory as three banks | ALL PASS, the same cycles (the bank select adds no cycle) |
| `pqc-kept-banks-jit-test` | direct test of the three banks (`kept_banks.py` text): all 41,392 addresses written and read back in order and in a strided order, the bank edges, a write in bank 1 with reads of banks 0 and 2, and a control that the test pattern separates the banks (24,404 of 24,576 sampled addresses differ from the next bank's) | ALL PASS |
| `pqc-keygen-hw-kept3-port-jit-test` | the keygen unit test (b = 1, 2, 3, negative controls) on the banked kept memory, port form | ALL PASS |

Control (c) of the keygen test pins the cycle count of a b = 2 run (297,433 for the private baseline-core unit). In port form on
the narrow core the b = 2 run takes 492,954 cycles (measured by the same test's earlier b = 2 run), so the generator rewrites that one
constant (`gen_port_unit_test.py`); the pk comparison of that check is unchanged.

The kept3 keygen unit's reduced runs (b <= 3) only touch banks 0 and 2 (the tree at b = 3 is 15 nodes; the surrogates, P, prf and
root sit above 40,940, i.e. bank 2). Bank 1 is first used by a b >= 9 tree, which no JIT run reaches (b = 9 is about 37 M cycles
estimated). That is why the bank test exists; the bank-1 use by the real unit (rdIdx map, node writes at `wptr2`) is NOT exercised
end to end. Estimate of the risk: the read and write paths use the same address slices as the bank test and the keygen's own
`addr`/`wptr2` registers; the unit test at b = 3 exercises banks 0 and 2 through the same logic.

### 10.2 Cycles, private (baseline core) vs port form on the one narrow sponge (measured, JIT)

| | private | shared narrow, port form | ratio |
|---|---|---|---|
| digest, official vector (877 tries) | 156,270 | 225,632 | 1.44 |
| FORS, 2 trees | 769,013 | 1,149,998 | 1.50 |
| WOTS public key (`wotsPk`), one leaf | 73,371 | 121,759 | 1.66 |
| WOTS sign (375 chain steps) | 46,097 | 76,181 | 1.65 |
| WOTS encode, per attempt | 117 | 196 | 1.68 |
| keygen b = 1 / 2 / 3 | 150,519 / 297,433 / 591,433 | 249,185 / 492,954 / 980,743 | 1.66 |
| layer 0 (h = 2) / layer 2 (b = 2) | 355,885 / 52,065 | 589,870 / 84,440 | 1.66 / 1.62 |
| whole signature, reduced (b = 1, bDig = 14, h = 1, nT = 1): first / last byte | 1,455,824 / 1,480,660 | digest+FORS only shared: 1,646,514 / 1,671,351; all seven shared: 2,350,124 / 2,374,961 | 1.61 first byte |

Per sponge call the cost is +79 cycles: 76 for the narrow core's permutation (101 against 25 cycles, sponge-narrow.md) and 3 for
the port (buffer register, grant, release). Exact check on the digest: 878 hashes (the seed hash and 877 tries) x 3 = 2,634 =
158,904 - 156,270, and 878 x 76 = 66,728 = 225,632 - 158,904 (see 10.3). At the profile (official parameters, a b = 10 keygen of about
123 M baseline-core cycles, estimate from keygen-report.md at 120.1 k cycles per leaf) the keygen alone would be about 1.66 times
that (estimate). The signer is slower by 1.6 times on the first byte; this is the price of the area.

### 10.3 The unexplained digest cycle number of revision 1: a name collision in the tests

Revision 1 saw 225,632 cycles for the committed private `DigestHW` unit test and for the narrow port form, and 158,904 for the
port form on the baseline core (a scratch run). Cause (found by renaming): `#sim NAME` writes the JIT C file as
`.lake/build/gen/sim/NAME_jit.c`, where NAME is the short (unqualified) name of the test's top function, and the test executable
reads that file at run time. The private test and the generated port test both defined `digTop`, and the build cache
(seeded from earlier builds) keeps the last file written, so one test ran the other's circuit. The same happened to every unit
test that has a generated port twin (`wotsHWTop`, `keygenHWTop`, `layTop`, ...): in this job the first private runs of WotsHW and KeygenHW
printed the port-form cycles (121,759 and 249,185) and the committed keygen control (c) failed on its pinned 297,433.
Control experiment: a renamed copy of the private digest test gave 156,270 cycles (178 per try), the documented value.
Fix in this revision: every test now has a unique `#sim` name (private tests got a `Priv` suffix, port tests `Port`, the shared tops
`Shared`, `SharedAll`, `SharedAllKept3`; a script check found no repeated `#sim` name under `Tests/PQC`). All figures in 10.1
and 10.2 are from runs after the rename. Consequence for revision 1: its port-form PASS results were obtained under the same hazard;
they were re-run here after the rename (digest, FORS, the 2-client top: ALL PASS again) and the cycle figures of revision 1 for
the port forms stand (digest 225,632 and FORS 1,149,998 are the real port-form numbers). A control (`pqc-digest-hw-port-base-jit-test`,
the port form on the BASELINE-core shared sponge) gives 158,904 cycles, i.e. exactly the private 156,270 plus 3 per hash.

### 10.4 BSRAM

`gen_keygen_hw.py --kept3`: the kept memory (41,392 bytes used) as three 16,384 x 8 banks (bank = address[15:14]; one extra
2-bit register for the read-side bank and one for the write-side bank) instead of one 65,536 x 8. Measured (yosys 0.55
`synth_gowin`, section 10.5): BSRAM 47 -> 39 (DPB 42 -> 34; DPX9B 5 unchanged), i.e. -8 as estimated in signer-plan.md section 2
and keygen-report.md. The target (<= 46) is met with 7 blocks to spare. The value of every kept byte is unchanged (bank test, keygen
unit test, whole-top test above). The 47th block named in sign-demo.md is gone.

Synthesis finding that cost time: the Signal DSL synthesiser does not accept a register whose next state is a bare `.map` slice
(`r <~ x.map (fun v => extractLsb' ..)`) when `r` is compared with `===`; the generated text ANDs the slice with a constant
(`kept_banks.bank_next`), and compares registers, not slices.

### 10.5 Synthesis (yosys 0.55 `synth_gowin`, measured; Verilog of this job's generator output)

Profile top (b = bDig = 10, h = 5, nT = 17 tied), `synth_gowin -top signerProfile` (no `-nowidelut`, as section 7), about 40 s and 0.9 GB:

| | LUT4 (LUT1+2+3+4) | ALU | MUX2 (LUT5..8) | FF | BSRAM | DSP |
|---|---|---|---|---|---|---|
| unshared top, 7 baseline sponges (section 7) | 77,607 | 1,071 | 28,499 | 32,503 | 47 | 0 |
| digest + FORS shared (section 7) | 67,098 | 1,032 | 24,683 | 31,065 | 47 | 0 |
| all seven shared, 65,536 x 8 kept (`--shared-all`) | 16,148 | 862 | 5,817 | 14,865 | 47 (DPB 42 + DPX9B 5) | 0 |
| all seven shared + three-bank kept (`--shared-all --kept3`) | 16,046 | 862 | 5,635 | 14,867 | 39 (DPB 34 + DPX9B 5) | 0 |
| GW2AR-18 | 20,736 | | | 15,552 | 46 | 48 |

(Verilog sha256 prefixes: `0501adbc5f895505` all seven shared; `620ba34952968e97` all seven shared + banks.) The estimate of
revision 1 was 15-17 k LUT, 14.6 k FF: measured 16.0 k / 14.9 k, inside it. LUT4 77 %, FF 95.6 %, BSRAM 85 %.

Board top (`pqc_sign_top` of the sign-demo branch: rPLL, reset, UART RX/TX, the frame layer `pqc_sign_frame`, wrapping the signer profile),
`synth_gowin -nowidelut -top pqc_sign_top`, 40 s: LUT4 14,905 (LUT1 56 + LUT2 1,754 + LUT3 10,526 + LUT4 2,569; without wide LUTs the
MUX2 cells are mapped to LUTs), ALU 966, FF 15,026 (96.6 % of 15,552), BSRAM 39, DSP 0, rPLL 1. The board files come from the
sign-demo branch: its `pqc_sign_frame.v`, `pqc_sign_top.v`, `pqc_sign.cst`, and the UART blocks generated from that branch's
`Tests/PQC/PqcBoardVerilog.lean` (the RX with the start-bit re-check; only in that branch). I did NOT merge the sign-demo branch into this
one: `git merge-tree` shows no textual conflict, but the merge brings 218 commits of other work (and changes `SignerTopHW.lean`
comments and the UART block); instead the merged tree was checked out into a scratch directory outside the repository for the
UART generation. The signer profile used is this job's, not the sign-demo branch's (same port list; the frame wires it unchanged).

Place and route (nextpnr, `--device GW2AR-LV18QN88C8/I7 --freq 13.5 --vopt family=GW2A-18C --seed 1`, the clock of the demo top; run once per tool):
- pinned nextpnr-himbaechel 0.9: no result. The analytical placer printed its first iteration (`type LUT4 ... legal = 463256`
  against `wirelen solved = 32118`) and then did not progress for 34 minutes of one CPU (stopped by me).
- nextpnr-himbaechel 0.11.1 (a toolchain change, as the instruction allows: the store path of that version was used directly,
  not the flake of the bitnet branch): `ERROR: Unable to find legal placement for all cells, design is probably at utilisation limit.`
  after 9 min 33 s. Reported utilisation: LUT4 16,009 / 20,736 (77 %), ALU 1,104, DFF 15,026 / 15,552 (96 %), BSRAM 39 / 46 (84 %),
  rPLL 1 / 2.
- apycula 0.35 / `gowin_pack`: not run (nothing placed). No Fmax, no bitstream, no timing number. **The design does not place on
  the device**, although the yosys counts are under the device totals.

Hypothesis, NOT verified: the failure is the FF density. The device has 15,552 FFs against 20,736 LUT sites (3 of 4 slices have a
register); a design at 96 % of the FFs with 77 % of the LUTs is a placement the legaliser cannot close. What I would try next
(estimates, none done): bring the FF count to about 90 % (13,900, i.e. -1,100 FF) by moving wide shift registers into BSRAM (the
layer's 800-bit node stack `stkR`, the 320-bit message register, the 256-bit seed and prf copies are candidates; 7 BSRAM blocks are
free), and by sharing the narrow core's 1,600-bit state registers with nothing else (they are needed); and re-run both nextpnr
versions with a few seeds.

### 10.6 RTL (Icarus 12.0, measured, reduced parameters b = 1, bDig = 14, h = 1, nT = 1)

Verilog `signerTop` of `SignerTopHWSharedAllKept3` (sha256 `2cec2c645495d5fc...`), `scripts/pqc/rtl_sim/run_signer.sh OUT --sv FILE`
(cold, no stall pattern; the script now accepts a banked kept memory for cold runs; `--warm` / `--dumpkept` are refused for it), the
reference stream from `pqc-signer-ref dump`:

| run | result |
|---|---|
| normal | `RESULT PASS`: cold stream of 3,092 bytes equal to the reference, 0 mismatches; keygen 249,187 cycles; first valid byte 2,350,125; last 2,365,580 cycles (the JIT run with back-pressure: 2,350,124 / 2,374,961, first byte agrees); 829 s wall |
| `--mutate` (first expected byte corrupted) | `RESULT FAIL`, 1 mismatch (as it must); 775 s |
| `--inject 8` (done delayed beyond 200 cycles after the last byte) | `RESULT FAIL`, 1 problem: "timeout ... or done later than 200 cycles after the last byte" (as it must); 776 s |

Not run: the official-profile warm run (it needs the single 65,536-line kept array; the banked top has three arrays, so
`--warm` is refused; also the shared top is slower per permutation than the 35 minutes of the unshared top) and the bench injections
1 to 7 on this top.

### 10.7 What is proved and what is not (kernel-checked part: `IP/PQC/Proof/SpArbiter.lean`, section 6)

Proved: the arbiter's transparency for any number of clients (the 7-client top is an instance), the priority select returns the
lowest requesting client, exclusivity, no byte lost/added/reordered, buffer empty after the response; axioms `propext`,
`Quot.sound`; no `sorry`. NOT proved: (1) that the generated circuit text satisfies `Spec` / `hsel` (later proved for the 3-client harness: section 13, and for the 7-client top `signerTopHWSharedAllKept3Tm`: section 14, the step from every fixpoint to `Signal.loop` under the strict-causality hypothesis `hc`, which is a theorem since section 15) (the bridge from the
generated Lean circuit, now the 7-client `signerTopHWSharedAllKept3` and its units, to the equations; the Verilog is not related to
the Lean text by a theorem either); (2) liveness (a request is eventually granted and answered; the proof is about requests that
are granted and answered; in the tests no unit hung, the monitor of the arbiter test found no violation); (3) Keccak/SHAKE correctness
(`F` is a hypothesis); (4) the units' own functions and the signature (the checks above are tests against the reference, not proofs);
(5) that the three-bank kept memory is equivalent to the 64 Ki one beyond the bank test and the unit tests (the unit's bank-1
use is not exercised, 10.1).

### 10.8 Contract

No CPU computes any part of the signature: the shared sponge, the arbiter and all units are generated hardware; the host only loads
the seed and message and reads the stream, as before. The arbiter adds no software step.

### 10.9 Not done

- Place and route (section 10.5): no placed design, no Fmax, no bitstream. Reducing the FFs and re-running is the next step.
- The official-profile warm RTL run; the bench injections 1 to 7 on the shared top; a b >= 9 JIT/RTL run exercising bank 1 of the
  kept memory.
- The Lean bridge from the generated circuit to `Spec`: done for the 3-client harness (section 13) and the 7-client signer top
  (section 14; its strict causality `hc` is proved in section 15); liveness.
- Merging the sign-demo branch into this one (see 10.5).
- Board flashing: not done, no bitstream.

## 11. Revision 3: FF/LUT reduction and place-and-route attempts (this job)

Goal: a placed and routed signer top. Result: **not reached**. nextpnr fails with "Unable to find legal placement" on every netlist
below, although FF use fell from 96 % to 81 % and LUT4 from 77 % to 65 %. No bitstream was built; nothing was flashed.

### 11.1 Changes (each its own commit; all values and cycle counts unchanged)

1. Sponge state lives in the narrow core (`gen_keccak_narrow.py --st`, `gen_sponge_hw.py --core narrow`): absorb XOR, pad and
   clear are core ports; the 1,600-bit copy in the sponge wrapper is gone. Measured (yosys): -1,600 FF.
2. Treehash node stack of the layer (5 x 160 FF) moves into the layer's signature memory above the signature
   (`gen_ht_layer_hw.py --port --stkmem`; byte-serial push/pop, two new FSM states). Measured: -800 FF, -800 LUT.
3. Core lanes 17..24 are never absorbed into (rate = 17 lanes): their absorb XOR path is removed. Measured: -1,040 LUT.
Default generator output without the new flags is byte-identical to the committed files.

### 11.2 Synthesis (measured: yosys 0.55, board top `pqc_sign_top`, `synth_gowin -nowidelut`)

| step | LUT4 (incl. ALU) | ALU | FF | BSRAM |
|---|---|---|---|---|
| start of job (profile top) | 16,046 | | 14,867 | 39 |
| 1 sponge state in core | | | 13,267 (profile top) | |
| 2 + stack in memory | 13,553 | 970 | 12,626 | 34 DPB + 5 DPX9B |
| 3 + lanes >= 17 | 12,513 | 970 | 12,626 | same |

Per unit (yosys, LUT / FF, measured before step 2 for the layer): Enc 257/791, Wots 369/951, WSign 529/1,141, Digest 779/1,366,
Keygen 784/1,023, Fors 938/1,243, Layer 2,456/4,071. Core with state: 6,401 LUT / 3,370 FF before step 3.
Of the FFs, about 7,000 are plain FF-to-FF (shift/rotate registers: a flip-flop whose D is another flip-flop).

### 11.3 Place and route (measured, nextpnr 0.11.1, himbaechel, apycula 0.35, 13.5 MHz)

All runs ended with "Unable to find legal placement for all cells" after 8 to 13 minutes: step 1 netlist seeds 1-5, step 1 with wide
LUTs, step 2 seeds 1-2, step 3 (nextpnr: LUT4 13,623 = 65 %, DFF 12,626 = 81 %) seeds 1-2, and two experiments that zeroed registers (FF 77 %)
or removed all clock-enable/reset control sets. Pinned nextpnr 0.9 on the step 1 netlist: no progress in the first placement
iteration for more than 46 minutes, cut at the 60-minute cap; not re-run on later netlists. No Fmax exists.

### 11.4 Site model (estimate from experiments, not a proof)

nextpnr-gowin packs a LUT with the FF it feeds; a FF fed by another FF takes a whole slice site. Estimate: sites = LUT4 (incl. ALU) +
FF - packed pairs, of 20,736. Synthetic designs with 6,000 FF-to-FF registers and random logic (measured): placed at
about 47 %, 57 % and 61 % LUT, failed at 63.7 %, 66 %; 11,000 FF + 11,957 LUT4 failed at once; 64 FF + 12,300 LUT placed in the SA phase.
Control sets were ruled out (all CE/reset tied: still failed). So the limit is about 90 % of sites, and this top needs about
21,000 (estimate; arithmetic from the counts above) against about 19,000. Further cut needed: about 2,000 sites, mostly FF-to-FF registers.

### 11.5 Tried and not kept

- Core processing 8 slices per cycle: sponge test passes (204 cycles/permutation) but 13,763 LUT / 13,667 FF (only -550 LUT, +240 FF).
- yosys `-abc9`, `-noalu`, wide LUTs: no gain. Explicit clear reordering in the core: no change.

### 11.6 Next steps (not done)

Replace the serial byte-rotating registers of the top and units (top: sR 256, prfR 256, pR 160, rootR 160, mR 320; each unit's P/S/adrs
copies, about 1,150 FF in the top alone) by byte memories (a synchronous read adds a cycle: addresses must be issued early), or share
registers that are live in disjoint phases; then re-run P&R (0.11.1 and 0.9, several seeds), `gowin_pack -d GW2A-18C` with apycula 0.35
(`env -u PYTHONPATH`), sha256 into the report artifacts.

### 11.7 Tool store paths (nix)

yosys 0.55 `/nix/store/r7rnx2kqjmb0c9jkrgdym83ndhs159va-yosys-0.55`; nextpnr 0.11.1 `/nix/store/w1m6981cx7b5qc2c4byz8293izvba9i3-nextpnr-0.11.1`;
nextpnr 0.9 `/nix/store/s1jkwvgqls3inb5hzskp65h8rkzap05i-nextpnr-0.9`; apycula 0.35 `/nix/store/msk547k7w3yz8g30wv6hgyc2168r6j5a-python3.14-apycula-0.35`;
iverilog 12.0 `/nix/store/49sr1m6qw81ja2hzlva163qlvj5vqmnq-iverilog-12.0`.
Board top: overlay the sign-demo branch files (UART, BoardTop, board Verilog, `.cst`) on this tree, generate the signer Verilog from
`Tests/PQC/SignerTopHWSharedAllKept3Verilog.lean`, synthesize `pqc_sign_top`.

### 11.8 Tests on the final state (measured)

All nine port-form tests ALL PASS on the final generators: digest, fors-sign, wots-encode, wots, wots-sign, keygen (kept3), ht-layer
(h = 2 and the full h = 5 layers 0 and 1), sp-arbiter, and the 7-client signer top (37 checks, 3,092 bytes equal to the reference;
keygen 249,186 cycles, first byte 2,350,124, last byte 2,374,961: the same as before this revision).
RTL (Icarus 12.0, reduced b = 1, bDig = 14, h = 1, nT = 1, Verilog `signerTop` of `SignerTopHWSharedAllKept3`, sha256 `6d528121bb43...7c44`):
normal run PASS (3,092 bytes equal, keygen 249,187 cycles, commit 2,350,207, last byte 2,365,662); `--mutate` FAIL as required.

## 12. Revision 4: byte memories for the serial registers; the signer top is placed and routed (this job)

"Measured" = run in this job. "Estimate" = arithmetic. Nothing was written to a board, nothing flashed. The tests use test keys only; no CPU computes any
part of the signature (the memories are generated hardware, the host only loads seed and message and reads the stream).

### 12.1 What changed (each its own commit, generator flag, default output byte-identical: checked by regenerating every default file and `diff`)

All serial byte-rotating registers that the feeders read at the top byte become byte memories (`Signal.memory`, read-old, one cycle latency; yosys
maps them to LUT-RAM `RAM16SDP4` and BSRAM: the BSRAM count stays 39 + 5 (34 DPB + 5 DPX9B), the 68 `RAM16SDP4` are new). A shift-register of N bytes
becomes a ring of N bytes with a pointer; a rotation reads the byte at the pointer and increments it, a shift-in writes at the pointer and increments
it. The read address is the NEXT pointer of the NEXT consumer, predicted from registers and the sponge's `inReady` input (never from a unit output:
that would be a combinational loop in the generated text), so the read data is the byte the register would show at the top. Cycle counts are unchanged.

| commit (flag) | what | FF removed (estimate: the register widths) |
|---|---|---|
| `gen_signer_top_hw.py --topmem` | top: sR 256, prfR 256, pR 160, rootR 160, mR 320 become three memories (S, M, and B = prf + P + root); prf is zeroed by a destructive read; the sweep zeroes the memories | 1,152 |
| `gen_digest_hw.py --port --dmem` | digest: the 112-byte load chain (prf, P, root, m) becomes one memory with four region rings | 896 |
| `gen_wots_hw.py`, `gen_wots_sign_hw.py`, `gen_fors_sign_hw.py` (`--port --psmem`, `scripts/pqc/ps_mem.py`) | P || S (52-byte load chain) as one memory each | 3 x 416 |
| `gen_keygen_hw.py --port --kept3 --smem` | the seed S as a 32-byte ring memory (exact for any number of loaded bytes) | 256 |
| `gen_ht_layer_hw.py --port --stkmem --umem` | the layer uses the WOTS and WOTS-sign memory units | (the two units above) |
| `gen_signer_top_hw.py --topmem --umem` | module `SignerTopHWSharedAllKept3Tm`, the candidate | |

Not changed (still registers): the layer's own P/M/left/val/root registers, the WOTS-encode unit (P || M 40 bytes), the `cur` node registers (160 each),
the top's mCur, rR, idxSh (500 FF), the keygen's P. The generators of the unit files are `--port` only (the private forms are unchanged).

Limit (by design, documented): in the digest and in the P || S units a LOAD resets the region pointers to 0, which is exact for complete loads (112
or 52 bytes, as the top and all tests do) but not for a partial load: the keygen unit's own test (1 + 32 bytes) found exactly that for S and the S ring is
therefore addressed from the write pointer (exact for any count). The top's own rings are exact for any count (their pointers are the shift count).

### 12.2 Tests after the last change (all measured, `kjob lake exe`; JIT)

| test | result |
|---|---|
| `pqc-digest-hw-port-mem-jit-test` | ALL PASS, official vector 877 tries, 225,632 cycles (the same as the port form) |
| `pqc-fors-sign-hw-port-mem-jit-test`, `pqc-wots-hw-port-mem-jit-test`, `pqc-wots-sign-hw-port-mem-jit-test` | ALL PASS |
| `pqc-keygen-hw-kept3-port-mem-jit-test` | ALL PASS (the first version with pointers reset to 0 FAILED control (c), the partial-load check; fixed as described) |
| `pqc-ht-layer-hw-port-mem-jit-test` and `... full` (h = 5, layers 0 and 1) | ALL PASS / ALL PASS (full) |
| `pqc-sp-arbiter-jit-test` | ALL PASS (unchanged unit; its own negative controls print the expected crosses) |
| `pqc-wots-encode-hw-port-jit-test` | unchanged unit, see the report |
| `pqc-signer-top-hw-shared-all-kept3-tm-jit-test` (`--topmem --umem`) | ALL PASS, 37 checks, 3,092 bytes equal the reference, keygen 249,186 cycles, first byte 2,350,206, last 2,375,043: the same numbers as the committed `...-kept3-jit-test` of HEAD 0b44eb28 (measured here: 2,350,206 / 2,375,043; the 2,350,124 / 2,374,961 of section 11.8 were from before the stack commit) |

Extra cycles: none (the read address is computed one cycle ahead).

### 12.3 Synthesis and place and route (measured; yosys 0.55 `synth_gowin -nowidelut -top pqc_sign_top`, board top of the sign-demo branch; nextpnr 0.11.1 himbaechel, apycula 0.35, 13.5 MHz, device GW2AR-LV18QN88C8/I7)

| netlist | LUT1-4 | ALU | FF | RAM16SDP4 | BSRAM | nextpnr |
|---|---|---|---|---|---|---|
| start (HEAD 0b44eb28, re-synthesised here) | 12,513 | 970 | 12,626 | 0 | 34 + 5 | all seeds: "Unable to find legal placement" |
| + top memories (`--topmem`) | 12,620 | 996 | 11,524 | 24 | 34 + 5 | seeds 1, 2: legalisation failure |
| + units (`--topmem --umem`, the candidate) | 12,783 | 1,112 | 9,255 | 68 | 34 + 5 | 3 of 5 seeds placed and routed |

(LUT1-4 are the sum of the LUT1..LUT4 cells without ALU; with ALU: 13,483 / 13,616 / 13,895. The 12,513 of the 11.2 table is this LUT1-4 sum, not "incl. ALU".)
Candidate in nextpnr: LUT4 14,613 / 20,736 (70 %, including ALU 1,286 and the `RAM16SDP4` slices), DFF 9,663 / 15,552 (62 %), RAM16SDP4 68 / 648,
BSRAM 39 / 46 (84 %).

Candidate netlist (profile top `pqc_sign_top`, Verilog sha256 `7e4cdbe3c501...`, `signerProfile` of `SignerTopHWSharedAllKept3Tm` at HEAD
cea59de6): seeds 1 to 5 of 0.11.1: seeds 1, 3, 4 placed and routed ("Program finished normally"), seeds 2, 5 "Unable to find legal placement". Fmax after routing
(clock `clk_div`, 13.5 MHz target): seed 1 76.41 MHz, seed 3 80.17 MHz, seed 4 68.64 MHz (all PASS at 13.5 MHz). `gowin_pack -d GW2A-18C` (apycula 0.35,
`env -u PYTHONPATH`) packed seeds 1 and 3 (7,261,470 bytes each): sha256 of the seed 1 bitstream `cc02dd77dd6fbd6eaf37f494293dbdc8a213b4336ffbdd436d9623422d605c01`,
seed 3 `5d4e76d77bd171c962e9c8ed066b3451d17679eec262eb8eab33481c3bdcc784`. The bitstreams are kept outside the repository (the job's state directory), NOT committed, NOT flashed.
Pinned nextpnr 0.9 on the same netlist (once, as asked): "Unable to find legal placement for cell ... of type 'RAM16SDP4'" after about 70 M attempts in the
HeAP placer; a second run with `--placer-heap-cell-placement-timeout 0`: no progress after the BSRAM step of the first analytical iteration for about 20 minutes (the same picture as in 11.3), stopped by me.
So pinned 0.9 gives no result on this netlist; 0.11.1 does.

The site model of 11.4 (about 21,000 sites needed against about 19,000) is consistent with this: the FF-to-FF shift registers removed here are about
3,400 FF (12,626 to 9,255); the netlist now places in 3 of 5 seeds, i.e. it is near the limit but under it.

### 12.4 RTL (Icarus 12.0, reduced b = 1, bDig = 14, h = 1, nT = 1, `signerTop` of the candidate, Verilog sha256 `7f66f30dfc69...`)

| run | result |
|---|---|
| normal | `RESULT PASS`: cold stream of 3,092 bytes equal to the reference, 0 mismatches; keygen 249,187 cycles; commit 2,350,207; last byte 2,365,662 (the same as section 11.8); 787 s wall |
| `--mutate` (first expected byte corrupted) | `RESULT FAIL`, as required; 784 s |

(`scripts/pqc/rtl_sim/run_signer.sh OUT --sv FILE [--mutate]`, iverilog 12.0 at the store path of 11.7; the Verilog is `Tests/PQC/SignerTopHWSharedAllKept3TmVerilog.lean` output, `scripts/pqc/gen_tm_test.sh` derives that test.)

### 12.5 Not done

- Pinned 0.9: no placement (first run: legalisation error for a `RAM16SDP4` cell; second run with the attempt limit removed: no progress for about 20 minutes, stopped). No 0.9 Fmax.
- No hold/setup timing sign-off beyond the nextpnr report; no on-board run; no flashing.
- The remaining serial registers listed in 12.1 are still registers (the layer's own P/M/left/val/root, WOTS-encode, the `cur` registers, mCur/rR/idxSh).
- Seeds 2 and 5 do not place: the margin is small (LUT4 70 %, plus `RAM16SDP4` slices); a further cut (the items above) would raise it. Estimate, not measured.
- The official-profile (b = 10) warm RTL run and bench injections 1 to 7 were not run (as in 10.6).

## 13. Arbiter bridge (3-client harness)

Item (1) of 10.7, for the 3-client harness only. File: `IP/PQC/Proof/SpArbiterBridge.lean` (main tree, no Mathlib, no `sorry`,
no new axiom). Built by `lake build IP.PQC.Proof.SpArbiterBridge` (also in the formal-proofs steps of `.github/workflows/build.yml`).

### 13.1 What is proved

For the generated harness `Tests/PQC/SpArbiterHarness.lean` (`spHarness`; inputs bundled as `HIn`), with `mutGrant` low at every
cycle, the `Arb dom 2` built from the harness's own signals (`hArb x busy F`: the ten arbiter registers, `S` = the ports of the
narrow sponge, clients 0/1/2 = A/B/C from the three `spClient` adapters, index 3 never requests, `sel = selIdx`, `cg = canGrant`;
`busy`, `F` are the ghost parts of `Svc`):

- `hArb_spec : (∀ t, x.mutGrant.val t = false) → (hArb x busy F).Spec` — every field of `Arb.Spec` (wiring, reset values,
  register next-state equations, `cgDef`), from the definitions.
- `hArb_sel`, `hArb_none` — the `hsel` (priority chain, `n = 3`) and `hnone` hypotheses of `Arb.transparency_N`.
- `harness_transparency` — `Arb.transparency_N` for the harness (`n = 3`, `w = 2`).
- `hArb_ports` (with `mutFlip` low) — the harness output ports are the `Arb`'s client views: `inReadyX = rdy`, `outValidX = ov`,
  `doneX = dn`, `outByteX = S.outByte`, `busy = act`; the clients' byte inputs are the harness inputs.
- `hArb_req` — the request registers are the clients' own (`spClient`): low at reset, set by `startX`, cleared by `dn`.
- `hArb_sponge` — `S.inReady/outValid/outByte/done` are the ports of `spongeHWNarrow` fed by the arbiter registers.

How: `spHarnessInt` is the generated `circuit do` text with a wider return record; `spHarness_eq` (`rfl`) shows the harness
output is its `out` field, so a change of the generated text breaks the proof. A `circuit do` is `Signal.loop` of its register
next-state function (`nextOf`/`viewOf`, definitional). The next-state equations of the harness, the narrow sponge, the client
adapter and the control registers of the narrow Keccak core are transcribed (`hNext`, `spNext`, `clNext`, `kCtlNext`) and checked
by `rfl` (`hshape`, `spshape`, `clshape`, `kshape`). The harness loop's fixpoint equation (`Sparkle.Verification.LoopProps.loop_unfold`)
needs its body to be strictly causal; that is proved from `kdone_agree` (the core's `done` depends only on its `start` input
before the cycle, through its five control registers), `sp_agree` (the sponge's `inReady`/`done`) and `cl_agree` (the client's
`req`/`ds`/`outLen`), with the loop-agreement lemma `loop_proj_agree`.

### 13.2 Axioms (`#print axioms`, recorded by the build)

`hArb_spec`, `harness_transparency`, `hArb_sel`, `hArb_none`, `hArb_ports`, `hArb_req`, `hArb_sponge`, `hfacts`, `hshape`,
`sp_agree`, `kdone_agree`, `spHarness_eq`: `[propext, Classical.choice, Quot.sound]`. `cl_agree`, `cl_req`, `loop_proj_agree`:
`[propext, Quot.sound]`. No `sorryAx`. `Classical.choice` enters through the definitions of the generated circuits (even the
`rfl` theorem `spHarness_eq` depends on it), not through a proof step.

### 13.3 What stays a hypothesis

- `hS : (hArb x busy F).S.OK` — the abstract sponge contract of section 6: the handshake/busy discipline of the narrow sponge,
  `done` only after an accepted last byte, and "a request returns `F ds len ins`". Nothing about Keccak/SHAKE is proved.
- The per-request premises of `transparency`: a grant at `g`, an empty buffer at `g`, the first `done` at `d`, a well-formed input.
- The normal configuration: `mutGrant` low (for `Spec`), `mutFlip` low (for the port link of `outByte`).

### 13.4 Not proved

- The 7-client signer top is not covered here: its bridge is section 14 (`signerTopHWSharedAllKept3Tm` only; the other
  `--shared-all` variants are not bridged).
- That the narrow sponge satisfies `Svc.OK`; Keccak/SHAKE correctness; liveness (a request is eventually granted/answered);
  the signature; the Verilog (no theorem relates it to the Lean text).

## 14. Arbiter bridge (the 7-client signer top)

The bridge of section 13, now for the real top `signerTopHWSharedAllKept3Tm` (`gen_signer_top_hw.py --shared-all --kept3
--topmem --umem`): its 7-client selection and response wiring is connected to `Arb.Spec` (`w = 3`, `n = 7`). Files (main tree,
no Mathlib, no `sorry`, no new axiom):

- `IP/PQC/Proof/SpArbiterTopArb.lean` (hand-written): `TInt` (the internal signals the bridge reads), `tArb V busy F : Arb dom 3`
  (the ten arbiter registers, `S` = the ports of the narrow sponge, clients 0..6 = K, D, F, E, S, P, L read from the units'
  `spReq/spDs/spLen/spInValid/spInByte/spInLast` and the layer's `e/s/p/l` outputs; index 7 never requests; `sel = selIdx`,
  `cg = canGrant`), `TF V` (the register equations of the generated arbiter lines, over the fields of `V`), and the theorems
  that are generic in the view `V`.
- `IP/PQC/Proof/SpArbiterTop.lean`: the link to the real top and the main results.

### 14.1 How the proof is tied to the generated text

No text is copied. Three small commands in `SpArbiterTop.lean` read the ELABORATED definition of the generated top
(`circuit do` elaborates to `runCircuitH inits body`) and add kernel-checked definitions that reuse its terms:
`#cdo_regs` (`TS`, the register types), `#cdo_body` (`topBody`, `topInits`), `#cdo_widen` (`topBodyW`: the same body,
register writes untouched, with the final `return r` replaced by `return (TInt.mk ... r)`, the fields read by NAME from
the binders in scope at the return: `aActR` .. `aEndR`, `shSp`, `kg`, `dig`, `fors`, `lay`, `canGrant`, `selIdx`; a
generator change that renames or removes one of them makes the command fail).

- `top_run : tOut x = viewOf (tI x) (tB x) (Signal.loop (nextOf (tI x) (tB x)))` — the generated top IS the view of its
  body at the loop of its next-state function; `tInt x` is the widened view at that same loop, and
  `tOut_eq : tOut x = (tInt x).out`.
- `TS_eq` — the register types are the 42 slots listed (32 sequencer registers, then aActR .. aEndR).
- For ANY state signal `live` (no hypothesis): `tview` (the arbiter registers of the view are slots 32..41 of the state),
  `tnext0` (reset values), `tnextS` (each arbiter slot of the next-state signal at `t + 1` is the generated `aXxx <~ ...` line read
  at `t`), `tcomb` (`canGrant`, `selIdx`, the shared sponge), `tunits` (each unit with the port arguments it is called with):
  all `Eq.refl`, checked by the kernel.
- `tf_fix`: at any fixpoint of the top's next-state function `tN x` (any state signal that satisfies all 42 register
  equations of the generated top), the view satisfies `TF`.

### 14.2 What is proved

Generic in a view `V` with `TF V` (`SpArbiterTopArb.lean`):

- `tArb_spec_of : TF V → (tArb V busy F).Spec`; `tArb_sel` (`hsel`, priority chain over 7 clients), `tArb_none` (`hnone`, index 7);
  `tArb_transparency` (`Arb.transparency_N` with `n = 7`, `w = 3`).
- `tArb_clients` — client `k` reads exactly the unit's own request outputs (keygen 0, digest 1, FORS 2, layer e/s/p/l 3..6).
- `port_eq` — the port arguments a unit is called with (`PortOK`: the generated `rdyX`, `ovX`, `shByte`, `dnX`) are
  `A.rdy k`, `A.ov k`, `A.S.outByte`, `A.dn k` at every cycle; `port_wait` — while client `k` does not own the grant, the unit
  sees no `inReady`, `outValid`, `done` (the wait; `Arb.excl_*`: at most one unit sees each of them);
  `port_outs` / `port_ins` — the response bytes and accepted bytes of client `k` are those on the unit's own port.
- `client_transparency` — for client `k` granted at `g` and answered by the first `done` at `d`: the bytes it receives are
  `F ds len ins` of its own latched `ds`/`len` and of the bytes it got accepted; the shared sponge accepted exactly those bytes;
  and for ANY dedicated sponge `S'` with the same contract (`S'.OK`, `S'.F = F`) given the same `ds`, `len` and accepted input
  list, `S'.outs = A.cOuts k`: the unit receives the same byte list after the replacement as before it.

For the top (`SpArbiterTop.lean`):

- `top_spec_fix`: at any fixpoint of the top's register equations, `(tArb (tV x live) busy F).Spec` (no hypothesis).
- `top_spec`, `top_sel`, `top_none`, `top_transparency`: the same for the actual signals `tInt x` of the generated top, under
  `hc` (below).
- `top_units` (no hypothesis): the shared sponge is `spongeHWNarrow` fed by the arbiter registers, and keygen / digest / FORS /
  layer are called with the port signals of clients 0 / 1 / 2 / 3..6 (`PortOK`).
- `top_client_transparency`: `client_transparency` for the top, any client `k`.
- `top_digest`: the per-unit statement written out for the digest (client 1) on its own port signals: no `inReady`/`outValid`/`done`
  while not owner; for each granted and answered request, the bytes on its `spOutValid`/`spOutByte` inputs are
  `F spDs spLen ins` of its own outputs. The other six clients are the same instantiation of `client_transparency`,
  `port_outs`, `port_wait`, `top_units` with `k = 0#3, 2#3 .. 6#3`.

### 14.3 Axioms

`tArb_spec_of`, `tArb_sel`, `tArb_transparency`, `port_eq`, `port_wait`, `port_outs`, `port_ins`,
`client_transparency` (`SpArbiterTopArb.lean`) and `top_run`, `tOut_eq`, `tview`, `tnext0`, `tnextS`, `tcomb`, `tunits`,
`tf_fix`, `top_spec_fix`, `top_fix`, `tf_top`, `top_spec`, `top_sel`, `top_none`, `top_transparency`, `top_units`,
`top_digest`, `top_client_transparency` (`SpArbiterTop.lean`): `[propext, Classical.choice, Quot.sound]`.
`tArb_none`: `[propext, Quot.sound]`. `tArb_clients`, `TS_eq`: no axioms. No `sorryAx`. As in 13.2, `Classical.choice`
enters through the definitions of the generated circuits, not through a proof step.

### 14.4 What stays a hypothesis

- `hc : StrictlyCausal (nextOf (tI x) (tB x))` — no longer a hypothesis: proved in section 15 (`top_hc`,
  IP/PQC/Proof/SpArbiterCausal.lean), and `top_spec'`, `top_sel'`, `top_transparency'`, `top_client_transparency'` are the
  theorems above without it. (Originally: the top's next-state function is strictly causal, i.e. every feedback path through
  the units, memories and the sponge passes through a register; it is what makes `Signal.loop` a fixpoint, `loop_unfold`.)
- `hS : (tArb ... ).S.OK` — the abstract sponge contract (section 6): Keccak/SHAKE correctness and the handshake discipline of
  the narrow sponge.
- The per-request premises of `transparency` (grant at `g`, empty buffer at `g`, first `done` at `d`, well-formed input).
- That each unit's behaviour depends on its sponge only through the port contract and is latency-insensitive (the units are
  correct with a dedicated sponge whatever its latency / wait states): the theorems give the same byte lists, not the same
  cycle timing as a dedicated sponge. For the digest, section 15.2 proves the unit side (`digest_stutter`: inserted wait
  cycles with no port event change nothing the digest does); keygen, FORS and the layer remain as stated here.

### 14.5 Not proved

- that the narrow sponge satisfies `Svc.OK`; Keccak/SHAKE correctness; liveness; the units' own functions;
  whole-signature equivalence (not claimed); the Verilog (no theorem relates it to the Lean text).

### 14.6 Note on the proof method

The facts about the generated text are `Eq.refl` proofs handed to the kernel by two tactics of `SpArbiterTop.lean`,
`kernel_rfl` and `kernel_app`, which skip the ELABORATOR's own definitional-equality check (on this circuit it unfolds the
whole top: a textual copy compared by `rfl` ran for more than 40 minutes without finishing); the kernel checks every
declaration as usual (a false statement is rejected with a kernel error: checked with two deliberately wrong statements).
No axiom is added. The whole module builds in about 15 s after the top (the top itself: about 4.5 min).

## 15. Round 4: `hc` for the real top, and the digest's transaction trace modulo waits

Files (main tree, no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits and Verilog unchanged):

- `IP/PQC/Proof/Causal.lean`: the relation `J dom R α a b` ("`a` and `b` agree at every cycle `t` with `R t`"), contexts `R`
  (monotone predicates on cycles), and the rules: `J_reg` (a register shifts the context by one cycle, `Sh`), `J_loop` (a
  `Signal.loop` whose body is causal in its inputs and strictly causal in its own state is causal; context `RL`), `J_memory`,
  `J_memoryComboRead`, `J_memoryWithInit` (the contents at `t` depend on the write port strictly before `t`), `J_imp`, `J_refl`,
  and `strict_of_J` (a loop body that is `J` in the context `RL (fun _ => True) s1 s2` is `StrictlyCausal`).
- `IP/PQC/Proof/CausalWalk.lean`: a meta program that BUILDS `J` proofs over the elaborated terms (no text copy): `#causal_lemma c`
  adds `L.c` for a hardware definition `c` ("in any monotone context, if the signal inputs of two instances agree, every
  signal output agrees"), walking `c`'s body (`circuit do` = `runCircuitH` = a `Signal.loop` of registers; lets, the Circuit
  monad, matchers and instances are reduced by `whnf`), with one generic POINTWISE rule (any `⟨fun t => body⟩` whose body reads
  the varying signals only as `X.val t`, closed by a `congr` chain) besides the register/loop/memory rules. Sub-definitions met
  on the way get their own lemma first and are reused at each instance. `causal_body` closes the strict causality of a loop
  body. The walker is not trusted: every declaration it builds is added with `addDecl` and checked by the kernel.
- `IP/PQC/Proof/CausalUnits.lean`: `L.spClient`, `L.spongeHWNarrow` (with `L.wKeccakNarrow`, `L.keccakF1600NarrowSt`,
  `L.keccakRcHW`), `L.digestHWPortMem`, `L.forsSignHWPortMem`, `L.keygenHWKept3PortMem`, `L.htLayerHWPortMem` (with
  `L.wotsEncodeHWPort`, `L.wotsSignHWPortMem`, `L.wotsHWPortMem`).
- `IP/PQC/Proof/SpArbiterCausal.lean`: the top.
- `IP/PQC/Proof/Stutter.lean`: the stutter theorem for any state machine.
- `IP/PQC/Proof/CdoRead.lean`: `#cdo_regs'`, `#cdo_body'`, `#cdo_widen_into` (the commands of section 14.1 for any unit and any
  wrapper record), `kernel_rfl'`.
- `IP/PQC/Proof/DigestStep.lean` (GENERATED by `scripts/pqc/gen_unit_step.py`, not trusted), `IP/PQC/Proof/DigestModel.lean`,
  `IP/PQC/Proof/DigestStutter.lean`: the digest.

### 15.1 A: `hc` is a theorem

Which primitives the units use (read in the generated files and in the elaborated terms the walker meets): `Signal.reg`
(registers of `circuit do`), `Signal.mux`, `Signal.pure`, `===`, `.map`, the bit/Bool operators (instances that unfold to
`Functor.map`/`Seq.seq`), `Signal.memory` (19 uses, registered read), `kLut!` (a mux chain), sub-circuits (`spClient`,
`spongeHWNarrow`, `keccakF1600NarrowSt`, `keccakRcHW`, the units, the WOTS units). No `Signal.loop` outside `runCircuitH`, no
`memoryComboRead` or `registerWithEnable` in this tree (the rules exist anyway). Nothing blocks causality.

Proved (kernel-checked):

- `top_body_causal x : ∀ s1 s2, J dom (RL dom (fun _ => True) (HList TS) s1 s2) (HList TS) (nextOf (tI x) (tB x) s1)
  (nextOf (tI x) (tB x) s2)` and `top_hc x : StrictlyCausal (nextOf (tI x) (tB x))`: the `hc` of section 14.4, for the
  generated top `signerTopHWSharedAllKept3Tm` itself (its body read by `#cdo_body`).
- `top_loop_fix`: the top's `Signal.loop` satisfies all its register equations.
- `top_spec'`, `top_sel'`, `top_transparency'`, `top_client_transparency'`: section 14's theorems with `hc` discharged.

Checks that the proofs are not vacuous (run here): a deliberately wrong `kernel_rfl'` statement (initial state 1 instead of 0)
is rejected by the kernel, and `causal_body` on a combinational loop (`fun s => s.map not`) is refused by the walker ("a signal
is used outside its context"); even a term the walker built wrongly would be rejected by the kernel.

Build (measured, this machine, `MEM=24G memlimit lake build <the CI targets>`, exit 0): `CausalUnits` 172 s (the walks; the
kernel checks are small: the digest's lemma is about 60 thousand shared objects and is checked in under a second),
`SpArbiterCausal` 9 s (`causal_body` on the top: about 4,000 walk steps), `DigestStutter` 13 s, `DigestModel` about 15 s.
A first version of the walker put the child proofs under the binders of each pointwise step; `mkLambdaFVars`/`abstract` then
duplicated shared subproofs per binder depth (17.6 million objects for the digest, 2 to 6 minutes of kernel time per unit, and the
`CausalUnits` olean ran out of 24 GB): the pointwise rule now builds `ap (.. (ap (pure G) X1) ..) Xn` with the proofs as
arguments of `J_ap` (no binder around them).

### 15.2 B: the digest's request / byte / result lists do not change when waits are inserted

The reviewer's point: `client_transparency` compares the shared run with a dedicated sponge that is given the same `ds`/`len`/
`ins`, so it cannot exclude that a unit drops an input byte while it waits (the comparison premise would simply be false). What is
proved now, for the digest unit `digestHWPortMem` (client 1):

- The model (`DigestModel.lean`, `DigestStutter.lean`): the digest's whole state is `DSt` = its 20 registers, the 3 registers of its
  `spClient`, the contents of its memory, and the memory's read latch; one cycle is `dPhi` (the generated register function
  `dStep`, `clNext`, the memory write port, the registered read). `d_run_eq i : ∀ t, run dPhi dS0 (inAt i) t = dState i t`: at
  every cycle the generated circuit's state IS the run of `dPhi` on its inputs (links: `d_step`, `d_init`, `d_mem`, `d_sp`, `c_step`
  by kernel `rfl` against the elaborated circuit; the loop fixpoints from `d_body_causal`, `c_body_causal`, built by the walker).
- `d_hold : dW s x → dPhi s x = s`: a waiting cycle (state OW or RW, no `launchR`/`doneR` pulse, the read latch holding the word at
  the waiting address) in which the port shows no event (no accepted byte `inValid && inReady`, no `outValid`, no `done`) leaves the
  WHOLE state unchanged, whatever the other inputs (`start`, `loadEn`, `loadData`, `bIn`, `attemptCap`, `outByte`) are. So in a
  wait the offered byte, `inValid`, `inLast`, `req`, `ds`, `len` stay as they are and nothing advances.
- `d_latch`: in every run from reset, whenever the digest waits, its read latch holds the word at the waiting address (from `d_pred`:
  the cycle into a waiting state writes no memory word and reads at the waiting address).
- `Stutter.stutter`, `Stutter.stutter_acc` (any state machine): inserting cycles at which the machine holds does not change the
  states at the corresponding cycles, nor any observation list that is empty on the inserted cycles.
- `digest_stutter i1 i2 τ ...` (the generated unit): for two runs from reset where `i2` is `i1` with cycles inserted (`τ`
  strictly increasing, `τ 0 = 0`, all nine inputs of `i2` at `τ t` equal to those of `i1` at `t`), and at each inserted cycle
  the first run's digest is waiting (`dWaitR`) and the second run's port shows it no event: the digest's whole state at `τ t` is the
  first run's at `t`; its six port outputs (`spReq`, `spDs`, `spLen`, `spInValid`, `spInByte`, `spInLast`) too; and the list of
  accepted (byte, last) pairs, the list of received bytes, and the list of requests (the `(ds, len)` latched at each launch) over
  `0 .. τ T - 1` of the second run equal those over `0 .. T - 1` of the first run.

Explicit hypotheses of `digest_stutter` (nothing hidden): (H1) the event correspondence `inAt i2 (τ t) = inAt i1 t` — the two
environments present the same inputs at corresponding cycles; (H2) the inserted cycles are waits of the digest with no port event.
How to read it against the arbiter: the arbiter's slice of the port (`port_eq`, `port_wait`, section 14) shows the digest no
event while it does not own the grant, and `client_transparency` gives the received bytes as `F ds len ins` of what the digest
offered; `digest_stutter` gives that such waits do not change what the digest offers or does. What it does NOT give: that a
dedicated sponge and the shared arbiter produce their events at corresponding cycles (H1). The abstract contract `Svc` leaves the
sponge's timing free (and does not even order `outValid` after the last accepted byte), so H1 cannot follow from `Svc.OK`; it is
a statement about the two environments, kept as a hypothesis.

### 15.3 Axioms

`#print axioms`, recorded by the build: `L.spClient`: `[propext, Quot.sound]`; `L.keccakF1600NarrowSt`, `L.spongeHWNarrow`,
`L.digestHWPortMem`, `L.forsSignHWPortMem`, `L.keygenHWKept3PortMem`, `L.htLayerHWPortMem`: `[propext, Classical.choice,
Quot.sound]`; `top_body_causal`, `top_hc`, `top_loop_fix`, `top_spec'`, `top_sel'`, `top_transparency'`,
`top_client_transparency'`: `[propext, Classical.choice, Quot.sound]`; `Stutter.stutter`: `[propext, Classical.choice,
Quot.sound]`, `Stutter.stutter_acc`: `[propext, Quot.sound]`; `d_hold`, `d_pred`, `d_latch`, `d_stutter_model`, `d_out`,
`d_body_causal`, `d_step`, `d_mem`, `d_sp`, `d_run_eq`, `d_ports_state`, `digest_stutter`: `[propext, Classical.choice,
Quot.sound]`. No `sorryAx`, no new axiom (`Classical.choice` enters through the generated circuit definitions and `by_cases`,
as in 13.2 / 14.3).
Section 15.6: `req_of_own`: `[propext]`; `grant_origin`, `sel_req`, `buf_inv`, `clean_at_grant`, `clientOK_extend`, `own_until`:
`[propext, Quot.sound]`; `d_insens`, `invD_step`, `d_det`, `d_idle_det`, `d_idle_hold`, `d_launch_step`, `next_req`, `d_chain`,
`req_opRun`, `ds_const`, `ded_runOK`, `top_digest_runOK`, `top_digest_chain`, `d_after`, `d_out_fn`, `top_digest_result`:
`[propext, Classical.choice, Quot.sound]`.
Section 15.5: `svc_clientOK`: no axioms; `arb_clientOK`, `d_wait_step`, `d_end_step`, `d_acc_det`, `d_out_det`,
`d_outdone_det`, `d_request`, `canon_wf`, `d_request2`, `two_envs`, `dPort_circuit`, `top_digest_two_envs`: `[propext,
Classical.choice, Quot.sound]`.

### 15.5 H1 replaced: the digest against a dedicated sponge and against its arbiter slice, under one contract

Files: `IP/PQC/Proof/ClientContract.lean`, `IP/PQC/Proof/DigestEvents.lean`, `IP/PQC/Proof/DigestRequest.lean`,
`IP/PQC/Proof/ArbClientOK.lean`, `IP/PQC/Proof/DigestCompose.lean`.

Why `Svc.OK` alone is too weak (and what is added). `Svc.OK` fixes the LIST of bytes a request returns (`F ds len ins`) but not
when they come relative to the input, nor whether `done` comes with a byte. A unit that reacts to each output byte as it arrives
can then end in different states for the same `F` under two timings. The digest does: while it absorbs it rotates R by one byte
per accepted R byte (`accept && src = 4`), and every output byte is shifted into R or d (`capO`); an output byte arriving during
absorption would interleave the shift with the rotation. If `done` comes on a cycle without a byte, the digest leaves its waiting
state (`opRunR` cleared) and ignores later bytes. FORS keeps `inValid` high after its last byte (section 4), so a contract that
accepts more bytes after the last one would change its input. The added clauses, ONE named structure used for both sponges:

- `SvcOrdered S` (ClientContract.lean): within a request (accepted `start` while idle, up to the first `done`) (1) `ordered`: an
  output byte comes only after the pair flagged last was accepted; (2) `doneByte`: `done` comes with an output byte; (3)
  `afterLast`: nothing is accepted after the pair flagged last. (The narrow sponge squeezes only after absorbing, gives `done`
  with the last squeezed byte (section 2) and drops `inReady` after the last byte; that it satisfies `SvcOrdered` is NOT proved,
  like `Svc.OK` itself.)
- `ClientOK P F ds len w d`: the same clauses plus `Svc.func`, stated on one client's port over one request window `w .. d`.

Proved (kernel-checked):

- `svc_clientOK`: a dedicated sponge with `Svc.OK` and `SvcOrdered`, wired straight to a client, presents `ClientOK` for every
  request (window `t0 .. d`).
- `arb_clientOK` (any client of the arbiter, any `n`): if the SHARED sponge satisfies `Svc.OK` and `SvcOrdered`, client `k = sel g`
  sees `ClientOK` over `g+1 .. d` (with the `ds`/`len` it held at the grant). `ordered` comes through the one-byte buffer
  (`buffer_inv`: the sponge's accepted list is a prefix of the client's), `afterLast` from `aEndR`, `doneByte` from the gating, `func`
  from `transparency`. So the contract is the same on both sides.
- `d_wait_step`, `d_end_step`, `d_acc_det`, `d_out_det`, `d_outdone_det` (DigestEvents.lean): while the digest waits, the next state
  depends on the cycle's inputs only through the port event (accepted byte / output byte / output byte with `done` / nothing; the
  other inputs `start`, `loadEn`, `loadData`, `bIn`, `attemptCap`, and `outByte` without `outValid`, are ignored), waiting is kept
  until `done`, and `endR` is set exactly by accepting the byte flagged last.
- `d_request` (DigestRequest.lean): in any run from reset, a `ClientOK` window starting in a waiting state accepts
  `canonIns s a` (the pairs offered along the canonical accept steps from the start state `s`; `a` is determined by `s`),
  receives `l ++ [b]`, and ends in `dPhi (outIter l (absIter s a)) (outDoneX b)`. `canon_wf`: that input is well formed.
- `d_request2`: two runs with `ClientOK` windows (same `F`, `ds`, `len`) that start in the same waiting state (`endR` clear)
  accept the same pairs, receive the same bytes (`F ds len ins`), and are in the same state after `done`.
- `two_envs` (DigestCompose.lean): `d_request2` with one run wired to a dedicated sponge and the other to an arbiter slice.
- `top_digest_two_envs`: for the digest instance INSIDE the generated top (client 1; the arbiter's `Spec` from `top_spec'`, no `hc`)
  against any digest instance wired to a dedicated sponge.

This replaces H1 of `digest_stutter` (identical events at corresponding cycles) by the common contract. Hypotheses of
`top_digest_two_envs` (all explicit): `Svc.OK` and `SvcOrdered` for the top's shared sponge and for the dedicated sponge, the same
`F`; the request premises (grant at `g` with an empty buffer, first `done` at `d`); the dedicated wiring (the sponge's inputs are
the digest's request side, the digest's port inputs are the sponge's outputs); the two sponges are given the same `ds`/`len`
(both are the digest's latched `spDs`/`spLen`; deriving this from the state equality is not done); the digest is waiting with
`endR` clear at the start of both windows (true at the start of every request: not proved here); and the two digests are in the
same state at the start of their windows.

"The same external inputs", for the digest: inside a request window NO non-port input matters (the event lemmas quantify over
them), so nothing has to be held by the top sequencer during waits. Between requests the digest does not talk to the port (it is
not waiting; `ClientOK` covers only windows); there its state evolves from `start`, `loadEn`, `loadData`, `bIn`, `attemptCap`
alone. The state equality at the start of the next window therefore follows if those inputs are the same between requests;
chaining requests into a whole-run statement (and showing that the top's sequencer presents the same inputs) is NOT done.

### 15.6 The digest's whole run: chaining requests (reviewer round 4)

Files: `IP/PQC/Proof/DigestPhases.lean`, `IP/PQC/Proof/DigestChain.lean`, `IP/PQC/Proof/ArbInv.lean`,
`IP/PQC/Proof/DigestEnv.lean`, `IP/PQC/Proof/TopDigestChain.lean`. This supersedes `top_digest_two_envs` (15.5), which assumed
the start-of-window facts; those are now derived.

Main theorem, `top_digest_chain` (TopDigestChain.lean): for the digest instance `i` of the generated top (client 1) and ANY
dedicated configuration (`x1`, `S'`): if
- the top's shared sponge satisfies `Svc.OK` and `SvcOrdered`, and `S'` does too, with the same `F`;
- the dedicated configuration is wired as `DedWired x1 S'` (below);
- the two digests are presented the same command sequence while idle (`cmds x1` and `cmds (inAt i)` prefix-compatible);
then for every `n`, at the `n`-th `done` of each (`d1`, `d2` with `ndone x1 d1 = ndone (inAt i) d2`, both `done`s): the
dedicated digest's state after `d1` is the top digest's state after `d2` (`R x1 (d1 + 1) = dState i (d2 + 1)`), and up to there
the two made the same requests (`reqs`: the `ds`/`len` latched at each launch), had the same pairs accepted (`ins`) and
received the same bytes (`outs`). Per-request equality follows by subtracting the lists up to the `(n-1)`-th `done`; the
digest's own results (`found`, `rHi`..`leaf2`, `index`, `bit*`) are functions of its state. Both digests start from reset.
Scope (stated in the theorem's doc): `ndone` counts the port's `done`s, so the theorem compares completions of the same rank
that both sides have reached; the command sequences need only be prefix-compatible, so one side's tail may be missing.

The unit's outputs after its last request (`DigestResult.lean`): after the `n`-th port `done` the digest goes on alone (RL, RD,
FE, FAIL steps read no input, `d_det`) until it launches again or becomes idle; `d_after`: the two runs stay in the same state
in lock step over that stretch, including the first idle cycle, which carries `DigestOut.done` (= `doneR`); `d_out_fn`: each of
the 18 non-port outputs (`busy`, `done`, `found`, `fail`, `stage`, `attempts`, `rHi`, `rMid`, `rLo`, `index`, `bitHi`, `bitMid`,
`bitLo`, `tree0`, `leaf0`, `tree1`, `leaf1`, `leaf2`) at a cycle is a function of the register state at that cycle (kernel
`rfl`); `top_digest_result`: the digest in the top and a dedicated digest circuit show the same 18 outputs at every cycle of
that stretch, in particular `done`, `found`/`fail` and the result values at the `done` pulse.

There is no assumption on states, on `ds`/`len`, on waiting or on `endR` at window starts any more, and no event
correspondence: all of that is derived. Hypotheses left: the two contracts (`Svc.OK` + `SvcOrdered`, same `F`), the dedicated
wiring (the definition of the dedicated configuration), and the command sequence (the external inputs).

Pieces:
- `RunOK x F` (DigestChain.lean), the run contract of the digest's port (one structure, used for both sides): (quiet) while no
  request runs (`opRunR` low) the port gives no `outValid` and no `done`; (win) every request window — from the cycle after the
  launch `L` to the first `done` `d` — is a `ClientOK` window with the `ds`/`len` latched at `L + 1`.
- `d_chain` (DigestChain.lean): two runs with `RunOK` (same `F`) and the same command sequence agree after every `n`-th `done`.
  The proof walks both runs boundary by boundary (`next_req`): while idle, a cycle without a command holds the state up to the
  read latch and the `doneR` pulse (`d_idle_hold`; `dPhi` reads neither, `d_insens`), so idle stretches of any lengths are
  absorbed and the `k`-th commands are applied to equal states (`d_idle_det`: an idle step reads only the command); busy steps
  without a running request read no input (`d_det`); at a launch, the windows of the two runs are compared by `d_request2`
  (any lengths, any timing). `InvD` (DigestPhases.lean) is the control invariant that makes the phases exhaustive.
- `ded_runOK` (DigestEnv.lean): the dedicated configuration satisfies `RunOK`. `DedWired x S`: the sponge's `start` is the rising
  edge of the digest's `req`, its `ds`/`len` are the digest's latched `spDs`/`spLen`, its input stream is the digest's
  `inValid`/`inByte`/`inLast`, and the digest's `inReady`/`outValid`/`outByte`/`done` are the sponge's outputs.
- `top_digest_runOK` (TopDigestChain.lean): the digest in the top satisfies `RunOK`. The client's request is the digest's
  `opRunR` (`req_opRun`); a client owns the grant only while it requests (`ArbInv.req_of_own`, from the priority select
  `ArbInv.sel_req`), hence the port is quiet outside the digest's requests; the `done` of a window was granted at some `g`
  (`ArbInv.grant_origin`) with `L + 1 ≤ g`, every grant starts with an empty buffer (`ArbInv.clean_at_grant`, from
  `ArbInv.buf_inv`, which needs no assumption on any client's input list), `arb_clientOK` gives `ClientOK` over `g + 1 .. d`, and
  `clientOK_extend` extends it to `L + 1 .. d` because the digest does not own the grant in between (`own_until`).

Window alignment (checked): the digest launches at `L` (its adapter's `start` = `launchR`); `req` and `opRunR` rise at `L + 1`
(`req_opRun`), and that is the first cycle of the window on both sides. Dedicated side: the sponge's `start` is at `L + 1`
(rising edge of `req`), with the sponge idle there (`ded_runOK`). Shared side: the arbiter grants at `g ≥ L + 1` (a grant needs
`req`), the sponge's `start` is at `g + 1`, and the cycles `L + 1 .. g` are the launch -> grant wait, in which client 1 sees
nothing. In both, `done` at `d` ends the window and `ds`/`len` are constant from `L + 1` to `d` (`ds_const`).

"The same external inputs", for the digest: its non-port inputs are `start`, `loadEn`, `loadData`, `bIn`, `attemptCap`. They are
read only while the digest is idle (state IDLE, no request running): `start` with `bIn`/`attemptCap`, `loadEn` with
`loadData` (`d_idle_det`, `cmdX`). Everywhere else (busy, launch, inside a window) they are ignored (`d_det`, the event lemmas).
So the hypothesis is: the sequence of idle commands (`cmds`: one entry per idle cycle with `start` or `loadEn`, carrying the data
that cycle uses) is the same for both, as far as both go; the commands may come at different cycles (idle cycles without a
command hold the digest). That the top's sequencer presents the same command sequence in the two configurations is not proved
(it is a property of the sequencer and of the other units' timing, which change between the configurations).

Build cost (measured): `DigestPhases` about 8 minutes (case analyses on the 20-register transcription), the other new modules
seconds to one minute.

### 15.7 FORS: status (stage 1 done) and the shape of the remaining proof (done: 15.8)

Done (kernel-checked): `IP/PQC/Proof/ForsStep.lean` (generated by `gen_unit_step.py`, not trusted: 34 registers, the four
memories' ports and the lets `inValidS`, `theByte`, `inLastS`, `spDs`, `spOutLen`, `isHash`), `IP/PQC/Proof/ForsModel.lean`
(`fPhi`: registers, adapter registers, the memories secBuf / wk / sig / P||S and their read latches), and
`IP/PQC/Proof/ForsLink.lean`: `f_step`, `f_init`, `f_mem`, `f_sp`, `f_port` (kernel `rfl` against the elaborated circuit),
`f_body_causal` (walker), and `f_run_eq` (the generated FORS unit IS the run of `fPhi`). Axioms
`[propext, Classical.choice, Quot.sound]`.

Not done: the FORS analogue of 15.5 / 15.6 (event lemmas, request theorem, run contract, chaining, top instance, results).
What differs from the digest, read in the generated text, and how the proof has to treat it (the reviewer's points):
- `freshR` (a one-cycle bubble after a byte read from a memory, or a segment end): after such an accept the next cycle shows
  no event but changes the state (`freshR` 0 -> 1, the read latch is refreshed). The canonical accept step is "accept, then
  the forced bubble"; further no-event cycles hold.
- `sWenR` / `sDataR` / `sbWR` (the pending secBuf write): an output byte of a secret squeeze is written to secBuf one cycle
  later, whatever that cycle shows. "Output, no-event, output" and "output, output" leave the same state (the commit happens in
  either case); the canonical output step therefore commits lazily.
- `sDataR` latches `outByte` on EVERY cycle (also without `outValid`), so after a no-event cycle the two runs may differ in
  `sDataR`. It is read only as the write data of secBuf, under `sWenR`, which is low after a no-event cycle; so the relation
  `Sim` ignores `sDataR` while `sWenR` is low. Equality is restored at every output cycle.
- The read latches (secByte, wkByte, psMem) ARE read into registers (`copyCur` shifts secByte into `cur`; `theByte` feeds the
  port), unlike the digest's. A latch at `t + 1` is a function of the registers and memories at `t`, so a latch difference
  disappears after one step; and every read is guarded by `freshR` (a latch is consumed only one cycle after its address
  settled). So `Sim` ignores latches only at states where the next step does not consume them, and the proof shows equality
  is restored before use. The sig latch follows the external `rdAddr` and feeds only `rdData` (an output), so it is ignored.
- FORS keeps `inValid` high after its last byte; the contract's `afterLast` clause (no accept after the last pair) is what
  keeps the input list the same (the arbiter's `aEndR`, the private sponge's dropped `inReady`).
- Non-hash operations (copy secBuf -> cur, write cur -> wk / sig) also use `launchR` / `opRunR` but no sponge request (the
  adapter's `start` is `launchR && isHash`): between requests they are internal steps; the run contract's quiet clause must be
  phrased on `req` (= the adapter's register), not on `opRunR`.
Estimate for the rest of FORS: about 1.5 to 2 days (34 states in the control invariant; the case analyses on the 470 KB
transcription are slow, as `DigestPhases` already takes 8 minutes); then keygen about a day.

### 15.8 FORS: the same result as the digest (top_fors_chain, top_fors_result)

Files (main tree, no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits and Verilog unchanged):
`scripts/pqc/gen_unit_split.py`, `IP/PQC/Proof/ForsSplit.lean` (GENERATED, not trusted), `ForsSim.lean`, `ForsCongr.lean`,
`ForsEvents.lean`, `ForsRequest.lean`, `ForsPhases.lean`, `ForsChain.lean`, `ForsEnv.lean`, `TopForsChain.lean`,
`ForsResult.lean` (all in `IP/PQC/Proof/`). CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them.

Method (proof size). The FORS step `fStep` is one term with about 130 lets (470 KB of text); a case analysis that
unfolds it as a whole is slow (15.6: the digest's 20-register version already took 8 minutes). `gen_unit_split.py` turns
the generated step into one definition per let (`fl_*`, taking the inputs `x` only if it reads them), per register
(`fr_*` projection, `fn_*` next value) and per memory port (`fp_*`); `f_phi_split : fPhi s x = fP s x` checks by kernel
`rfl` that the split step IS the transcribed one (3 s). Proofs then unfold only the registers and lets they talk about,
with the lets that carry the port event (`accM`, `acceptHash`, `inValidS`) kept folded and given as hypotheses. Every
module builds in seconds to about three minutes (measured, `MEM=24G memlimit lake build`: ForsSplit 8 s, ForsSim 25 s,
ForsCongr 12 s, ForsEvents 22 s, ForsRequest 6 s, ForsPhases 9 s, ForsChain 173 s, ForsEnv 3 s, TopForsChain 50 s,
ForsResult 13 s).

The relation (reviewer's required shape). `FSim s s'` (ForsCongr.lean) := `nrm s = nrm s'` and the read latches the
next step may consume agree (secBuf when an operation runs, `freshR` is set and the source is 0; wk likewise with
source 5; P||S when an operation runs with source 3 / 4). `nrm` (ForsSim.lean) keeps all registers, the adapter and the
four memories, and clears only what no step reads:
- `sDataR` while no secBuf write is pending (`sWenR` low). `f_sdata_insens`: then the whole step (registers, adapter,
  memories, latches) is the same whatever `sDataR` holds; the port and result outputs do not read it (`fOffer`,
  `f_outs`). Equality is restored before use: a step that sets `sWenR` loads `sDataR` from that output byte, which both
  runs share; `nrm` keeps `sDataR` whenever `sWenR` is set.
- the pending secBuf write itself is NOT cleared; the canonical steps commit it lazily: `settle s` commits it and sets
  `freshR`, and every canonical window step starts from `settle` ("output, no event, output" = "output, output").
- `freshR` only while idle (it is read only through `freshEff` under a running operation; it is false only in the reset
  state). Outside IDLE it is part of the compared state: the bubble after an accept from a memory is the canonical
  accept step's `settle` ("accept, then the forced bubble"; `f_noev`: a no-event cycle IS `settle`, and `settle` is
  idempotent, so further no-event cycles hold).
- `doneR` (an output only) and, while idle, `cR`/`qR`/`jR`/`ptrR` (each reset by the idle step, read nowhere else
  while idle, given no launch pulse and no running operation, `InvF`).
- the four read latches. They are not dropped silently: `Lat` (the latch equals the memory word at the current read
  address whenever a step may consume it) holds at every state after a step (`lat_step`: the latch at `t + 1` is the
  memory at `t` at the address at `t`, and the conditions of `Lat` exclude an address change and a write to it in that
  step; this needs the control invariant: no pending write during an operation that reads secBuf, the write operation
  never reads wk). `theByte_fresh`: when FORS offers a byte, the byte is the one read from the current addresses.
  `f_latch_insens`: a step reads the latches only as the copy's secBuf byte (`copyCur`), where `Lat` gives the
  restored value; `f_congr` (E0: `nrm` is a congruence for one step) uses exactly that. The sig latch follows the
  external `rdAddr` and feeds only `rdData` (`f_outs`, `f_sig_latch`); it is ignored, and `rdData` agrees whenever the
  two are given the same `rdAddr` (the signature memory agrees).

Proved (kernel-checked):
- `InvF` / `invF_step` (ForsSim.lean): launch pulse and running operation only in W states and never together;
  `req = opRunR && isHash`; a pending write only in kind 0; per-kind sources (`dSrc_ok`, read in the descriptor table:
  never 6/7, secrets never read secBuf or wk, the copy reads secBuf, the write reads cur); `doneR` only at IDLE.
  Kept by every cycle whose port gives no `done` while `req` is low.
- `f_congr` (ForsCongr.lean), `settle_congr`, `settle_idem`, `fOffer_nrm`, `fsim_of_lat`.
- `f_acc`, `f_noev`, `f_out`, `f_outdone`, `wait_step` (ForsEvents.lean): while a hash operation waits, the next state
  (up to `nrm`) depends on the cycle only through the port event, each from `settle s` with the canonical input.
- `f_request`, `f_request2`, `canon_wf` (ForsRequest.lean): one hash request under `ClientOK` accepts
  `canonIns s (a' + 1)` (`a'` = the first canonical step whose pair is flagged last; FORS keeps `inValid` high after
  its last byte, and `afterLast` is what keeps the accepted list the same), receives `l ++ [b]`, ends (up to `nrm`) in
  the canonical state; two windows from states equal up to `nrm` accept the same pairs, receive `F ds len ins`, end
  equal up to `nrm`.
- `f_det`, `f_idle_det`, `f_idle_hold`, `launch_step` (ForsPhases.lean): not idle and no hash request running, a step
  reads no input (this covers the launch cycles, D/J/EV/EV2/NX/TN/FE, and the whole copy and write operations, which use
  `launchR`/`opRunR` but make no sponge request); idle, it reads only the command (`cmdX`), and holds without one.
- `FRunOK` and `f_chain` (ForsChain.lean): the run contract — `quiet` phrased on the adapter's `req` (not on
  `opRunR`), every hash window `L + 1 .. d` a `ClientOK` window — and the chaining.
- `f_ded_runOK`, `f_ds_const` (ForsEnv.lean): the dedicated configuration (`FDedWired`: the sponge's `start` is the
  rising edge of FORS's `req`, `ds`/`len` its latched `spDs`/`spLen`, its input stream FORS's `inValid`/`inByte`/
  `inLast`, FORS's port inputs the sponge's outputs) satisfies `FRunOK`.
- `f_ports_state`, `fPort_circuit`, `top_fors_runOK`, `top_fors_chain` (TopForsChain.lean); `f_after`, `f_outs`,
  `top_fors_result`, `f_sdata_insens`, `f_latch_insens`, `top_fors_rddata`, `idle_ctl`, `f_idle_run`,
  `top_fors_idle`, `top_fors_idle_rddata` (ForsResult.lean).

Main theorems (one line each):
- `top_fors_chain`: for the FORS instance `i` of `signerTopHWSharedAllKept3Tm` (client 2) and any dedicated
  configuration (`x1`, `S'`) with `Svc.OK` + `SvcOrdered` on both sponges (same `F`), `FDedWired x1 S'` and
  prefix-compatible `fcmds`, at the `n`-th port `done` of each (`fndone` equal): `FSim (R x1 (d1 + 1)) (fState i
  (d2 + 1))`, and `freqs`, accepted pairs (`ins`) and received bytes (`outs`) up to there are equal.
- `top_fors_result`: with a dedicated FORS circuit `i1`, at every cycle after the `n`-th port `done` until either side
  launches a hash operation again or becomes idle (the first idle cycle included: after the roots hash it carries
  FORS's `done`), the two are `FSim`, show the same `busy`, `done`, `stage`, `pkLo`, `pkMid`, `pkHi`, `rdOk`, and hold
  the same signature memory.
- `top_fors_rddata`: in that setting, if the stretch covers the read cycle (window up to `k + 1`) and both sides get
  the same `rdAddr` at `d1 + 1 + k` / `d2 + 1 + k`, then `rdData` agrees at the next cycle.
- `top_fors_idle`: from the first idle cycle `d1 + 1 + k` / `d2 + 1 + k`, for `m` cycles in which neither side gets a
  command (`start`, `loadEn`, `loadIdxEn` low), the two states stay equal up to `nrm` (signature memory and `okR`
  included). `top_fors_idle_rddata`: a read at `k + m` with no command on either side from `k` up to and including
  `k + m` and the same `rdAddr` gives the same `rdData` at `k + m + 1`.

`rdData` during the top's copy (`isCP_F` writes `fors.rdData` into the signature buffer). `fOuts` has no `rdData`;
`f_outs` gives `rdData = okR ? sigLatch : 0` and `f_sig_latch` the sig latch at `t + 1` as `Msig` at `t` at `rdAddr`
of `t`. `top_fors_rddata` combines these with `top_fors_result` (memories equal at `k`, `okR` at `k + 1`); no
unconditional `Dsig` equality is claimed (the latch follows each side's own `rdAddr`). Reads past the first idle cycle:
`f_idle_run` (ForsResult.lean) iterates `f_idle_hold` along a run from any idle cycle while no command is presented;
its other side conditions are discharged from the run: `launchR`, `opRunR` and `req` low at a reachable idle state
(`idle_ctl`, from `InvF`), no pending secBuf write (`run_sw`), and the port's `dn` low (`FRunOK.quiet`, as `req` is
low). So `Msig` and `okR` are held, and `rdData` agrees for equal `rdAddr`, from the first idle cycle until the next
command (`top_fors_idle`, `top_fors_idle_rddata`). Remaining obligation on the sequencer side: in both configurations
the copy's reads are given the same `rdAddr` (cycle by cycle, relative to the `n`-th done), and no FORS command
(`start`/`loadEn`/`loadIdxEn`) is issued between FORS's first idle cycle and the last copy read; neither is proved here
(it is part of "the top's sequencer presents the same inputs to FORS in both configurations", below).

Scope (as in `top_digest_chain`): `fndone` counts the port's `done`s (`sp.dn`), so the theorems compare completions of
the same rank that both sides have reached; the command sequences need only be prefix-compatible (one side's tail may
be missing); no liveness is claimed.

FORS's non-port inputs and when they are read: `start` with `treeIn`/`leafIn`/`nTIn`, `loadEn` with `loadData`,
`loadIdxEn` with `loadIdx` — only while idle (state IDLE, nothing running: `f_idle_det`, `cmdX`); everywhere else
ignored (`f_det`, the event lemmas). `rdAddr` is read by no step: it addresses the signature memory's read port, whose
latch feeds only `rdData`. The hypothesis on the external inputs is that the sequence of idle commands (`fcmds`: one
entry per idle cycle with `start`, `loadEn` or `loadIdxEn`, carrying the data that cycle uses) is the same for both, as
far as both go; the commands may come at different cycles.

Axioms (`#print axioms`, recorded by the build): `f_phi_split`, `invF_step`, `lat_step`, `dSrc_ok`, `f_congr`,
`settle_congr`, `theByte_fresh`, `fsim_of_lat`, `wait_step`, `f_noev`, `f_acc`, `f_out`, `f_outdone`, `f_request`,
`canon_wf`, `f_request2`, `f_det`, `f_idle_det`, `f_idle_hold`, `launch_step`, `fnext_req`, `f_chain`, `f_ds_const`,
`f_ded_runOK`, `f_ports_state`, `top_fors_runOK`, `top_fors_chain`, `f_after`, `f_sdata_insens`, `f_latch_insens`,
`f_outs`, `top_fors_result`, `top_fors_rddata`, `f_idle_run`, `top_fors_idle`, `top_fors_idle_rddata`:
`[propext, Classical.choice, Quot.sound]`. No `sorryAx`, no new axiom.

Hypotheses left (all explicit in the statements): `Svc.OK` and `SvcOrdered` for the top's shared sponge and for the
dedicated sponge, the same `F`; the dedicated wiring `FDedWired`; prefix-compatible idle command sequences.

Not proved: that the top's sequencer presents the same idle commands to FORS in both configurations (and, for the
copy, the same `rdAddr` and no command until the last read); `SvcOrdered` (and
`Svc.OK`) for the narrow sponge; liveness; `F` (Keccak/SHAKE); a FORS analogue of `digest_stutter` (15.2, superseded for
the digest too by the two-environment theorems); the layer's four ports (keygen: 15.9).

### 15.9 Keygen: the same result as FORS (top_keygen_chain, top_keygen_result)

Files (main tree, no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits and Verilog unchanged), all in
`IP/PQC/Proof/`: `KeygenStep.lean` (GENERATED by `gen_unit_step.py`, not trusted), `KeygenModel.lean`, `KeygenLink.lean`,
`KeygenSplit.lean` (GENERATED by `gen_unit_split.py`, not trusted), `KeygenSim.lean`, `KeygenCongr.lean`,
`KeygenEvents.lean`, `KeygenRequest.lean`, `KeygenPhases.lean`, `KeygenChain.lean`, `KeygenEnv.lean`,
`TopKeygenChain.lean`, `KeygenResult.lean`. The generators needed no change (the generated commands are in the file
headers). CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them and prints the axioms of every main
theorem. Keygen's structure is FORS's (the same generator family: launch / W / D states, a segment feeder, `freshR`,
registered sponge outputs written one cycle late), so the theorems have exactly FORS's shape; the differences are in
the relation and the latch invariants (below).

The model (`KeygenModel`, `KeygenLink`): `kPhi` over the 33 registers, the adapter's 3 registers, five memories
(scratch 1,024 x 8; the kept memory as three 16,384 x 8 banks; the seed S, 128 x 8) and their five read latches;
`k_run_eq`: the generated `keygenHWKept3PortMem` IS the run of `kPhi` (kernel `rfl` against the elaborated circuit,
causality by the walker). `k_phi_split`: the split step `kP` IS `kPhi` (kernel `rfl`).

What differs from FORS, read in the generated text, and how the proof treats it:
- Two pending writes, both carrying `sDataR`: `sWenR` (an output byte of the secrets, written to scratch at `wptrR` one
  cycle later) and `sWen2R` (an output byte of the KEYS, WOTS-pk, node, surrogate and fold hashes, written to the kept
  bank `kWBankR` at `wptr2R` one cycle later). `settle` commits both (and advances both pointers); "output, no event,
  output" = "output, output".
- The idle read port: while idle, `addrR` follows the external `rdLevel` / `rdIdx` / `rdByte` (it addresses the kept
  banks for `rdData`). These inputs differ between the two configurations (they come from the sequencer), so `nrm`
  ignores `addrR` exactly where no step reads it before it is overwritten (`clrA`): idle (the next state is idle or
  `KY_L`), a launch state (`KY_L`, `SEC_L`, ..., `FO_L`, `CH_C` with `h != 15`: the step keeps it and the next state has
  the launch pulse) and a launch pulse (the step loads the descriptor address). `k_addr_insens`: replacing `addrR` there
  (and `kBankR` anywhere) leaves the next state the same up to `nrm`.
- `kBankR` (= `addrR[15:14]` of the cycle before) selects the kept latch; it is read only by the offered byte (source 5)
  and `rdData`, never by a register update, so it is treated like a latch.
- The kept latches are NOT restored by every step: a kept write in the step before may hit the kept read address (the
  node and fold hashes read kept and write their output to kept). The control invariant cannot exclude that (the timing
  of output bytes is the environment's), so `Lat` (scratch, S: restored after every step, `lat_step`) is separate from
  `LatK` (bank select and kept latches equal to the words at the current read address when the feeder reads kept):
  `latK_step` (after every step without a pending kept write), `latK_launch` (after a launch, `freshR` is low),
  `latK_noreq` (vacuous while no hash operation runs). Inside a request window the window invariant carries `LatK`
  while no output byte has come; `ordered` (no output before the last pair is accepted) makes that cover every accept.
- Kinds: 0 secrets, 1 chain step, 2 WOTS pk, 3 copy scratch -> cur, 4 write cur -> scratch (no sponge request), 5 KEYS,
  6 node, 7 surrogates, 8 root fold (`kindR` is 4 bits; `dSrc_ok` checks all 16 x 8 descriptor entries).

The relation (reviewer's required shape). `KSim s s'` (KeygenCongr.lean) := `nrm s = nrm s'` and the latches the next
step or the offered byte may consume agree (scratch when an operation runs with `freshR` and source 0; S whenever an
operation runs; `kBankR` and the three kept latches when an operation runs with `freshR` and source 5). `nrm`
(KeygenSim.lean) keeps every register except these, the adapter and all five memories:
- `doneR` (an output only);
- `sDataR` while neither write is pending. `k_sdata_insens`: then the state is equal to the original up to `nrm` and
  the step from it is the same up to `nrm`; the port and result outputs do not read it. Restored before use: a step
  that sets `sWenR` / `sWen2R` loads `sDataR` from that output byte, which both runs share;
- `freshR` while idle (read only through `freshEff`, under a running operation; false only in the reset state);
- `addrR` while `clrA` (above, `k_addr_insens`);
- `kBankR` and the five read latches: `k_latch_insens` (a step reads the latches only as the copy's scratch byte,
  where `Lat` gives the restored value), `theByte_fresh` (when keygen offers a byte it is the word at the current
  addresses: `Lat`, `LatK`), `k_rd_port` (`rdData`).
The congruence `k_congr` (one step maps `nrm`-equal states to `nrm`-equal states; idle and non-idle cases), the event
lemmas `k_acc`, `k_noev`, `k_out`, `k_outdone` (while a hash operation waits, the next state up to `nrm` depends on the
cycle only through the port event, from `settle s` with the canonical input), `k_request` / `k_request2` (one hash
request under `ClientOK`; keygen keeps `inValid` high after its last byte and `afterLast` keeps the accepted list the
same), `k_det` / `k_idle_det` / `k_idle_hold` / `launch_step` (outside windows), `KRunOK` / `k_chain`, `k_ded_runOK`,
`top_keygen_runOK` are FORS's arguments with these changes.

Main theorems (one line each):
- `top_keygen_chain` (TopKeygenChain.lean): for the keygen instance `i` of `signerTopHWSharedAllKept3Tm` (client 0)
  and any dedicated configuration (`x1`, `S'`) with `Svc.OK` + `SvcOrdered` on both sponges (same `F`),
  `KDedWired x1 S'` and prefix-compatible `kcmds`, at the `n`-th port `done` of each (`kndone` equal):
  `KSim (R x1 (d1 + 1)) (kState i (d2 + 1))`, and `kreqs` (the `ds` / `len` latched at each hash launch), accepted pairs
  (`ins`) and received bytes (`outs`) up to there are equal.
- `top_keygen_result` (KeygenResult.lean): with a dedicated keygen circuit `i1`, at every cycle after the `n`-th port
  `done` until either side launches a hash operation again or becomes idle (the first idle cycle included: after the
  last root fold it carries keygen's `done`), the two are `KSim`, show the same `busy`, `done`, `stage`, `pLo`, `pMid`,
  `pHi`, `rootLo`, `rootMid`, `rootHi` (the public key P || root at the done pulse), and hold the same kept memory (all
  three banks: tree nodes, surrogates, P, prf, root). `rdData`: `k_rd_port` (while idle, `rdData` two cycles after the
  read inputs is the kept word they address, `bR` included), so with the same kept memory and `bR` (part of `nrm`) the
  two show the same `rdData` for the same read inputs.
- `top_keygen_idle` (KeygenResult.lean): from the first idle cycle `d1 + 1 + k` / `d2 + 1 + k`, for `m` cycles in which
  neither side gets a keygen command (`kNoCmd`: `start`, `loadEn` low), the two states stay equal up to `nrm` and idle,
  with the same kept banks `Mk0`..`Mk2`. `top_keygen_idle_rddata`: a read at `k + m` with no command on either side from
  `k` up to and including `k + m` and the same `rdLevel` / `rdIdx` / `rdByte` gives the same `rdData` at `k + m + 2`.

Reads at and after the first idle cycle. `top_keygen_result` stops at the first idle cycle `k`, but `k_rd_port` reads
the kept banks of the cycle AFTER the read inputs (`rdData` at `t + 2` = the banks at `t + 1` at `rdAddr` of `t`), so a
read presented at `k` already needs the banks at `k + 1`. `k_idle_run` (KeygenResult.lean, the analogue of
`f_idle_run`) iterates `k_idle_hold` along a run from any idle cycle while no command is presented; its side
conditions come from the run: `launchR`, `opRunR`, `req` low at a reachable idle state, and NO PENDING WRITE there
(`idle_ctl`: `sWenR` and `sWen2R` are never set into an idle state, `run_sw` / `run_sw2`, so the commit that `settle`
would perform has already happened before the idle cycle and an idle step writes no bank), `kWBankR` from `InvK`, and
the port's `dn` low (`KRunOK.quiet`). So the whole state up to `nrm` (kept banks, `bR`, `stR = IDLE`) is held from `k`
through `k + m` when the inputs of `k`..`k + m - 1` carry no command; with no command also at the read cycle `k + m`
the banks agree at `k + m + 1`, and `rdAddr` agrees because it reads only `rdLevel` / `rdIdx` / `rdByte` and `bR`
(`rdAddr_in`, `rdAddr_nrm`). Reads presented inside the result window (busy cycles) are not covered and need not be:
there `addrR` belongs to the running operation and the read inputs do not reach `rdData` (`k_rd_port` needs idle).
Remaining obligation on the sequencer side (not proved here; part of "the top's sequencer presents the same idle
commands and read inputs to keygen in both configurations"): the reads are given the same `rdLevel` / `rdIdx` /
`rdByte` cycle by cycle relative to the `n`-th done, and no keygen command (`start` / `loadEn`) is issued between
keygen's first idle cycle and the last read.

Scope (as for the digest and FORS, and in the doc comments): `kndone` counts the port's `done`s (`sp.dn`), so the
theorems compare completions of the same rank that both sides have reached; the command sequences need only be
prefix-compatible (one side's tail may be missing); no liveness is claimed. The launch -> grant wait lies inside the
window (`top_keygen_runOK`: the window starts at `L + 1`, the grant at `g >= L + 1`, keygen sees nothing in between);
`ds` / `len` and the states at the window start, at the done and after it are derived (from reset, induction over the
`done`s), not assumed.

Keygen's non-port inputs and when they are read: `start` with `bIn`, `loadEn` with `loadData` — only while idle
(`k_idle_det`, `cmdX`); `rdLevel` / `rdIdx` / `rdByte` only while idle and only into `addrR` (ignored there; they reach
`rdData` alone, `k_rd_port`); everywhere else nothing (`k_det`, the event lemmas). The hypothesis on the external inputs
is that the sequence of idle commands (`kcmds`: one entry per idle cycle with `start` or `loadEn`, with the data that
cycle uses) is the same for both, as far as both go.

Axioms (`#print axioms`, recorded by the build): `k_out`, `k_body_causal`, `k_init`, `k_step`, `k_mem`, `k_sp`,
`k_port`, `k_run_eq`, `k_phi_split`, `invK_step`, `lat_step`, `latK_step`, `dSrc_ok`, `k_congr`, `settle_congr`,
`theByte_fresh`, `ksim_of_lat`, `wait_step`, `k_noev`, `k_acc`, `k_out`, `k_outdone`, `k_request`, `canon_wf`,
`k_request2`, `k_det`, `k_idle_det`, `k_idle_hold`, `launch_step`, `knext_req`, `k_chain`, `k_ds_const`, `k_ded_runOK`,
`k_ports_state`, `top_keygen_runOK`, `top_keygen_chain`, `k_after`, `k_sdata_insens`, `k_latch_insens`,
`k_addr_insens`, `k_rd_port`, `k_outs`, `top_keygen_result`, `k_idle_run`, `top_keygen_idle`,
`top_keygen_idle_rddata`: `[propext, Classical.choice, Quot.sound]`. No `sorryAx`,
no new axiom.

Hypotheses left (all explicit in the statements): `Svc.OK` and `SvcOrdered` for the top's shared sponge and for the
dedicated sponge, the same `F`; the dedicated wiring `KDedWired`; prefix-compatible idle command sequences.

Not proved: that the top's sequencer presents the same idle commands to keygen in both configurations; `SvcOrdered`
(and `Svc.OK`) for the narrow sponge; liveness; `F` (Keccak/SHAKE); a keygen analogue of `digest_stutter` (superseded
by the two-environment theorems); the sequencer side of the idle reads (same read inputs, no command until the last
read; `top_keygen_idle_rddata` assumes them); the layer's four ports.

Build cost (measured wall time of `MEM=24G memlimit lake build <module>` on this machine, each module alone):
KeygenStep 42 s, KeygenModel 8 s, KeygenLink 34 s, KeygenSplit 6 s, KeygenSim 18 s, KeygenCongr 37 s, KeygenEvents 22 s,
KeygenRequest 6 s, KeygenPhases 12 s, KeygenChain 48 s, KeygenEnv and TopKeygenChain 55 s together, KeygenResult 13 s.

### 15.10 The HT layer: model, port exclusivity, keygen read port, the four request windows, `LSim`, chain and result (sequencer obligations open)

Files (main tree, no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits, generator output semantics
and Verilog unchanged), all in `IP/PQC/Proof/`: `WencStep.lean`, `WsgnStep.lean`, `WpkStep.lean`, `LayerStep.lean`
(GENERATED by `gen_unit_step.py`, not trusted), `WencLink.lean`, `WsgnLink.lean`, `WpkLink.lean`, `LayerLink.lean`,
`WencSplit.lean`, `WsgnSplit.lean`, `WpkSplit.lean`, `LayerSplit.lean` (GENERATED by `gen_unit_split.py`, not trusted),
`LayerPhi.lean`, `LayerInv.lean`, `TopLayerInv.lean`, `LayerKRead.lean`. CI: the step "Build PQC shared-sponge arbiter
proofs ..." builds them; every module prints the axioms of its theorems.

What the layer is (read in the generated text). `htLayerHWPortMem` has its own sequencer (34 registers, 24 states), its
own adapter (client 6, the node hash th(P, adrs, left || right), 82 bytes in, 20 out), the signature memory (2,048 x 8)
with its read latch, and calls three sub-units, each a complete unit with its own adapter: the WOTS+C encoding
`wotsEncodeHWPort` (client 3, 19 registers, no memory), the WOTS sign unit `wotsSignHWPortMem` (client 4, 28 registers,
chain memory 1,024 x 8 and P || S memory 128 x 8) and the WOTS public-key unit `wotsHWPortMem` (client 5, 25 registers,
the same two memories). Clients 3..6 of the top are these four ports (checked against `tArb_clients` / `top_units`).

Generator changes (outputs for files without sub-unit calls byte-identical: the FORS and keygen step files and the
keygen split file were regenerated and compared). `gen_unit_step.py`:
a let `u := Sparkle.IP.PQC.<Mod>.<fn> args` (a sub-unit call; only the layer has them) is no longer an error: every
field `u.f` the body reads becomes a step parameter `u_f` (type read from the sub-unit's output structure), and each
argument `k` of the call is printed as `<P>Sub_<u>_<k>`. `gen_unit_split.py`: those become `<P>u_<u>_<k>`.

Proved (kernel-checked):
- `we_run_eq`, `ws_run_eq`, `wp_run_eq` (WencLink / WsgnLink / WpkLink): for ANY input signals each sub-unit's state
  (registers, adapter, memories, latches) at every cycle IS the run of its `*Phi`; `we_outs`, `ws_outs`, `wp_outs`: the
  outputs the layer reads (`found`, `fail`, `counter`, digits; `counter`, `rdOk`, `rdData`; `done`, pk) are functions
  of that state; `*_sp`, `*_port`: the adapter and the six request outputs.
- `l_subs` (LayerLink): the three sub-unit instances inside the generated layer ARE the generated sub-units applied to
  the signals `lEncIn` / `lSgnIn` / `lPkIn` (the layer's registers, inputs and the other sub-units' outputs, `lSub_*`).
  `l_run_eq`: for ANY input signals, the layer's WHOLE state `lState` (its registers, its adapter, the signature memory
  and latch, and the three sub-units' whole states) at every cycle IS the run of ONE state machine `lPhi` (the layer
  step reads the sub-units' outputs from their states, `l_outs`). `l_ports_state` (TopLayerInv): the layer's four
  request outputs are the four adapters' request registers.
- `we_phi_split`, `ws_phi_split`, `wp_phi_split`, `l_phi_split` (LayerPhi): the split steps are the transcribed ones.
- `InvE`, `InvG`, `InvK` and their step lemmas (LayerInv): each sub-unit's control invariant (launch pulse and running
  operation only in W states and never together; `req = opRunR` (encoding) or `req = opRunR && isHash`; `found` /
  `fail` / `rdOk` low while busy, `done` only at IDLE), kept by every cycle whose port gives no `done` while `req` is
  low. `LInv` / `lInv_step`: the layer's invariant: the three sub-unit invariants, its own adapter as above
  (`req = opRunR`, launch and operation only in `ND_W`), `vR` only in `CP_M`, and THE INTERFERENCE CLAUSES: the
  encoding is busy only in layer state `E_W`, the sign unit only in `S_W`, the public-key unit only in `L_W`.
- `l_excl`: at every cycle AT MOST ONE of the four ports requests (each request pins the layer to its own wait state).
  `l_sig_nowrite`: the signature memory is not written in a wait state (`E_W`, `S_W`, `L_W`, `ND_W`). `l_wait_cmds`:
  in a wait state the three sub-units get no command (`start`, `loadEn`, `loadDigEn` low) and every sub-unit other
  than the waited-for one is idle (and the layer's own operation is off unless in `ND_W`).
- `l_inv_run`, `l_inv_circuit`: `LInv` at every cycle of every run from reset (of the generated circuit) whose ports
  are quiet (`LQuiet`: each port's `done` only while its own adapter requests).
- `top_layer_quiet`, `top_layer_inv` (TopLayerInv): for the layer instance of `signerTopHWSharedAllKept3Tm`, `LQuiet`
  holds (a client owns the grant only while it requests, `ArbInv.req_of_own`; its `dn` is the owner's `done`), hence
  `LInv` at every cycle, with NO hypothesis (not even `Svc.OK`).
- `l_kRd_insens`, `l_kaddr_hold`, `l_knx` (LayerKRead): the keygen read port, below.

How completions on the four ports are ordered and counted. By `l_excl` the four ports never request at the same
cycle, and a port's `done` comes only inside its own request (`LQuiet`), so the four ports' completions are totally
ordered in time and never simultaneous. Within one layer run they come in the layer's order: the encoding's requests
(one per counter tried) in `E_W`, then the sign unit's (the PRF squeeze, then the chain steps) in `S_W`, then per leaf
the public-key unit's (in `L_W`) and the node hashes on the layer's own port (in `ND_W`); layer 2 has no tree part.
The planned chain theorem therefore counts completions of the same rank over the UNION of the four ports (each
completion tagged with its port), which is well defined and, by the order above, equivalent to counting per port.

Shared memories and interference (the reviewer's points). The sub-units' memories are private: in `lPhi` each sub-unit's
memories change only by its own step (`wsPhi`, `wpPhi`), driven only by its own inputs `lSgnX` / `lPkX`. The two P || S
memories are written by the same idle `loadEn` stream (both get `loadEn && idle`, `loadData`), only while the layer is
idle. The signature memory is written only by the layer's sequencer, in `CP_C` / `CP_M` (copy from the sign unit's
read port), `PW` / `PUSH` (path / stack nodes from `valR`), `T_RD` with `kphR = 3` (keygen read); `POP` reads it back
into `leftR`. None of these is a wait state (`l_sig_nowrite`), and the copy reads the sign unit's memory only after it
finished (`S_W` is left only on `rdOk`, which is low while it is busy). While one port waits, the other sub-units are idle without
commands (`l_wait_cmds`, proved) and the sequencer does not write the shared memory (`l_sig_nowrite`, proved); the layer's
own registers change only through the waited-for unit's completion signal (`found` / `fail`, `rdOk`, `done`) or, in
`ND_W`, through its own port's events (read in the transcription; the hold lemma is item 2 of the plan below).

The keygen read port and the top's `kdR` register (reviewer note). In the top, the layer's `kRdData` is `kdR`
(`kdR <~ kg.rdData`, one edge), keygen's idle read port gives `rdData` two edges after its read inputs (`k_rd_port`),
and the layer's read address outputs are its registers `kLvR` / `kIxR` / `kBR`. Proved on the layer side:
`l_kRd_insens`: the layer reads `kRdData` ONLY at a capture cycle (`T_RD` or `R_RD` with `kphR = 3`): at any other
cycle its whole next state is the same whatever `kRdData` is. `l_kaddr_hold`, `l_knx`: `T_NX` / `R_NX` enter
`T_RD` / `R_RD` with `kphR = 0`, and before the capture the state and the three address registers are held while
`kphR` counts 0, 1, 2, 3; so at a capture cycle `c + 3` the address has been constant since `c`: exactly the three edges
of the top's read path (`kdR` 1 + keygen 2). Connection OBLIGATION (not proved): at every capture cycle `c + 3` of the
layer, in both configurations, `kRdData` is keygen's kept word at the address of cycle `c` (in the top: keygen idle,
the top's own read path `isRD` not using keygen's read port then, and the same kept memory in both configurations,
`top_keygen_result`). By `l_kRd_insens` this is the only property of `kRdData` the layer depends on.

The layer's non-port inputs and when they are read (from the split step): `start` with `layerIn` / `treeIn` /
`leafIn` / `hIn` / `attemptCap`, `loadEn` with `loadData` (also forwarded to the sign and public-key units' P || S
loads), `mLoadEn` with `loadData` — only while idle; `rdAddr` only while idle (signature read port, feeds only
`rdData`); `kRdData` only at capture cycles (above). Everything else is driven by the layer's own registers.

Axioms (`#print axioms`, recorded by the build): every theorem listed above, including `l_run_eq`, `l_phi_split`,
`lInv_step`, `l_excl`, `l_sig_nowrite`, `l_wait_cmds`, `l_inv_circuit`, `top_layer_quiet`, `top_layer_inv`,
`l_kRd_insens`, `l_kaddr_hold`, `l_knx`: `[propext, Classical.choice, Quot.sound]`. No `sorryAx`, no new axiom.

Hypotheses: none for `top_layer_inv` and the LayerKRead lemmas; `LQuiet` for `l_inv_circuit` (discharged in the top).

#### 15.10.1 Round 2: the four request windows, sub-unit idle hold, capture history, keygen reads with independent delays

Files (main tree, no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits, generators and Verilog
unchanged), all in `IP/PQC/Proof/`: `KeygenIdleRd.lean`, `LayerKCap.lean`, `ReqWindow.lean`, `WencWin.lean`,
`LayerNodeWin.lean`, `WsgnWin.lean`, `WpkWin.lean`, `SubIdle.lean`. CI: the same step builds them and prints the axioms
of every main theorem. `KeygenResult.lean`, `ForsResult.lean` and sections 15.8 / 15.9 are not changed.

The window argument, once (`ReqWindow`). The one-request proofs of FORS and keygen (`f_request`, `k_request`,
`k_request2`) are the same argument over different state machines. `ReqWindow` states it once over an abstract
`Engine` (step `P`, normal form `nrm` = what the relation keeps, `settle` = lazy writes committed and the accept bubble
set, `Wait`, the port's `inValid` and offered pair, a canonical pair `cOffer`, canonical inputs) with the engine's
event lemmas as the hypotheses `EngineOK` (wait kept without `done`; `settle` congruent and idempotent; congruence of
a waiting step; no event = `settle`; accept / output / output with `done` = the canonical step from `settle`; the
offered pair at an accept = `cOffer (settle s)` under an auxiliary invariant `Aux`; `cOffer` reads only what `nrm`
keeps; `Aux` kept by every waiting cycle without an output byte). The window runs along ANY trace
(`S (t + 1) = P (S t) (X t)`), not only a run from reset, because the layer's sub-units are driven by the layer.
`w_request` (one window under `ClientOK`), `canon_wf`, `w_request2` (two windows from states equal up to `nrm`: same
accepted pairs, same received bytes = `F ds len ins`, equal up to `nrm` after `done`).

The four engines (plan item 1, done), each with its relation and exactly what it ignores:
- Encoding (client 3), `WencWin`: registers only; relation = EQUALITY of the whole state (`nrm = id`, `settle = id`):
  it ignores nothing. `we_noev` (a cycle without event keeps the state exactly), `we_in` (a waiting step reads the
  inputs only through `rdy` under `inValid`, `ov`, `ob` under `ov`, `dn`), `weEngine_ok`, `we_request2`.
- The layer's own node hash (client 6), `LayerNodeWin`: state = the whole `LSt`, relation `ndNrm` = the layer's 34
  registers, its adapter and the signature memory. Ignored: the signature latch `Dsig` (read only by `POP` and
  `rdData`, not in `ND_W`) and the three sub-units' states. Why dropping the sub-units is sound for this window:
  `nd_in` (in `ND_W` the layer's step reads neither the sub-units' outputs nor `Dsig`: every such read is guarded by
  another layer state; and the inputs only through the node port's events); the sub-units are held separately
  (`SubIdle`, below). `nd_nowrite` (no signature-memory write in `ND_W` with `vR` low), `nd_noev_L`, `ndEngine_ok`,
  `nd_request2`. Waiting predicate `ndWait`: `ND_W`, operation running, no launch pulse, `vR` low, no done pulse.
- Sign unit (client 4), `WsgnWin`, keygen-like: relation `gNrm` = every register, the adapter, the chain memory and
  the P || S memory. Ignored: `sDataR` while `sWenR` is low (read only as the chain-memory write data under `sWenR`;
  restored by `capSec`, which loads it from the output byte both runs share); the chain-memory latch `DmemByte` (no
  hash consumes it: `g_dSrc`, the descriptor source is never 0 for a hash kind; only the copy reads it); the P || S
  latch `DpsMem` (`GLat`: it is the word at the current P || S address after every waiting step, `g_lat_step`; the
  offered byte is `gOffer` of the state, `g_off_port`). `settle` commits the lazy secret write (`sWenR`) and sets
  `freshR` (not read in a hash: the source is never 0). Lemmas: `g_U` (the step does not read what `gNrm` clears),
  `g_S` (the step from `settle s` = from `s`), `g_V` (inputs only through the events), `g_N` (no event = `settle`),
  `g_settle_congr`, `g_settle_idem`, `gEngine_ok`, `g_request2`. `gWait`: a W state, operation running, no launch,
  a hash kind, source register not 0, no done pulse.
- Public-key unit (client 5), `WpkWin`, keygen-like with a memory read in the hash: the PKH hash's third segment reads
  800 bytes of the chain memory (source 0) through `DmemByte` with the `freshR` bubble. Relation `pNrm` as `gNrm`
  (ignores `sDataR` without a pending write, `DmemByte`, `DpsMem`). `PLat` (carried while no output byte has come):
  `DpsMem` restored, no pending write, and (`freshR` and source 0) -> `DmemByte` = chain memory at `addrR`;
  `p_lat_step` (kept by every waiting step without an output byte: no chain-memory write then, and an accept from
  the memory clears `freshR`), `p_off_port` (at an accept `inValid` means `freshR` or a non-memory source).
  `p_S` needs the accept to be the same from `s` and `settle s` (true at an accept and with `rdy` low; the output
  cases go through `p_V` first). `pEngine_ok`, `p_request2`.

Sub-units idle during another port's wait (plan item 2, the idle-hold part, done), `SubIdle`: `we_idle_hold` (the
encoding unit idle, no `start` / `loadEn`, no `done`, done pulse low: state kept EXACTLY), `we_idle_done`;
`ws_idle_hold` / `wp_idle_hold` (idle, no command, no `done`, no launch / operation / pending write, `freshR` set,
done pulse low: kept up to `gNrm` / `pNrm`); `ws_idle_ctl` / `wp_idle_ctl` (with `InvG` / `InvK`: a unit becomes idle
only from `FE` / `IDLE`, so no pending write and `freshR` set at an idle state; the reset state is idle with `freshR`
low and is the same in both configurations); `ws_idle_latch` (idle: the sign unit's chain latch is the chain memory at
`rdAddr` = the layer's `aR`). These are per sub-unit; the layer's whole state is NOT assumed held during a wait.

Keygen reads with independent delays (reviewer), `KeygenIdleRd`: `top_keygen_idle_rddata2`: as
`top_keygen_idle_rddata` but the read is presented `m1` cycles after the dedicated side's first idle cycle and `m2`
after the top's (each side: no keygen command from its first idle cycle up to and including its own read); with the
same `rdLevel` / `rdIdx` / `rdByte` the `rdData` two cycles after each side's own read agree (both sides' kept banks
are those of their first idle cycle, `k_idle_two`, which agree). Sequencer obligation left: same read inputs at the
two read cycles, no keygen command in between on each side.

Capture history (reviewer), `LayerKCap`: `l_enter_rd` (`T_RD` / `R_RD` are entered only from `T_NX` / `R_NX` /
`T_RD` / `R_RD`), `l_rd_hist` (along any run starting with `kphR = 0`: in `T_RD` / `R_RD` with `kphR = k` the `k`
cycles before were in the same state with `kphR = 0 .. k - 1` and the same address), `l_cap_hist` / `l_cap_circuit`
(at every capture cycle `t` of the generated layer, on any inputs: `t >= 3`, `kphR = 0` at `t - 3`, state and read
address constant over `t - 3 .. t`). So every capture is preceded by its own phase-0 address cycle; each configuration
has its own `c = t - 3`.

Axioms (`#print axioms`, recorded by the build): `top_keygen_idle_rddata2`, `k_idle_two`, `l_enter_rd`, `l_rd_hist`,
`l_cap_hist`, `l_cap_circuit`, `w_request`, `w_request2`, `we_wait_step`, `we_noev`, `we_in`, `weEngine_ok`,
`we_request2`, `nd_in`, `nd_wait_step`, `nd_noev_L`, `nd_nrm_step`, `nd_ev`, `ndEngine_ok`, `nd_request2`,
`g_dSrc`, `g_wait_step`, `g_U`, `g_S`, `g_V`, `g_N`, `g_settle_congr`, `g_settle_idem`, `g_off_port`, `g_lat_step`,
`gEngine_ok`, `g_request2`, the `p_*` analogues, `pEngine_ok`, `p_request2`, and the `SubIdle` lemmas:
`[propext, Classical.choice, Quot.sound]`; `canon_wf`: `[propext, Quot.sound]`. No `sorryAx`, no new axiom.

Hypotheses of the window theorems (explicit in the statements): `ClientOK` on both windows with the same `F`, `ds`,
`len`; the trace equations; the waiting predicate and (sign / public-key) `GLat` / `PLat` at the window start; equality
up to the relation at the window start. Discharging them in the top is the chain (item 3).

#### 15.10.2 Round 3: `LSim`, the whole-layer windows, the chain over the four ports, the top, the result

Files (main tree, no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits, generators and Verilog
unchanged; `KeygenResult.lean`, `ForsResult.lean`, 15.8 / 15.9 not changed), all in `IP/PQC/Proof/`:
`LayerSimSub.lean`, `LayerSim.lean`, `LayerHold.lean`, `LayerWin.lean`, `LayerChain.lean`, `TopLayerChain.lean`,
`LayerResult.lean`. CI: the same step builds them; every module prints the axioms of its main theorems.

The relation `LSim s s'` (LayerSim) KEEPS: the layer's 34 registers (up to `lZ`, below), its adapter (node port), the
signature memory, the encoding unit's whole state, the sign unit up to `gI` and the public-key unit up to `pI`. It
IGNORES exactly:
* the layer's done pulse `doneR` while idle (`lZ`; read by no step, `lp_setD`; an idle step clears it, so a run that idles
  is related to one that starts at once);
* the signature latch `Dsig` except in `POP` (read only by `leftR` in `POP`; `POP` is never entered from `IDLE`,
  `l_pop_nidle`, so the latch is reloaded from the kept memory at the kept `wAR`: no latch invariant is needed);
* the sign unit's chain latch `DmemByte` except while its copy runs (`gCopyRun`: `kCOPY` and `opRunR`, the only register
  update reading it is `copyCur`) or the layer writes it in `CP_M` (`vR`, `rdData` into the signature memory): after
  every lockstep step it is the kept chain memory at the kept read address (`aR` while idle, `addrR` otherwise, `ws_D`);
* the public-key unit's chain latch except while its copy runs (`pCopyRun`);
* inside the sign / public-key unit (`gI = gNrm ∘ gFr`, `pI`): `sDataR` without a pending write, the P || S latch
  `DpsMem` (read only by the offered byte, which no register update reads), and `freshR` while the unit is idle (no
  operation runs, so it is read nowhere; every idle step sets it; the reset state has it low).
Sub-unit congruence in EVERY state (LayerSimSub): `we_V_all` (encoding: the step reads the inputs only through `rdy`
under `inValid`, `ov`, `ob` under `ov`, `dn`, the commands, `loadData` under `loadEn`), `ws_fr` / `ws_U_all` / `ws_V_all`
/ `ws_congr` and the `wp_*` analogues (sign / public key: `gI`-related states whose chain latches agree while a copy
runs step, under related inputs `GInEq` / `PInEq`, to `gNrm`-related states), `gi_of_nrm`, `pi_of_nrm`; idle holds
`ws_idle_holdI` / `wp_idle_holdI` (no `freshR` hypothesis). Layer step: `lxn s x` = the inputs as the layer reads them
in state `s` (commands only while idle, `kRdData` only at a capture cycle, each port's `rdy` under its `inValid`, output
bytes under `ov` / `capO`); `l_xn` (the register step reads `x` only through `lxn`, 34 per-register lemmas), `l_st`
(it reads the state only through the registers, the encoding unit's outputs, the sign unit's counter and `rdOk`, the
public-key unit's outputs and `Dsig` in `POP`). THE LOCKSTEP CONGRUENCE `lsim_step`: `LSim`-related reachable states
(`LInv`) with the same `lxn` step to `LSim`-related states (registers, adapter, signature memory incl. the `CP_C` /
`CP_M` / `PW` / `PUSH` / capture writes, `Dsig` into `POP`, the three sub-units, their latches).

Holds and invariants (LayerHold): `LInv2` (`lInv2_step`, `l_inv2_run`): a sub-unit's done pulse only while the layer
waits on it, no pending write in an idle sign / public-key unit, the layer's done pulse only at `IDLE`. `l_stay_E` /
`_G` / `_K` (the layer stays in a unit's wait state while the unit is busy), `l_hold_L` (registers kept EXACTLY in
`E_W` / `S_W` / `L_W` with the completion signal low), `l_hold_CM`, `l_hold_subs` (other sub-units kept in a wait state),
`l_idle_hold` (idle without command, ports quiet: `LSim (lP s x) s`).

Whole-layer windows (LayerWin): `lwin_E`, `lwin_G`, `lwin_K`, `lwin_N`: two layer traces whose port-p windows satisfy
`ClientOK` (same `F`, `ds`, `len`) and start `LSim`-related in p's waiting state (with `GLat` / `PLat`) accept the same
pairs, receive the same bytes (`F ds len ins`) and are `LSim`-related after `done` (the port's window theorem plus
everything else held). Bridges from a launch step: `we_launch`, `ws_launch` (+ `GLat`), `wp_launch` (+ `PLat`),
`nd_launch`.

The chain (LayerChain): completions are counted over the UNION of the four ports (`lDn`, `ltags` = the port tag of every
`done`, `lnd` = their number); `LRunOK` = per port: quiet while its adapter does not request (`ov`, `done`), every window
from the cycle after a launch to its first `done` a `ClientOK` window (same `F`); `LKRd x kw` = at every capture cycle
`kRdData` is `kw` of the layer's read address registers. `lnext` (one more completion: launch on a port -> lockstep
step + that port's window, the port of the completion DERIVED from `LSim` at the previous boundary (`winP_facts`: while
p waits the other ports do not request, so the first completion is p's); idle -> same command lockstep / one side holds;
otherwise lockstep with `LKRd`), `l_chain`: for every `n`, after the `n`-th completion of each run: `LSim`, no port
requesting, the SAME port tag, and the same per-port requests (`ds` / `len` at each launch), accepted pairs, received
bytes and idle commands (`lobs`).

The top (TopLayerChain): generic per-port contracts `ded_quiet` / `ded_win` (dedicated sponge, `DedPort`) and
`arb_quiet` / `arb_win` (client of the top's arbiter, from `arb_clientOK`, the launch -> grant wait inside the window);
`LDedWired` (four dedicated sponges, one per port), `l_ded_runOK` (the run contract DERIVED for the dedicated side),
`l_ports_full` (kernel `rfl`: the layer's `ds` / `len` / offered streams are state functions), `top_layer_runOK`
(clients 3..6 of `signerTopHWSharedAllKept3Tm` satisfy `LRunOK` when the shared sponge satisfies `Svc.OK` and
`SvcOrdered`), `top_layer_chain` (against any dedicated configuration with the same `F`).

The result (LayerResult): `l_lock` (after a related boundary, `k` launch-free non-idle steps keep `LSim` and give EQUAL
registers after each step), `l_result` / `top_layer_result` (after the `n`-th completion and `k >= 1` such steps the
register outputs the top reads agree: `busy`, `done`, `fail`, `rdOk`, `stage`, the root, the keygen read address,
`lOutR`), `l_rddata` / `l_run_rddata` (`rdData` = `rdOk ? Dsig : 0`: two related idle cycles read with the same `rdAddr`
and no command give related next states with the same `rdData`).

Axioms (`#print axioms`, recorded by the build): every theorem above (`ws_congr`, `wp_congr`, `we_V_all`, `ws_launch`,
`wp_launch`, `l_xn`, `l_st`, `lsimx_step`, `lsim_step`, `lInv2_step`, `l_hold_L`, `l_idle_hold`, `lwin_E` .. `lwin_N`,
`lnext`, `l_chain`, `l_ded_runOK`, `top_layer_runOK`, `top_layer_chain`, `l_result`, `top_layer_result`, `l_rddata`,
...): `[propext, Classical.choice, Quot.sound]` (some generic port lemmas `[propext]`). No `sorryAx`, no new axiom.

Hypotheses of `top_layer_chain` / `top_layer_result` (as of round 3; round 4, 15.10.4, replaces `LKRd` by the
per-capture `LKAgree` and derives the stretch): `Svc.OK` and `SvcOrdered` for the top's sponge and for each of the
four dedicated sponges, the same `F`; `LDedWired`; prefix-compatible idle command sequences (`lcmds`, as `lxn` records);
`LKRd` with the SAME `kw` in both configurations; same completion rank; for the result the stretch `k` (no launch, not
idle, stated on the dedicated run); for `rdData` the same `rdAddr` at the two read cycles, idle, no command. Scope:
completions of the same rank; no liveness.

#### 15.10.3 NOT proved (connection obligations, revised in round 4)

Stated precisely; none is assumed inside a proof except as the named hypothesis of `top_layer_chain` /
`top_layer_result`. Signal names are those of the generated top `signerTopHWSharedAllKept3Tm` (top sequencer register
`stR`, `isRD = (stR == 4)`, `isKG_S = (stR == 2)`, keygen instance `kg`, layer instance `lay`, register `kdR`).

1. SAME IDLE COMMANDS (hypothesis `hext` of `l_chain` / `top_layer_chain` / `top_layer_result`): for all `T1`, `T2`,
   `lcmds x1 T1` and `lcmds (lInAt i) T2` are prefix-compatible, where `lcmds` lists `lxn s y` (the inputs as the
   layer reads them: `start` with `layerIn` / `treeIn` / `leafIn` / `hIn` / `attemptCap`, `loadEn` / `mLoadEn` with
   `loadData`, only while the layer is `IDLE`) at every idle cycle carrying a command. In the top these inputs are
   `isL_S`, `layLd`, `layByte`, `layMLd`, `lyR`, `treeL`, `leafL`, `hL`, `capR`: functions of the top sequencer's
   state and its memories (`bMem`, `sMem`, `mCur`), so the obligation is about the top sequencer's `LD_L` / `L_S`
   phases. NOT proved (needs a step model of the top sequencer).
2. PER-CAPTURE KEYGEN READS (hypothesis `LKAgree x1 (lInAt i) D1 D2`, `D` = the target completion or the result cycle):
   at the `k`-th capture cycle of each configuration before `D1` / `D2` (`lCap`: `T_RD` / `R_RD` with `kphR = 3`;
   `k` = `lncap`, the number of earlier captures), if the read addresses `(kLvR, kIxR, kBR)` agree, the captured
   `kRdData` agree. For the top it would follow from, at every capture cycle `t` of the top's layer (`l_cap_circuit`:
   `t >= 3`, `kphR = 0` at `c = t - 3`, state and address constant over `c .. t`):
   (a) ISRD NON-CONFLICT: the top is not in `isRD` at cycles `c .. t - 2`, so keygen's read inputs there are
       `lay.kRdLevel` / `lay.kRdIdx` / `lay.kRdByte` (the `Signal.mux isRD ...` arguments of `kg`);
   (b) KEYGEN IDLE WITHOUT COMMAND over `c .. t - 1`: `kg`'s `stR = 0`, no launch, no running operation, and its
       command inputs (`isKG_S`, `idle && loadEn`) low, so `k_rd_port` gives `kg.rdData` at `t - 1` = keygen's kept word
       at the address presented at `t - 3` (the kept banks of that key generation);
   (c) THE WIRING `kdR <~ kg.rdData` and `lay`'s `kRdData` argument = `kdR` (generated text), so `kRdData` at `t` =
       `kg.rdData` at `t - 1`;
   (d) CORRESPONDING KEY GENERATIONS: the `k`-th captures of the two configurations read key generations whose kept
       banks agree (`top_keygen_result` / `top_keygen_idle`, `top_keygen_idle_rddata2` for different delays). Unlike
       round 3 this does NOT require one key for all time: each pair of corresponding captures may read its own key
       generation (re-keygen between layer runs is allowed).
   (a), (b) need an invariant of the top sequencer relating its state to the layer's (the layer is busy only in the
   top's `L_S` / `L_W`, and keygen is idle without command then); (c) is a fact of the generated text. NOT proved:
   the top's sequencer registers (`stR`, `kdR`) and keygen's read-input arguments are not fields of the widened view
   `TInt` of `SpArbiterTop` (it exposes the arbiter registers and the unit instances), so even (c) needs that view
   extended and its kernel-`rfl` facts re-checked; not cheap, not attempted. For the dedicated configuration
   `LKAgree` is an assumption on how the dedicated environment drives `kRdData`.
3. (Round 3 item 3, the stretch of `top_layer_result`) DONE in round 4: derived from the layer's phase structure
   (15.10.4).
4. `rdData`: the same `rdAddr` at the two read cycles with the layer idle and no command (the top's `CP_L` phase
   presents its `aR` register as `rdAddr`); not proved, same reason as 1.

#### 15.10.4 Round 4: per-capture keygen reads, the result cycle derived

Files changed (no new module; no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits, generators and
Verilog unchanged; `KeygenResult.lean`, `ForsResult.lean`, 15.8 / 15.9 not changed): `LayerChain.lean`,
`TopLayerChain.lean`, `LayerResult.lean`. CI: the same step builds them (targets unchanged).

Per-capture keygen reads (reviewer item 1). Round 3's `LKRd x kw` fixed ONE address -> word function `kw` for all
time in both runs; with re-keygen the word at an address changes between keys, so such a `kw` cannot be obtained from
per-capture facts. Now (LayerChain): `lncap x T` = the number of capture cycles (`lCap`, LayerKRead) before `T`;
`LKAgree x1 x2 D1 D2` = for all `t1 < D1`, `t2 < D2` that are capture cycles of their runs with the same rank
(`lncap x1 t1 = lncap x2 t2`) and the same read address (`lKAddr`), `(x1 t1).kRdData = (x2 t2).kRdData`. Nothing is
required at or after the bounds. The relation carried by the induction (`LRel`) now also has `lncap x1 t1 = lncap x2 t2`
(captures happen only in lockstep steps: none in a wait state, `lcap_wait`, none while idle, `lcap_idle`; related
states capture together, `lcap_sim`, at the same address, `lkaddr_sim`; `lncap_win`: no capture over a port window),
so at each lockstep capture the two runs are at captures of the same rank and `lxn_nidle` takes the word from
`LKAgree`. `l_chain` / `top_layer_chain` take `LKAgree x1 x2 d1 d2` for the target completions `d1` / `d2` (the
recursion uses it for earlier completions by `lkagree_mono`) and also return `lncap x1 (d1 + 1) = lncap x2 (d2 + 1)`.
`lkagree_of_kw`: the round-3 single-key form (`LKRd x1 kw`, `LKRd x2 kw`) implies `LKAgree` for any bounds.

The result cycle derived (reviewer item 2), LayerResult. `done_wait` (a completion comes in a wait state: the
completing port requests by `LQuietOV`, and a request pins the layer to that port's wait state, `e_busy` ..
`l_busy`); `l_wait_next` (the step out of `E_W` / `S_W` / `L_W` / `ND_W` never enters `IDLE`: from the transcription
of `stR`, E_W -> E_W / D_LD / FAIL, S_W -> S_W / CP_C, L_W -> L_W / EV, ND_W -> ND_W / EV); `launch_none` (a launch at
`u` on any port keeps that port's wait state while it has no `done`, `we_wait_step` / `g_wait_step` / `p_wait_step` /
`nd_wait_step`; so if no completion comes over `u .. e - 1` and the layer is idle at `e`, nothing was launched at
`u`). `l_result` now takes, instead of the stretch: `e1` with `d1 < e1`, the layer `IDLE` at `e1`, not `IDLE` over
`d1 + 1 .. e1 - 1`, and no completion over `d1 + 1 .. e1 - 1` (i.e. `e1` is the result cycle of the layer run whose
last completion is `d1`: `done` = `doneR` is raised there from `FE`, `fail` from `FAIL`). It DERIVES `d1 + 1 < e1`
(so `k = e1 - d1 - 1 >= 1`), the launch-free non-idle stretch (by `launch_none` and minimality), and for the second
run: idle at `e2 = d2 + (e1 - d1)`, not idle and no completion over `d2 + 1 .. e2 - 1` (the same phase structure),
`LSim` and equal `lOutR` at `e1` / `e2`. `l_lock` carries the capture count and uses `LKAgree` up to its bounds.
`top_layer_result`: the same for the top's layer against the dedicated configuration (hypotheses on the dedicated
run only; the top's result cycle and its phase structure are derived).

Changed / new statements:
- `LKAgree`, `lncap`, `lKAddr` (defs), `lkagree_mono`, `lkagree_of_kw`, `lcap_wait`, `lcap_idle`, `lcap_sim`,
  `lkaddr_sim`, `lncap_win`, `l_wait_next`, `done_wait` (new, LayerChain).
- `lxn_nidle`: `LKAgree x1 x2 D1 D2`, `t1 < D1`, `t2 < D2`, `lncap x1 t1 = lncap x2 t2` instead of `LKRd x1 kw`,
  `LKRd x2 kw`. `caseE` .. `caseN`: also take the capture count after the launch step. `lnext`: `LKAgree x1 x2 d1 d2`
  for its targets instead of `kw`. `l_chain`: `... -> lnd x1 d1 = lnd x2 d2 -> LKAgree x1 x2 d1 d2 -> LSim ∧ LNoReq ∧
  tag ∧ lobs ∧ lncap` (no `kw`).
- `top_layer_chain`: `LKAgree x1 (lInAt i) d1 d2` instead of `∀ kw, LKRd x1 kw -> LKRd (lInAt i) kw`; returns the
  capture counts too.
- `l_lock`: bounds `D1` / `D2` with `LKAgree`, the capture count carried; `launch_none` (new); `l_result` and
  `top_layer_result`: `d1 < e1`, idle at `e1`, first idle after `d1`, no completion in between, `LKAgree` up to
  `e1` / `d2 + (e1 - d1)` -> `d1 + 1 < e1`, `LSim`, equal `lOutR`, idle at `e2`, not idle and no completion before
  `e2` on the second run.

Axioms (`#print axioms`, recorded by the build): `lkagree_of_kw`, `lcap_sim`, `lncap_win`, `l_wait_next`,
`done_wait`, `lxn_nidle`, `caseE` .. `caseN`, `lnext`, `l_chain`, `top_layer_chain`, `l_lock`, `launch_none`,
`l_result`, `top_layer_result`: `[propext, Classical.choice, Quot.sound]`. No `sorryAx`, no new axiom.

Remaining: the connection obligations of 15.10.3 (same idle commands; per-capture keygen reads via (a) isRD
non-conflict over `c .. t - 2`, (b) keygen idle without command over `c .. t - 1`, (c) the `kdR` wiring, (d)
corresponding key generations; `rdData` read address). Liveness (that `e1` exists) is not claimed.

### 15.11 Round 5: the top's sequencer (second view, invariants, the top side of the connection obligations)

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits, generators and Verilog unchanged;
`KeygenResult.lean`, `ForsResult.lean`, 15.8 / 15.9 not changed), all in `IP/PQC/Proof/`: new `TopSeqView.lean`,
`TopSeqInv.lean`; changed `TopKeygenChain.lean`, `TopLayerInv.lean`, `TopLayerChain.lean`, `LayerChain.lean`,
`LayerResult.lean` (new `_of` / `_loc` forms; every existing statement kept). CI: the same step builds the two new
modules; every module prints the axioms of its theorems. Build cost (measured, `MEM=24G memlimit lake build`, the
module alone, dependencies built): TopSeqView about 10 s, TopSeqInv about 2.5 min.

The second view (TopSeqView). `TInt` (section 14) exposes only the arbiter registers and the unit instances; the
existing theorems obtain each unit's input record EXISTENTIALLY from `top_units`, so nothing could be said about which
top signals drive a unit. `#cdo_widen_rl` (CdoRead's `#cdo_widen_into` with register fields, read by name from the
binders in scope at the generated `return`) builds `TSeq`: the registers `stR`, `segR`, `cR`, `aR`, `lyR`, `kdR`,
`bkR`, `capR`, `idxSh`, `nTR`, `keyValidR`, `outValidR`; the lets `idle`, `isKG_S`, `isKG_W`, `isRD`, `isL_S`,
`isLD_F`, `isLD_I`, `isF_S`, `isCP_F`, `stNew`, `sweepEnd`, the command lets (`cmdClr`, `cmdKgAny`, `cmdKg`, `cmdKgNo`,
`cmdSign`, `cmdSignOk`, `cmdSignNo`), `stEnd`, `cpEnd`, `outLastV`, `doneLast`, `seedFull`, the layer's and FORS's
load lets, the port lets of clients 0, 2..6, `shByte`; the instances `kg`, `dig`, `fors`, `lay`. Facts, each by kernel
`rfl` against the generated text: `sq_regs` / `sq_next` / `sq_init` (slots 0, 14, 21 of the state are `stR`, `kdR`,
`keyValidR`; `stR <~ stNew`, `kdR <~ kg.rdData`, the `keyValidR` line), `sq_comb` (state decode, command lets,
`doneLast`, `stNew = stNext ..` where `stNext` is a value-level transcription of the 27-way mux), `sq_units` (`kg =
kU (kIn0 ..)`, `lay = lU (lIn0 ..)` with EXPLICIT records: keygen `start = isKG_S`, `loadEn = idle &&& loadEn`, read
inputs `mux isRD .. lay.kRdLevel` etc.; layer `start = isL_S`, `kRdData = kdR`; the same instances as `TInt`'s),
`sq_ports` (`PortOK` for clients 0, 3..6), `sq_fors` (FORS: `fors = fU (fIn0 ..)`, `start = isF_S`, `loadEn =
isLD_F`, `loadIdxEn = isLD_I`, `rdAddr = aR`, client 2). `seq_run` / `seq_units`: the same along the top's run
(`loop_fixS`: `top_loop_fix` restated with the register list `TS`). The existential forms are refactored, not
duplicated: `top_keygen_runOK_of`, `top_layer_quiet_of`, `top_layer_runOK_of` take any input record with `PortOK`
(the old theorems are corollaries, statements unchanged).

Proved (TopSeqInv; main theorems, one line each):
- `seq_inv`: along the top's run, keygen is busy only while the top is in `KG_W` (3) and the layer only while the
  top is in `L_W` (16) (induction over the run; `KG_W` / `L_W` are left only on the unit's `done` / `fail`, which
  occur only at the unit's `IDLE`: `InvK.dn`, `LInv2.lD`, and the new `l_fail_run`: `failR` only at `IDLE`).
  Hypothesis: keygen's port quiet outside requests (`top_kq`, from `Svc.OK` + `SvcOrdered` of the shared sponge).
- `cap_phase` (15.10.3 (a), (b)): at a capture cycle `t` of the top's layer, over `t - 3 .. t`: the top is in
  `L_W`, `isRD` is low, keygen is idle with no launch / running operation and gets no command (`kNoCmd`), the
  layer's read address is constant.
- `top_kdR` (15.10.3 (c)): `kRdData (t + 1) = kdR (t + 1) = kg.rdData t`.
- `cap_read`: the captured word is keygen's kept memory at `t - 2` at the address formed at `t - 3` from the
  layer's read address (`k_rd_port`).
- `sign_back`, `kv_inv`, `kv_hist`: a sign state (`RD` .. `CP_L`) is reached from a `cmdSignOk` at `s0` through
  sign states only; the key is invalid in `KG_S` / `KG_W`; a valid key at `s0` has a cycle `d < s0` where the top
  saw keygen's `done` in `KG_W`, with no `KG_S` / `KG_W` and no seed byte over `d + 1 .. s0 - 1` (so `d` is the
  LAST keygen completion before the sign start). The cases of `stNext` are split by `stn_cases` (27 branches).
- `sign_key` (15.9's read obligation and 15.10.3 (d), top side): at every sign-state cycle `u`, keygen got no
  command over `d .. u` and its state over `d .. u + 1` is its state at `d` (its first idle cycle after the last
  completion) up to `nrm`.
- `top_cap_key` (15.10.3 (d), top side, as the reviewer asked: derived from the keygen history of the same sign
  start, not from capture counting): every capture at `t` reads `kWord (kState (kI0 x) d) (lKAddr ..)`, the kept
  word of keygen's state at `d` for the sign started at `s0` (`TopKey`).
- `top_rd_read` (15.9, top side): a read in the top's `RD` phase at `u` returns at `u + 2` the kept word of the same
  key at the `RD` address (`rdAddrRD`: level 12 / 14 / 13 by `segR`, index 0, byte `cR[4:0]`).
- `fors_cmd`, `fors_copy`, `fors_copy_nocmd` (15.8's copy obligation, top side): FORS's commands are exactly the
  states `F_S` / `LD_F` / `LD_I` and its `rdAddr` is `aR`; after the top sees FORS's `done` in `F_W` at `d` it is in
  `CP_R` / `CP_F` until `LD_L`, so FORS gets no command from `d` through every copy read.
- `top_lkagree`: `LKAgree x1 (lInAt (lI0 x)) D1 D2` from `OtherKeys x x1 D1 D2` (a hypothesis on the OTHER run only:
  each of its captures paired with a top capture, same rank and address, returns the top's key word for it).
- `top_layer_chain_seq`, `top_layer_result_seq`: the top's layer against a dedicated configuration with `LKAgree`
  discharged; hypotheses left: the sponge contracts, `LDedWired`, `OtherKeys`, and the localized command prefix.
- `l_chain_loc`, `l_result_loc`, `top_layer_chain_of`, `top_layer_result_of` (reviewer item 1): the idle command
  sequences are compared only up to the target completion (`LCmdPre x1 x2 (d1 + 1) (d2 + 1)`: prefix-compatible for
  all lengths `T1 <= d1 + 1`, `T2 <= d2 + 1`), so a command that depends on this result is not constrained;
  `l_chain` / `l_result` / `top_layer_chain` / `top_layer_result` keep the all-lengths form as corollaries.

Axioms (`#print axioms`, recorded by the build): every theorem above and the view facts: `[propext,
Classical.choice, Quot.sound]` (`ite_cases2`: none). No `sorryAx`, no new axiom.

Status of the connection obligations (15.10.3, revised; kept until discharged; UPDATED in rounds 6 and 7, details
15.12, 15.13):
1. SAME IDLE COMMANDS. Layer: localized (`LCmdPre`, above); the comparison itself NOT proved (it would need the
   layer's command inputs `isL_S`, `layLd`, `layByte`, `layMLd`, `lyR`, `treeL`, `leafL`, `hL`, `capR` as functions of
   the sign's data `bMem`, `sMem`, `mCur` and the digest's outputs, a statement about two tops). Keygen, FORS, digest:
   LOCALIZED in round 6 (`KCmdPre` / `FCmdPre` / `DCmdPre` up to bounds beyond the target `done`; `k_chain_loc`,
   `k_result_loc`, `k_idle_loc`, `f_chain_loc`, `f_result_loc`, `f_idle_loc`, `d_chain_loc`, `top_digest_chain_loc`,
   `top_digest_result_loc`); the comparison itself NOT proved (same reason). Round 7: keygen's `KCmdPre` DERIVED from a
   common accepted command history (`kcmdpre_of_hist`, `HistPre`); layer / FORS / digest still NOT.
2. PER-CAPTURE KEYGEN READS (`LKAgree`): top side DISCHARGED in round 5 ((a)-(d): `cap_phase`, `top_kdR`, `cap_read`,
   `top_cap_key`). `OtherKeys` (the dedicated side) DISCHARGED in round 6 (`ded_otherkeys`) for a dedicated
   configuration with the sequencer wiring `SeqOK` (an explicit hypothesis: the repository has no generated dedicated
   top with the same units, 15.12), under the hypothesis `KeyPair`: for paired captures, the same number of keygen port
   `done`s before the two sign starts and keygen's idle commands prefix-compatible up to them. The key generation of
   each capture is derived from its own sign start and keygen history (`g_cap_key`, `g_key_port`, `same_key`), NOT
   from the capture rank. LEFT: `KeyPair` itself (a statement about the two configurations' command histories, part of
   item 1) and `SeqOK` / `KDedWired` for the dedicated configuration (its definition). Round 7: `KeyPair` DERIVED from
   `SeqDOK` + `HistPre` + `SignPair` (`keypair_of_hist`: equal keygen port-`done` counts at corresponding sign starts,
   `kndone_at_sign`); `SeqOK`, `SeqDOK`, `KDedWired`, `LDedWired` PROVED for a concrete dedicated model
   (`ded_hyps`; abstract sponge with `SpongeOK`; not `SignerTopHW`). LEFT: `SignPair`, `HistPre`.
3. (DONE in round 4.)
4. `rdData` of the layer (the top's `CP_L` reads with `aR`): top side DISCHARGED in round 6 (`lay_copy`,
   `lay_copy_nocmd`, `lay_hold`, `cpl_use`, `cp_addr`, `cpl_byte`: the request at `u - 1` with the layer idle, the use
   at `u`; the `j`-th copied byte is the layer's signature memory at its completion at address `j`). LEFT: the
   dedicated configuration's copy phase (abstract; not stated). Round 7: length, end and range (`cp_stretch`, no wrap
   for `lenR >= 1`) and the whole copied sequence (`cpl_seq`) for the top; the dedicated side's copy is the obligation
   `CopySeq` (LEFT).
15.8 (FORS copy): top side DISCHARGED (`fors_copy_nocmd`, `fors_cmd`; round 6: `cpf_use`, `cp_addr`, `cpf_byte`: the
`j`-th copied byte is FORS's signature memory one cycle before the write at address `j`). LEFT: FORS's memory held over
the copy in the top (needs FORS's run contract for the explicit record `fI0`; `top_fors_runOK` is existential) and the
dedicated configuration's copy phase. Round 7: FORS's memory and `okR` held over the copy (`fors_hold`,
`cpf_byte_held`) and the whole sequence copied from FORS (`cpf_seq`, `nTR <> 0`) DONE for the top; the dedicated copy
(`CopySeq`) LEFT. 15.9 (keygen reads): top side DISCHARGED (`sign_key`, `top_rd_read`); for the
layer's captures the dedicated side's reads are now derived from `SeqOK` (`g_cap_read`); the dedicated `RD`-phase read
(`top_rd_read`'s analogue) is not stated. Liveness and `F` as before.

### 15.12 Round 6: the two-configuration connection (dedicated side of the keygen reads, localized commands, copy addresses)

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits, generators and Verilog unchanged;
`KeygenResult.lean`, `ForsResult.lean`, 15.8 / 15.9 not changed; no existing statement changed), all new, in
`IP/PQC/Proof/`: `CmdTrunc.lean`, `KeygenLoc.lean`, `ForsLoc.lean`, `DigestLoc.lean`, `SeqGen.lean`, `DedKeys.lean`,
`TopCopyView.lean`, `TopCopy.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every module
prints the axioms of its theorems. Build cost (measured, `MEM=24G memlimit lake build`, the module alone, dependencies
built): TopCopyView about 30 s, TopCopy 10 s, DedKeys 6 s, the others a few seconds each.

THE DEDICATED SIDE IS ABSTRACT. The repository has no generated dedicated (one sponge per client) signer top built from
the same units: `SignerTopHW.lean` uses the older units `keygenHW`, `digestHW`, `forsSignHW`, `htLayerHW` with private
sponges (not `keygenHWKept3PortMem` / `htLayerHWPortMem` / ...), and `SignerTopHWShared*.lean` all share one sponge. So
the dedicated configuration stays an abstract configuration with EXPLICIT WIRING HYPOTHESES (SeqGen.lean): a keygen run
`kx` (a dedicated keygen circuit `i1` on its own sponge, `KDedWired`), a layer run `x1` (on four sponges, `LDedWired`)
and a sequencer `W : SeqW` with `SeqOK W kx x1`: the state follows TopSeqView's `stNext` with keygen's `doneR` and the
layer's `done` / `fail`; `keyValidR` follows the generated line; command lets low outside `IDLE`, `doneLast` outside
`OUT`; a sign start has a valid key and no seed byte; keygen `start` = `KG_S`, `loadEn` = the seed load; layer `start` =
`L_S`; READ WIRING: outside `RD` keygen's read inputs are the layer's `kRdLevel` / `kRdIdx` / `kRdByte`; LATENCY: the
layer's `kRdData` at `t + 1` is keygen's `rdData` at `t` (`kdR`). `top_seqOK`: the generated top satisfies `SeqOK`
(from TopSeqView's kernel-`rfl` facts), so these hypotheses are exactly the shared top's wiring.

1. OtherKeys (reviewer item 1). For any `SeqOK` configuration (TopSeqInv's proofs restated for the abstract wiring):
   non-conflict `g_inv` (keygen busy only in `KG_W`, the layer only in `L_W`), `g_cap_phase` (at a capture, over
   `t - 3 .. t`: `L_W`, so not `RD`; keygen idle, no launch, no operation, no command), `g_cap_read` (the captured word
   is the kept memory at `t - 2` at the address formed at `t - 3`), `g_sign_back`, `g_kv_inv`, `g_kv_hist`,
   `g_sign_key`, `g_key_noload`, `g_key_hold` (for ANY key history `GKey`: no command from the completion `d` to the
   read, state held up to `nrm`), `g_cap_key` (the configuration's OWN kept word: `kWord` of its keygen at `d`), and
   `g_key_port` (`d = p + 3` for a keygen port `done` `p`, and the number of keygen port `done`s before the sign start
   is the number before `p` plus one; from `k_done_phase`, KeygenLoc: `doneR` at `d` means `FE` at `d - 1`, `FO_D` at
   `d - 2`, `FO_W` with the port's `done` at `d - 3`, since the kind in `FO_W` is the fold, a hash, `run_kind28`).
   Then (DedKeys) `same_key`: for the top's key history `TopKey x t2 s0 d` and the dedicated one `GKey W kx t1 s0' d'`,
   if the two keygens had the same number of port `done`s before `s0'` / `s0` and keygen's idle commands are
   prefix-compatible up to `s0'` / `s0` (`KCmdPre`), then `p'` / `p` are port `done`s of the same rank and
   `k_result_loc` (stretch 2) gives `nrm` equal at `d'` / `d`: the same key generation, kept banks and `bR`.
   `ded_otherkeys`: `OtherKeys x x1 D1 D2` from `SeqOK`, the dedicated keygen's contracts, the dedicated layer's `LInv2`
   and `KeyPair x W i1 x1 D1 D2` (for paired captures: the equal port-`done` counts before the two sign starts and
   `KCmdPre` up to them). The generation is NOT inferred from the capture rank: each capture's generation comes from its
   own sign start and keygen history; `KeyPair` only relates the two histories.
   `top_layer_chain_ded`, `top_layer_result_ded`: `top_layer_chain_seq` / `top_layer_result_seq` with `OtherKeys`
   discharged; hypotheses: sponge contracts, `LDedWired`, `KDedWired`, `SeqOK`, `LCmdPre` up to the completions,
   `KeyPair`.
2. Localized command prefix for keygen, FORS, digest (reviewer item 2). `KCmdPre` / `FCmdPre` / `DCmdPre x1 x2 B1 B2`:
   prefix-compatible only for lengths up to `B1` / `B2` (`B > d`; `d + 1` suffices). The all-lengths theorems are not
   re-proved: they are applied to the inputs TRUNCATED at the bounds (`ktr` / `ftr` / `dtr`: no command and no response
   from the bound on). CmdTrunc: the run of the truncated input equals the original up to the bound (`run_congr`), the
   run contract survives (a window ending at or after the bound has no `done`; one before it is the original window,
   `clientOK_congr`), and the truncated command list up to `T` is the original one up to `min T B` (`acc_trunc`,
   `pre_all`). `k_chain_loc`, `f_chain_loc`, `d_chain_loc`; `k_result_loc`, `k_idle_loc`, `f_result_loc`,
   `f_idle_loc` (the proofs of `k_result_core` / `k_idle_core` / `f_result_core` / `f_idle_core` with the localized
   chain), `top_digest_chain_loc`, `top_digest_result_loc`. A command that depends on the result (the next key
   generation, the next signature's FORS / digest command) is not compared.
3. CP_L / CP_F addresses (reviewer item 3). TopCopyView: a third widened view (`kphR`, `aR`, `rR`, `changed`, `wEn`,
   `wData`, the layer's load lets; slots 3 / 4; kernel `rfl`). TopCopy: a copy step takes four cycles (`kphR` 0..3, `aR`
   constant); the unit's read address is `aR` at every cycle, its `rdData` is the memory word at the address presented
   ONE CYCLE BEFORE, and the top writes at `kphR = 3`. `cp_use`: at a write cycle `u` the request cycle `u - 1` is in
   the same state with `kphR = 2` and the same `aR`. `cpf_use`: the byte written at `u` is FORS's signature memory AT
   `u - 1` at `aR(u)[11:0]` (gated by `okR` at `u`). `cpl_use`: the layer is idle at `u - 1` (`seq_inv`), its read port
   takes the external `rdAddr = aR(u)[10:0]`, and the byte is its signature memory at `u - 1` there (`l_rd_out`:
   `rdData = okR ? Dsig : 0`, kernel `rfl`). `cp_addr`: in a copy stretch entered from another state at `e + 1`, `m`
   cycles in, `kphR = m mod 4` and `aR = m / 4`: the `j`-th byte is written at offset `4 j + 3`, read at `4 j + 2`, at
   address `j`, whatever the timing before the entry. `lay_copy`, `lay_copy_nocmd` (the `CP_L` analogue of
   `fors_copy`): after the top sees the layer's `done` in `L_W` at `d` it is in `CP_L` until `LD_L` / `OUT`, and the
   layer gets no `start` / `loadEn` / `mLoadEn` from `d` through every copy read; `lay_hold`: the layer stays idle and
   keeps its signature memory and `okR`. `cpl_byte`: the `j`-th byte copied from the layer is its signature memory AT
   ITS COMPLETION `d` at address `j` (gated by `okR` at `d`); `cpf_byte`: the `j`-th byte copied from FORS is FORS's
   signature memory one cycle before the write at address `j`.

Main theorems (one line each):
- `run_congr`, `clientOK_congr`, `acc_trunc`, `pre_all` (CmdTrunc): truncation keeps the run, the contract, the cut list.
- `k_chain_loc` / `f_chain_loc` / `d_chain_loc`: the unit chain with commands compared only before the bounds.
- `k_result_loc`, `k_idle_loc`, `f_result_loc`, `f_idle_loc`, `top_digest_chain_loc`, `top_digest_result_loc`: the
  result / idle theorems with localized commands.
- `k_done_phase`: keygen's `done` pulse at `d` is three cycles after the fold's port `done`, busy and launch-free between.
- `top_seqOK`: the generated top satisfies the wiring hypotheses `SeqOK`.
- `g_inv`, `g_cap_phase`, `g_cap_read`, `g_cap_key`, `g_key_hold`, `g_key_port`: non-conflict, capture phase, captured
  word, own kept word, keygen held over a key history, keygen port history, for any `SeqOK` configuration.
- `same_key`: equal port-`done` counts before the paired sign starts + `KCmdPre` up to them -> keygen states equal up to
  `nrm` at the two last completions.
- `ded_otherkeys`: `OtherKeys` from `SeqOK` + `KeyPair`.
- `top_layer_chain_ded`, `top_layer_result_ded`: the top's layer against the dedicated configuration, `OtherKeys` discharged.
- `cp_use`, `cpf_use`, `cpl_use`: request at `u - 1`, use at `u`, the byte = the unit's memory at `u - 1` at `aR(u)`.
- `cp_addr`: `kphR = m mod 4`, `aR = m / 4` in a copy stretch.
- `lay_copy`, `lay_copy_nocmd`, `lay_hold`: the `CP_L` stretch, no layer command, the layer held.
- `cpl_byte`, `cpf_byte`: the `j`-th copied byte at address `j`.

Axioms (`#print axioms`, recorded by the build): every theorem above and the view facts: `[propext, Classical.choice,
Quot.sound]` (`pre_all`: `[propext]`; `run_congr`, `clientOK_congr`, `acc_trunc`: `[propext, Quot.sound]`). No `sorryAx`,
no new axiom. The whole CI step (91 targets) was built in one `MEM=24G memlimit lake build ...`: exit 0.

Remaining (precisely):
- `KeyPair`: that the two configurations had the same number of keygen port `done`s before the paired sign starts and
  presented prefix-compatible keygen commands up to them (part of item 1, a statement about the two command histories).
- The same idle commands for the layer (`LCmdPre`), keygen, FORS, digest (`KCmdPre`, `FCmdPre`, `DCmdPre` at the
  bounds): the comparison of the two sequencers' commands (two tops / the dedicated environment).
- The dedicated configuration's definition: `SeqOK`, `KDedWired`, `LDedWired` are hypotheses (no generated dedicated top).
- `CP_F`: FORS's memory held over the copy in the top (needs `top_fors_runOK` for the explicit record `fI0`); both
  copies: the dedicated configuration's copy phase (that its `j`-th copied byte is read at address `j`), not stated.
- The dedicated `RD`-phase keygen read (`top_rd_read`'s analogue), not stated. Liveness; Keccak/SHAKE (`F`).

### 15.13 Round 7: the accepted command history, a concrete dedicated model, FORS's hold over `CP_F`, copy length

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`; circuits, generators and Verilog unchanged;
`KeygenResult.lean`, `ForsResult.lean`, 15.8 / 15.9 not changed; no existing statement changed), all new, in
`IP/PQC/Proof/`: `KeygenSync.lean`, `TopHistView.lean`, `CmdHist.lean`, `ForsHold.lean`, `CopyLen.lean`,
`DedModel.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every module prints the axioms of
its theorems. Build cost (measured, `MEM=24G memlimit lake build`, the module alone, dependencies built): TopHistView
about 20 s (kernel `rfl` view facts), the others a few seconds each.

1. `KeyPair` FROM A COMMON ACCEPTED COMMAND HISTORY (reviewer item 1).
   - KeygenSync: `kndone_sync` — two keygen runs with the run contract and prefix-compatible idle commands, IDLE at
     `s1` / `s2` with EQUAL accepted command lists (`kcmds`), have had the same number of port `done`s;
     `kndone_sync_loc` with the commands compared only up to bounds `B >= s` (truncation, CmdTrunc). Proof: the boundary
     relation `KRel` of `k_chain` after the matched `done`s (`krel_after`); `kstall`: from related boundaries a run that
     gets no further `done` up to an idle cycle never launches a hash (a launch opens a window that is not idle before
     its `done`, `win_wait`), so the other run steps in lockstep and cannot get a `done` either, unless it accepts a
     command the first never accepted (excluded by the equal lists).
   - TopHistView: a fourth widened view (`lenR`, `bkR`, `hR`, `nTR`, `isF_W`, `isL_W`, `cpEnd`, `fLen`, `lLen`, `cmdKg`;
     kernel `rfl`): `bkR <~ cmdKg ? bIn : bkR`, `lenR <~ (F_W & fors.done) ? fLen : (L_W & lay.done) ? lLen : lenR`,
     `cpEnd = (CP_F | CP_L) & kph3 & (aR + 1 == lenR)`, `fLen = fLenV nTR`, `lLen = lLenV lyR hR`.
   - CmdHist: `hist W D T`, THE COMMANDS THE SEQUENCER ACCEPTED (at `IDLE`) before `T` with their external data
     (`cmdClr`; the seed load `idle && loadEn` with its byte; `cmdKg` with its `bIn`; `cmdSignOk`; `cmdSignNo`;
     `cmdKgNo`); `SeqDOK` the data wiring (keygen's `loadData` is the external byte, `bIn` is `bkR`, `bkR`'s line,
     `cmdKg` excludes `cmdClr` and the seed load), proved for the generated top (`top_seqDOK`). `kh_eq`: keygen's idle
     commands are the keygen part of the history up to the one start in flight (`cmdKg` at `T - 1` is keygen's `start`
     at `T`). `kcmdpre_of_hist`: `HistPre` (histories prefix-compatible up to `B1` / `B2`) gives `KCmdPre` up to `B1` /
     `B2`. `hist_eq_at_sign`: at two sign starts below the bounds with the same number of earlier accepted sign commands
     (`nsign`) the two histories are EQUAL; `kcmds_at_sign`, `kndone_at_sign` (keygen idle at a sign start,
     `kndone_sync_loc`). `keypair_of_hist`: `KeyPair` from `HistPre` and `SignPair` (the paired captures belong to sign
     starts of the same rank). `top_layer_chain_hist`, `top_layer_result_hist`: the top's layer against the dedicated
     configuration with `KeyPair` replaced by `SeqDOK` + `HistPre` + `SignPair`.
   - NOT derived: `SignPair` (which signature a capture belongs to: the layer's number of captures per signature is
     not fixed here); `LCmdPre` / `FCmdPre` / `DCmdPre` (the layer's, FORS's and the digest's command data come from
     the sign's data path: message memory, digest and FORS results; not cheap).
2. A CONCRETE DEDICATED CONFIGURATION (reviewer item 2). DedModel: one closed-loop value-level state machine `dStep`:
   the sequencer registers that drive keygen and the layer (`stR` by the same `stNext`, the command lets of
   `sq_comb`, `keyValidR`, `seedCntR`, `bkR`, `kdR` by the generated lines), keygen's state stepped by `kP`, the
   layer's by `lP` (the step functions linked by kernel `rfl` to `keygenHWKept3PortMem` / `htLayerHWPortMem`), and FIVE
   INSTANCES OF ONE SPONGE DEFINITION `sp : Sponge σ` (a Moore machine; keygen, encoder, sign unit, public-key unit,
   node hash), each with its own state and rising-edge register. Free inputs (`DIn`): the top's command inputs and what
   is not modelled (digest, FORS, copy and output phases as the sequencer's `sweepEnd` / `stEnd` / `dig.found` /
   `dig.fail` / `fors.done` / `cpEnd` / `lyR == 2` / `doneLast` condition, keygen's `RD` address, the layer's data
   inputs). For ANY inputs, sponge definition and `F`: `ded_seqOK` (`SeqOK`), `ded_seqDOK` (`SeqDOK`), `ded_kwired`
   (`KDedWired`), `ded_lwired` (`LDedWired`), `ded_svcOK` (with `SpongeOK sp F`: every request stream gives a `Svc`
   with `Svc.OK` and `SvcOrdered`, the five sponges satisfy them with the same `F`), `ded_hyps` (all dedicated-side
   hypotheses, with the layer's `LInv2`), `top_layer_chain_model` (the top's layer against the model; left: shared
   sponge contracts, `SpongeOK`, `LCmdPre`, matched completions, `HistPre`, `SignPair`). `deadSponge_ok`: `SpongeOK` is
   not contradictory (a sponge that never answers satisfies it; NO live sponge satisfying `SpongeOK` is built).
   THE MODEL IS NOT `SignerTopHW` (other units, private sponges) AND NOT A GENERATED CIRCUIT; no equivalence with any
   Verilog or with `SignerTopHW` is claimed.
3. `CP_F`: FORS's MEMORY AND `okR` HELD (reviewer item 3). ForsHold: `top_fors_runOK_of` (the proof of
   `top_fors_runOK` for any record with the port facts), `top_fors_runOK_fI0` (for the explicit record `fI0`),
   `fors_hold` (after the top sees FORS's `done` in `F_W` at `d`, until `LD_L`: FORS idle, `Msig` and `okR` those at
   `d`; idle hold with no command), `cpf_byte_held` (the `j`-th byte copied from FORS in the `CP_F` stretch after this
   completion is `Msig` AT `d` at address `j`, gated by `okR` AT `d`).
4. LENGTH, END AND RANGE OF THE COPY (reviewer item 4). CopyLen, for the top: `lenR_fors` / `lenR_lay` (`lenR` at the
   cycle after the unit's `done`: `fLenV nTR` = 220 per tree, `lLenV lyR hR` = 804 .. 904 or 1204), `lenR_hold` (held
   outside `F_W` / `L_W`), `cpEnd_at` (inside a stretch: `m % 4 = 3 && m / 4 + 1 == lenR`), `cp_stretch` (with `lenR =
   L >= 1` at the entry the stretch lasts exactly `4 L` cycles, `cpEnd` high only at offset `4 L - 1`, the top leaves at
   `4 L`, the addresses are `0 .. L - 1 < 4096`: no wrap-around), `cp_wlist` (the bytes written over the stretch are
   those at offsets `4 j + 3`), `cpl_seq` / `cpf_seq` (THE WHOLE COPIED SEQUENCE: the unit's signature memory at its
   completion at `0 .. L - 1`, gated by `okR` at the completion). `fLenV_zero`: `fLenV n = 0` iff `nTR = 0`; then
   `cpEnd` needs `aR + 1 = 0`, i.e. 4096 bytes with `aR` wrapping (`cpf_seq` assumes `nTR <> 0`); `lLenV_ge`: the
   layer's length is at least 804. `CopySeq` states the copy result for any configuration's copy signals: the
   CONNECTION OBLIGATION for the dedicated configuration's copy phase (`top_copyseq_lay`, `top_copyseq_fors`: the top
   satisfies it; `copyseq_eq`: two configurations with the same length, memory and `okR` write the same byte list).

Main theorems (one line each):
- `kndone_sync`, `kndone_sync_loc`: equal accepted keygen commands at idle cycles -> equal keygen port-`done` counts.
- `kh_eq`: keygen's idle commands = keygen part of the accepted history (+ the start in flight).
- `kcmdpre_of_hist`: `HistPre` -> `KCmdPre`.
- `hist_eq_at_sign`, `kndone_at_sign`: equal histories and equal keygen port-`done` counts at corresponding sign starts.
- `top_seqDOK`: the generated top satisfies the data wiring.
- `keypair_of_hist`: `KeyPair` from `SeqDOK` + `HistPre` + `SignPair`.
- `top_layer_chain_hist`, `top_layer_result_hist`: the top's layer vs the dedicated configuration, `KeyPair` replaced.
- `ded_seqOK`, `ded_seqDOK`, `ded_kwired`, `ded_lwired`, `ded_svcOK`, `ded_hyps`: the concrete model satisfies the
  dedicated-side hypotheses; `top_layer_chain_model`: the top's layer vs the model; `deadSponge_ok`: `SpongeOK` consistent.
- `top_fors_runOK_of`, `top_fors_runOK_fI0`: FORS's run contract for an explicit record.
- `fors_hold`, `cpf_byte_held`: FORS's memory and `okR` held over the copy; the byte from FORS's result.
- `lenR_fors`, `lenR_lay`, `lenR_hold`, `cpEnd_at`, `cp_stretch`, `cp_wlist`: copy length, end and range (no wrap).
- `cpl_seq`, `cpf_seq`, `top_copyseq_lay`, `top_copyseq_fors`, `copyseq_eq`: the whole copied sequence.

Axioms (`#print axioms`, recorded by the build): every theorem above and the view facts: `[propext, Classical.choice,
Quot.sound]` (`hist_eq_at_sign`: `[propext, Quot.sound]`; `deadSponge_ok`: `[propext]`; `copyseq_eq`: none). No
`sorryAx`, no new axiom. The whole CI step (97 targets) was built in one `MEM=24G memlimit lake build ...`: exit 0.

Remaining (precisely):
- `SignPair`: that paired (same-rank) captures belong to sign starts with the same number of earlier accepted sign
  commands.
- `HistPre`: that the two configurations accept prefix-compatible command histories (a statement about the
  environment driving both; for the model it is a condition on its free inputs `ext`).
- `LCmdPre` (the layer's idle commands), `FCmdPre`, `DCmdPre`: the comparison of those commands across the two
  configurations (their data come from the sign's data path).
- The dedicated copy phase: `CopySeq` for the dedicated configuration (the model leaves the copy phases free).
- A live sponge definition satisfying `SpongeOK` (only the consistency example `deadSponge`); the digest / FORS side
  of the model (free inputs); the dedicated `RD`-phase read. Liveness; Keccak/SHAKE (`F`).

### 15.14 Round 8: a responding sponge and a concrete run, `SignPair` from an extended history, the profile's copy lengths

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; `KeygenResult.lean`, `ForsResult.lean`, 15.8 / 15.9 not changed; no existing statement changed), all
new, in `IP/PQC/Proof/`: `DedLive.lean`, `SignHist.lean`, `CopyProfile.lean`. CI: the step "Build PQC shared-sponge
arbiter proofs ..." builds them; every module prints the axioms of its theorems. Build cost (measured, `MEM=24G memlimit
lake env lean`, dependencies built): DedLive about 15 s (the kernel evaluations of the run take a few seconds each),
SignHist about 3 s, CopyProfile about 6 s.

1. A RESPONDING SPONGE AND A CONCRETE RUN (reviewer item 1, priority). DedLive:
   - `liveSponge F` (a Moore machine over `LPh`: idle / absorbing with the latched `ds`, `len` and the pairs taken /
     squeezing with the bytes still to emit): idle until an accepted `start`; then `inReady` is high and every offered
     pair is taken until the pair flagged last; then the bytes `F ds len ins` are emitted one per cycle, `done` with
     the last; then idle. If `F` returns no byte it stays busy without answering (`done` must come with a byte).
     `liveSponge_ok`: FOR EVERY `F`, `SpongeOK dom (liveSponge F) F` (`Svc.OK` and `SvcOrdered` on every request
     stream). Proof: the window invariant `win` (n cycles after a start accepted while idle, with no `done` before,
     the sponge is absorbing with the pairs taken so far, nothing emitted and no last pair taken, or squeezing with
     emitted ++ to-emit = `F ds len` of the pairs taken and a last pair taken), then each clause.
     `ded_hyps_live`, `top_layer_chain_live`: `ded_hyps` / `top_layer_chain_model` with `SpongeOK` discharged.
   - The concrete run (`F0`: `len` bytes `0xA5`; inputs `ext0`: sweep end at 0, seed bytes 1 .. 32 at cycles 1 .. 32,
     keygen start at 33; nothing else), every fact by kernel evaluation (`decide +kernel`): `run_seq` (`IDLE` with a
     full seed and the keygen command at 33, `KG_S` at 34, `KG_W` at 35); `run_req` (keygen's request edge reaches its
     sponge at 37, none before, the sponge idle at 37 and busy at 38: issued and accepted); `run_acc` (pairs accepted
     at every cycle 38 .. 110 without the last flag, the pair flagged last at 111: 74 pairs); `run_done` (the first
     `done` after 37 is at 163, with a byte; bytes at 112 .. 163, 52 = the request's `len`); `run_kdone` (keygen sees
     the `done` and the byte on its port at 163); `run_kstep` (keygen's state 2 at 163, 3 at 164: it leaves its first
     wait state); `run_window` (the request is a `ClientOK` window 37 .. 163 of keygen's dedicated port, from
     `liveSponge_ok` and the evaluated facts via `svc_clientOK`).
   - NOT shown: a LAYER request / `done` (`top_layer_chain_model`'s `hd1`). The layer starts in `L_S`, reached only
     through an accepted sign command, which needs `keyValidR`, i.e. a whole key generation (thousands of hashes;
     beyond kernel evaluation in CI). No general liveness.
2. `SignPair` FROM AN EXTENDED HISTORY (reviewer item 2). SignHist: `xhist W D G lx T`, the events before `T` (a cycle
   contributes one `XEv` when something happens): the accepted command with its data (`cmdAt`); a message byte load
   with its byte; at an accepted sign command (`cmdSignOk` or `cmdSignNo`) the settings the top latches at `cmdSign`
   (`bDig`, `hIn`, `nTIn`, `attemptCap`; `SgD`, for the top `topG`); the layer's idle command as it reads it (`lxn`:
   start, loads, layer, tree, leaf, height, attempt cap); a change of the sequencer's state (from, to) — every branch,
   including the digest's fail (`8 -> 19`), the layer's fail (`16 -> 19`), the loop to the next layer (`17 -> 14`), the
   reject / abort / reset paths; a layer capture. `XHistPre`: the two extended histories are prefix-compatible up to
   the bounds. Derived: `hist_of_xhist`, `histpre_of_xhist` (`HistPre`); `lcmds_of_xhist`, `lcmdpre_of_xhist` (the
   layer's command agreement `LCmdPre`); `ncap_xhist` (capture events = `lncap`); `nsign_key` (for a key history
   `GKey` of `u`, the accepted sign commands up to `u` are those before `s0` plus one: no command is accepted in the
   sign states); `eq_of_pre_last'`; `signpair_of_xhist` (paired captures close two prefix-compatible histories with
   the same number of earlier captures, so the histories are EQUAL up to them, so are the accepted-sign counts, so the
   sign starts have the same rank; sign commands without a capture — digest fail, layer fail, rejected sign — are
   counted as well). `top_layer_chain_xhist`, `top_layer_result_xhist`: the top's layer against the dedicated
   configuration with `LCmdPre` + `HistPre` + `SignPair` replaced by `XHistPre` alone; `top_layer_chain_xlive`: the
   same for the concrete model on the live sponge (left: the shared sponge's contracts, the matched completions,
   `XHistPre`; the model's sign inputs `G` are free since it does not model the message path).
3. THE PROFILE'S COPY LENGTHS (reviewer item 3). CopyProfile: `lLenV_le` / `lLenV_lt2048` (the layer's length is at
   most 1204 < 2048), `ext11` and `cpl_seq_ext` (the layer's 11-bit read address of the `j`-th byte is `j`);
   `nt_regs`, `nt_next` (kernel `rfl`: `nTR` is state slot 19, `nTR <~ cmdSign ? nTIn : nTR`), `nTR_step`;
   `nTR_profile`: with the profile's tied `nTIn = 17`, `nTR = 17` at every cycle in `F_W`, in particular at FORS's
   `done` (`F_W` is reached only after an accepted sign command, `sign_back`, where `nTR` takes `nTIn`); `cpf_seq_profile`:
   `cpf_seq` with `nTR <> 0` discharged: a `4 * 3740`-cycle stretch writing FORS's signature memory at its completion at
   addresses `0 .. 3739` (< 4096). OUTSIDE THE POSITIVE-LENGTH THEOREM: `nTR = 0` (`nTIn = 0` at the sign command, not
   the profile): `lenR_fors_zero` (the copy length is 0; `cp_stretch` / `cpf_seq` do not apply; the circuit's behaviour
   there, `cpEnd` needing `aR + 1 = 0`, is not analysed; circuits unchanged).
4. Dedicated-side `CopySeq` and the dedicated `RD`-phase read: still open (the model leaves the copy phases and the
   `RD` address as free inputs, so they are not cheap via DedModel).

Main theorems (one line each):
- `liveSponge_ok`: the live sponge satisfies `SpongeOK` (`Svc.OK` + `SvcOrdered`) for every `F`.
- `ded_hyps_live`, `top_layer_chain_live`: the model's dedicated-side hypotheses and the top's layer vs the model, live sponge.
- `run_seq`, `run_req`, `run_acc`, `run_done`, `run_kdone`, `run_kstep`: a keygen request issued (37), accepted, absorbed
  (38 .. 111), completed (163), by kernel evaluation.
- `run_window`: that request is a `ClientOK` window 37 .. 163.
- `histpre_of_xhist`, `lcmdpre_of_xhist`: `XHistPre` gives `HistPre` and `LCmdPre`.
- `nsign_key`: the key's sign start is the last accepted sign command before the capture.
- `signpair_of_xhist`: `XHistPre` gives `SignPair`.
- `top_layer_chain_xhist`, `top_layer_result_xhist`, `top_layer_chain_xlive`: the top's layer vs the dedicated
  configuration / the live model from `XHistPre` alone.
- `lLenV_le`, `lLenV_lt2048`, `cpl_seq_ext`: layer copy length <= 1204 < 2048, address `j`.
- `nTR_step`, `nTR_profile`, `cpf_seq_profile`: `nTR = 17` at FORS's `done` for the profile; the 3740-byte FORS copy.
- `lenR_fors_zero`: `nTR = 0` gives copy length 0 (outside the positive-length theorem).

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`
(`filterMap_acc`, `eq_of_pre_last'`: `[propext, Quot.sound]`; `ext11`: `[propext]`). No `sorryAx`, no
`Lean.ofReduceBool` (no `native_decide`), no new axiom. The whole CI step (100 targets) was built in one
`MEM=24G memlimit lake build ...`: exit 0.

Remaining (precisely):
- `XHistPre`: that the two configurations accept prefix-compatible extended histories (a statement about the
  environment driving both and about their outcomes; for the model a condition on its free inputs `ext` and `G`).
- `FCmdPre`, `DCmdPre`: FORS's and the digest's command agreement (the abstract configuration has no FORS / digest).
- The dedicated copy phase (`CopySeq` for the dedicated configuration) and the dedicated `RD`-phase read.
- A layer request / `done` in a concrete run (needs a whole key generation first). Liveness; Keccak/SHAKE (`F`).

### 15.15 Round 9: the sequencer's history derived from external inputs, stage by stage

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; `KeygenResult.lean`, `ForsResult.lean`, 15.8 / 15.9 not changed; no existing statement changed), all
new, in `IP/PQC/Proof/`: `TopExtView.lean`, `ExtHist.lean`, `ExtChain.lean`. CI: the step "Build PQC shared-sponge
arbiter proofs ..." builds them; every module prints the axioms of its theorems. Build cost (measured, `MEM=24G
memlimit lake env lean`, dependencies built): TopExtView about 15 s (kernel `rfl` view facts), ExtHist about 50 s
(of which about 20 s are one kernel evaluation, `nidle_key`), ExtChain about 12 s.

Reviewer's point (round 8): `XHistPre` contained internal events (the layer's commands, the sequencer's branches, the
captures) and was assumed. This round derives the sequencer's part of that history from EXTERNAL inputs, stage by
stage, and states precisely what is still assumed at unit level.

1. EXTERNAL INPUTS AND THEIR WIRING. `EIn`: the top-level command inputs with their data (`clr`, `kgStart`,
   `signStart`, `loadEn` with the seed byte, `bIn`), the message load (`mLoadEn` with its byte) and the sign settings
   (`bDig`, `hIn`, `nTIn`, `attemptCap`) — no internal event. In the generated top every one of them is read only
   while the sequencer is `IDLE` (the command lets, the seed and message loads and the settings latched at `cmdSign`
   are gated by `idle`), so the external offer history `eoff W E T` is the list of the offers presented at the `IDLE`
   cycles before `T`, data masked by their own enables (`mask`, external fields only). The offers are taken at each
   configuration's own `IDLE` cycles: `EPre` says the environment presents the same sequence of offers to both
   whenever each is ready (the ready/valid handshake of the command interface; inputs presented outside `IDLE` are
   ignored by both circuits). `SeqE` is the wiring of the command lets (`cmdClr`, `cmdKg`, `cmdKgNo`, `cmdSignOk`,
   `cmdSignNo`, the seed load), the seed counter `seedCntR` (`seedFull` = 32 bytes) and the command data to `EIn`.
   `top_seqE` (ExtChain): the generated top satisfies it, from `sq_comb` and the new view TopExtView (`seedCntR` slot
   15, its register line, `seedFull = (seedCntR == 32)`, by kernel `rfl`); `ded_seqE`: the concrete dedicated model
   satisfies it with its own `DIn` fields as command inputs (`rfl`; the message load and settings, which the model
   does not consume, are carried as `MIn`). So the model's sequencer is driven by the external inputs, not free.
2. THE SEQUENCER'S HISTORY AS A RUN (ExtHist). `shist W D E T`: per cycle with an offer at `IDLE` or a state change,
   the event `SEv` = (the masked offer, the ACCEPTED command with its data — decided by `keyValidR` and `seedCntR` —,
   the transition (from, to)). `VStep` / `VRun`: an abstract sequencer over (`st`, `keyValidR`, `seedCntR`): at `IDLE`
   a step consumes the next offer (`idleEv` / `idleNext`: the generated command lets, `stNext` at `IDLE`
   (`stNext_idle`), the `keyValidR` and `seedCntR` lines); outside `IDLE` a step is a transition, to the ONE successor
   `fsucc` unless the state is a branch state `D_W` (8: found / fail), `L_W` (16: done / fail) or `CP_L` (17: last
   layer or not) (`stNext_nidle`, from `nidle_key`: a kernel evaluation of `stNext` over the 32 states and the eleven
   remaining inputs; `keyValidR` is set exactly at the `KG_W -> IDLE` transition). `sstep` / `shist_vrun`: for every
   configuration with `SeqOK` + `SeqE`, each event is one step and a cycle without an event leaves (`st`, `keyValidR`,
   `seedCntR`) unchanged, so `shist` is a run from the reset state. `step_det` / `vrun_compat`: two runs from the same
   state whose offer lists and outcome lists (`outOf`: the transitions out of branch states) are prefix-compatible are
   prefix-compatible — induction over the stages, one step per stage: at `IDLE` the same offer gives the same
   accepted command and the same next state; in a branch state the same outcome; elsewhere the one successor.
   `eoff_of_shist`, `bout_of_shist`, `hist_of_shist`: the offers, outcomes and accepted commands are the projections
   of the history. MAIN: `shist_pre`: `EPre` (external offers) + `BPre` (branch outcomes) up to the bounds give
   `SHistPre` — the keygen phase, the sign starts, the digest / FORS / copy / layer phases, retries and failures;
   `histpre_of_ext`: `HistPre` of CmdHist follows (so `KeyPair` up to `SignPair`, 15.13).
3. STAGE ORDER (the reviewer's item 3). The history up to `T` uses only the outcomes before `T` (`bout W T`, cycles
   `< T`). For a layer run with its last port completion `d` and first idle cycle `e` of the layer:
   - `l16_hold`: while the layer is busy the sequencer stays in `L_W`, up to and including `e` (the layer's `done` /
     `fail` registers are high only when it is idle: `LInv2.lD`, `l_fail_run`); so the history up to `e` does NOT
     contain the run's outcome;
   - `top_layer_result_ext` (the result theorem, history up to `e1` / `e2 = d2 + (e1 - d1)` only) gives the same
     `lOutR`, so the same `done` / `fail`;
   - `layer_outcome_ext`: hence the SAME TRANSITION out of `L_W` (`l16_out`: `st (e + 1) = out16 done fail`), with
     the explicit statement that both sequencers are in `L_W` over `d1 + 1 .. e1` / `d2 + 1 .. e2`;
   - `stage_append`: equal histories before a non-`IDLE` cycle and the same next state give equal histories after it.
   Not closed: the induction over ALL runs (it needs, at each run, the two histories EQUAL at the run's start, i.e.
   the run index aligned — the same information as `RunPair` below).
4. `SignPair` WITHOUT THE CAPTURE HISTORY. `nsign_of_run` (generic): two configurations in `L_W` at `t1` / `t2` below
   the bounds, with `SHistPre` and the same number of layer runs started (`nrun`: `L_S -> L_W` transitions), whose key
   histories start at `s1` / `s2`, had the same number of accepted sign commands at `s1` / `s2` (`enter16`: the last
   entry into `L_W`; the histories closed by that entry are equal, `eq_of_pre_last'`; no command is accepted in the
   sign states). `signpair_of_ext`: `SignPair` from `SHistPre` + `RunPair` (paired captures lie in layer runs with the
   same index). `top_layer_chain_ext` / `top_layer_result_ext`: `top_layer_chain_hist` / `top_layer_result_hist` with
   `HistPre` + `SignPair` replaced by `EPre` + `BPre` + `RunPair` (+ `SeqE` on the dedicated side);
   `top_layer_chain_elive`: the same for the concrete model on the live sponge, driven by its external inputs
   (`ext`, `g`).

Main theorems (one line each):
- `ev_regs`, `ev_next`, `ev_init`, `ev_comb`, `ev_same`, `ev_run`: the top's seed counter and `seedFull` (kernel `rfl`).
- `nidle_key`, `stNext_nidle`, `stNext_16_in`: outside `IDLE` and the branch states one successor; `L_W` only from `L_S`.
- `sstep`, `shist_vrun`: each configuration's sequencer history is a run of the abstract sequencer.
- `vrun_compat`: runs with prefix-compatible offers and branch outcomes are prefix-compatible.
- `shist_pre`: `EPre` + `BPre` -> `SHistPre` (the sequencer's internal history from external inputs).
- `histpre_of_ext`: `EPre` + `BPre` -> `HistPre`.
- `l16_hold`, `l16_out`, `stage_append`: the stage of a layer run (outcome not in the history before it; appended).
- `enter16`, `nsign_of_run`: the sign of a capture from the sequencer history and the run index.
- `top_seqE`, `ded_seqE`: the top and the model are driven by their external inputs.
- `signpair_of_ext`: `SHistPre` + `RunPair` -> `SignPair`.
- `top_layer_chain_ext`, `top_layer_result_ext`: the top's layer vs the dedicated configuration from external inputs.
- `layer_outcome_ext`: result before transition: same `done` / `fail`, same transition out of `L_W`.
- `top_layer_chain_elive`: the top's layer vs the live model driven by its external inputs.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool` (`nidle_key` is `decide +kernel`, checked by the kernel, not `native_decide`), no new
axiom.

DISCHARGED this round: `HistPre` (from `EPre` + `BPre`); `SignPair` (from `EPre` + `BPre` + `RunPair`); the model's
command inputs tied to the external inputs (`ded_seqE`); the per-run layer outcome (`layer_outcome_ext`).

ASSUMED, at unit level (precisely):
- `BPre`: the k-th branch outcomes agree, where the outcomes are: the digest's found / fail at `D_W` (the model leaves
  the digest free: `dig.found` / `dig.fail` are `DIn` fields), the layer's done / fail at `L_W` (derived per run by
  `layer_outcome_ext`; the induction over all runs not closed), the last-layer flag at a layer copy's end at `CP_L`
  (`lyR == 2` in the top, the free `ly2` in the model). Only outcomes BEFORE the bound enter.
- `RunPair`: paired captures lie in layer runs with the same index (the layer's captures per run; derivable from the
  layer chain run by run together with the run-index alignment above, not done).
- `LCmdPre`: the layer's command data (loads, layer, tree, leaf, height, attempt cap) — from the message / digest /
  FORS data path in the top, free inputs of the model (only its `start` is the sequencer's).
Still open: `FCmdPre`, `DCmdPre`; the dedicated copy phase (`CopySeq`) and `RD` read (the model leaves them free); a
layer request in a concrete run; liveness; Keccak/SHAKE (`F`).

### 15.16 Round 10: the run index of a capture aligned, `RunPair` discharged

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; `KeygenResult.lean`, `ForsResult.lean`, 15.8 / 15.9 not changed; no existing statement changed), new:
`IP/PQC/Proof/RunAlign.lean`; doc comments only (no statement) in `ExtChain.lean` (`dE`) and `ExtHist.lean` (`EPre`).
CI: the step "Build PQC shared-sponge arbiter proofs ..." builds it; every main theorem prints its axioms. Build cost
(measured, `MEM=24G memlimit lake env lean`, dependencies built): RunAlign about 4 s.

Reviewer's point (round 9): `shist_pre` gives only prefix compatibility, `stage_append` needs equality; an induction
over the layer runs is needed which carries, at the run boundaries, the equality of the sequencer histories, the run
count `nrun`, the cumulative capture count and the port completion count `lnd`, so that `RunPair` (paired captures lie
in layer runs with the same index) can be derived run by run. This round derives `RunPair`; the induction is over the
CAPTURES (over cycles, not over runs), and the run index is read off the layer's own accepted command list.

1. LOCKSTEP UP TO A CAPTURE (generic in two layer runs). `lnextC`: from related boundaries (`LRel`: `LSim`, no port
   requesting, equal observations `lobs`, equal capture count) to captures `d1` / `d2` with the same capture count
   (and `LKAgree` before them), the two runs are `LRel`-related AT the captures. Same case analysis as `lnext`, the
   stopping point being a capture: a launch at the current cycle opens a window that, since the target is a capture
   and not a wait state (`launch_nocap`: a launch with no later completion keeps the layer in that port's wait state),
   ends with a completion BEFORE the capture on both sides; `lnext` is applied up to these first completions
   (`first_true`) and the induction continues; launch-free steps outside `IDLE` are lockstep; at `IDLE` the commands
   are matched through `LCmdPre` exactly as in `lnext`. Every situation between two captures is covered: runs with
   zero captures, failed runs, completions without captures, idle phases with or without commands (the induction is
   over cycles, not over runs). `lcap_rel`: from reset.
2. THE RUN INDEX IS THE LAYER'S START COUNT. `nrun_lnst`: for a configuration with `SeqOK` (keygen quiet, layer
   `LInv2`), `nrun W D E T` (the `L_S -> L_W` transitions before `T`) = `lnst lx T`, the number of `start` commands
   among the layer's accepted idle commands before `T`: the layer's `start` input is `st == L_S` (`SeqOK.lst`), the
   layer is idle in `L_S` (`g_inv`), and `L_S` always steps to `L_W` (`nx15`).
3. THE INDUCTION. `capture_align`: for paired captures `t1 < D1` / `t2 < D2` (same rank `k`), by strong induction
   on `k`: `RunPair` for the captures before them (smaller rank: induction hypothesis) gives `SignPair` up to
   `t1` / `t2` (`signpair_of_ext`, with `SHistPre` from `EPre` + `BPre`), hence `KeyPair` (`keypair_of_hist`), hence
   `OtherKeys` (`ded_otherkeys`), hence `LKAgree` up to `t1` / `t2` (`top_lkagree`); `lcap_rel` then gives `LRel` at
   the pair. Carried / concluded at every pair: `LSim`, equal `lobs` (so equal completion tags, so equal union-of-4-ports
   completion count `lnd`; equal accepted layer commands), equal capture count, and equal `nrun` (equal command
   lists, so equal start counts, `nrun_lnst` on both sides). `runpair_ext`: `RunPair` from `LCmdPre` + `EPre` + `BPre`
   up to the bounds.
   What is used about the layer's commands: `LCmdPre` (prefix compatibility up to the bounds, a hypothesis as
   before; the layer's command DATA is still open); the EQUALITY of the command lists at the paired captures, hence
   of the start counts, is derived by the lockstep.
4. THE CHAIN / RESULT / OUTCOME WITHOUT `RunPair`. `top_layer_chain_ra` (`top_layer_chain_ext` minus `RunPair`),
   `top_layer_result_ra`, `layer_outcome_ra` (the same done / fail and the same transition out of `L_W`), and
   `top_layer_chain_elive_ra` (the live model). For the result / outcome forms `LCmdPre` is required up to the result
   cycles `e1` / `e2 = d2 + (e1 - d1)` instead of `d1 + 1` / `d2 + 1`: the captures in the stretch after the last
   completion are aligned by the same lockstep, which compares the commands up to them. (The layer is busy over the
   stretch, so no command is recorded there in either configuration, but the bound is taken as a hypothesis, not
   derived.)
5. EXPLICIT STATEMENTS (doc comments of `ExtChain.dE`, `ExtHist.EPre` and the RunAlign header). In `dE ext g` the
   message load and the sign settings come from the SEPARATE argument `g : MIn`, and the model's layer inputs
   `lxD sp ext` read ONLY `ext`: the model's layer commands are not connected to `g`, so the connection to a
   dedicated message / digest data path is NOT done. `EPre` is the prefix compatibility of the lists of the offers
   presented at each configuration's own `IDLE` cycles (not a cycle-by-cycle equality of the inputs).

Main theorems (one line each):
- `launch_nocap`: a launch without a later completion leaves no capture (wait state).
- `lnextC`, `lcap_rel`: two layer runs are `LRel`-related at paired captures (lockstep up to a capture).
- `nrun_lnst`: the sequencer's layer-run count = the layer's accepted `start` count.
- `capture_align`: at paired captures: `LRel`, equal `lnd`, equal `nrun` (induction over the captures).
- `runpair_ext`: `RunPair` from `LCmdPre` + `EPre` + `BPre`.
- `top_layer_chain_ra`, `top_layer_result_ra`, `layer_outcome_ra`, `top_layer_chain_elive_ra`: the 15.15 chain /
  result / outcome / live-model theorems without `RunPair`.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: `RunPair` (in the chain, result, outcome and live-model theorems).

NOT DONE (still open, precisely):
- The exact equality of the sequencer histories `shist` at every layer-run boundary (the reviewer's suggested
  invariant): not needed for `RunPair` along this route and not proved; with it, the layer's done / fail part of
  `BPre` (derived per run by `layer_outcome_ra`, but the run-by-run induction re-establishing equal histories after
  each appended transition is not done).
- `BPre` as a whole remains a hypothesis: the digest's found / fail at `D_W` (free in the model), the layer's done /
  fail at `L_W`, the last-layer flag at `CP_L` (`lyR == 2` in the top, free `ly2` in the model).
- `LCmdPre` (the layer's command data: loads, layer, tree, leaf, height, attempt cap).
- `FCmdPre`, `DCmdPre` (FORS's / the digest's command agreement).
- The dedicated copy phase (`CopySeq`) and the dedicated `RD` read.
- The connection of the model's layer to a dedicated message / digest data path (`dE`'s `g` is separate; `lxD`
  reads only `ext`).
- A concrete layer request / `done` (needs a whole key generation first). Liveness; Keccak/SHAKE (`F`).

### 15.17 Round 11: `LCmdPre` needed only up to the completions in the result / outcome forms

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing statement changed), new: `IP/PQC/Proof/LCmdExt.lean`. CI: the step "Build PQC
shared-sponge arbiter proofs ..." builds it; every theorem prints its axioms.

Reviewer's point (round 10): the capture-rank induction of 15.16 is accepted; the result / outcome forms required the
stronger `LCmdPre` up to the result cycles `e1` / `e2 = d2 + (e1 - d1)`. This round removes that by a corollary:
1. `top_layer_chain_ra` with `LCmdPre` up to `d1 + 1` / `d2 + 1` and `EPre` / `BPre` shrunk to `d1` / `d2` gives
   `lobs` equal at `d1 + 1` / `d2 + 1`, so (field `cm`) EQUAL accepted command lists `lcmds` there.
2. Dedicated side: `hfirst` (the layer is not `IDLE` over `[d1 + 1, e1)`) means no command is accepted there
   (`lcmd_nidle`), so `lcmds x1 T` is constant for `d1 + 1 <= T <= e1` (`lcmds_const`).
3. Shared side: a later prefix of `lcmds` extends an earlier one (`lcmds_mono`); the shared layer's non-`IDLE` stretch
   is not used. So every prefix of either side is comparable with the common list, hence pairwise comparable
   (`lcmdpre_extend`; the bound on the shared side is arbitrary). `lcmdpre_result`: `LCmdPre` up to `d1 + 1` /
   `d2 + 1` gives `LCmdPre` up to `e1` / `e2`.
4. `top_layer_result_ra'`, `layer_outcome_ra'`: `top_layer_result_ra` / `layer_outcome_ra` with `LCmdPre` only up to
   `d1 + 1` / `d2 + 1`. (`top_layer_chain_elive_ra` already took `LCmdPre` up to `d1 + 1` / `d2 + 1`.)

Main theorems (one line each):
- `lcmds_mono`, `lcmds_const`: the accepted command list grows by prefixes; it is constant while the layer is busy.
- `lcmdpre_extend`: equal lists at `a1` / `a2` + no `IDLE` cycle over `[a1, b1)` -> `LCmdPre` up to `b1` / any `b2`.
- `lcmdpre_result`: `LCmdPre` up to `d1 + 1` / `d2 + 1` -> up to `e1` / `d2 + (e1 - d1)` (via the chain).
- `top_layer_result_ra'`, `layer_outcome_ra'`: the result / outcome forms with `LCmdPre` up to `d1 + 1` / `d2 + 1`.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: the extra `LCmdPre` bound (`e1` / `e2` instead of `d1 + 1` / `d2 + 1`) in the result and
outcome forms. STILL OPEN (unchanged from 15.16): `BPre` as a whole, including its layer done / fail branch (derived
per run only); the exact equality of the sequencer histories `shist` at the layer-run boundaries; `LCmdPre` itself
(the layer's command data up to `d1 + 1` / `d2 + 1`); `FCmdPre`, `DCmdPre`; `CopySeq`, the dedicated `RD` read; the
connection of the model's layer to a dedicated message / digest data path; a concrete layer request; liveness; `F`.

### 15.18 Round 12: the sequencer histories equal at every layer-run boundary; `BPre` reduced to the digest and last-layer parts

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing statement changed), new, in `IP/PQC/Proof/`: `LayerRun.lean`, `BoutSplit.lean`,
`RunHist.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main theorem prints its
axioms. Build cost (measured, `MEM=24G memlimit lake env lean`, dependencies built): LayerRun about 5 s, BoutSplit
about 3 s, RunHist about 8 s.

Reviewer's point (round 11): the `LCmdPre` reduction is accepted; open are `BPre` and the exact equality of the
sequencer histories `shist` at the run boundaries. This round proves the equality by an induction over the layer
runs and discharges the layer's done / fail part of `BPre` (the branch at `L_W`, state 16) for all runs up to the
bounds.

1. `BPre` SPLIT BY BRANCH STATE (BoutSplit). `boutS s W T`: the transitions out of state `s` before `T`;
   `BPreS s`: their prefix compatibility up to the bounds; `BPre8` (`D_W`: the digest's found / fail), `BPre16`
   (`L_W`: the layer's done / fail), `BPre17` (`CP_L`: the last-layer flag). `step_det3` / `vrun_compat3`: the
   abstract sequencer is determined by its offers and, in each branch state, by the next outcome OF THAT STATE (the
   interleaving of the three kinds is fixed by the machine), so `shist_pre3`: `EPre` + `BPre8` + `BPre16` + `BPre17`
   give `SHistPre`. `bpre_of_shist`, `bpreS_of_bpre`, `bpre_iff`: with `EPre`, `BPre` is equivalent to the three
   parts. Counting facts (`boutS_last`, `boutS_nth`, `boutS_none`) and `bpreS_of_exits`: `BPreS s` follows from the
   equality of the outcome lists just after every pair of corresponding transitions (same index).
2. ONE LAYER RUN, START TO RESULT (LayerRun, generic in two layer runs with `LRunOK`).
   - The shape of a run, from the generated step (`ln_stR`): a started layer goes to `E_LD` (1), stays there or goes
     to `E_ST` (2) (`st_eld`); `E_ST` starts the encoder (`enc_start`) and goes to `E_W` (3); the encoder's `L`
     state launches its sponge request (`enc_launch`) while the layer stays in `E_W` (`l_stay_E`). So `run_dn`:
     every run that returns to `IDLE` contains a launch, hence (`launch_none`) a port completion before its first
     idle cycle. `st_to_idle` / `first_idle_out`: only `FE` (20) and `FAIL` (21) step into `IDLE`, so the first idle
     cycle after a busy one shows `done` or `fail`.
   - `l_run_out`: two runs started at `u1` / `u2` (idle, `start`) with equal completion counts `lnd` there, busy up
     to their first idle cycles `e1` / `e2` (within the bounds of `LCmdPre` / `LKAgree`), end with EQUAL register
     outputs `lOutR` (`done`, `fail`, `rdOk`, root, ...) and equal `lnd`. Proof (`l_run_half`): take each run's last
     completion; the side with the smaller completion index leads; the other side has a completion of that index
     INSIDE its run (the counts agree at the starts, a completion is never at an idle cycle); `l_chain_loc` relates
     the states after it; the leader's stretch to its idle cycle is launch-free (`launch_none`) and busy, so
     `l_lock` carries `LSim` along it; the follower is not idle earlier (`LSim` gives equal states, the leader is busy)
     and is idle at the end of the lockstep, so that is its first idle cycle; no completion on either side in the
     stretch. Failed runs and runs without captures are included (only completions are used).
3. THE RUNS IN THE SEQUENCER (RunHist, generic in a configuration with `SeqOK`).
   - `run_shape`: the run ending with the transition out of `L_W` at `c` has its entry `u < c` (`L_S -> L_W`) with
     the sequencer in `L_W` over `u + 1 .. c`; the layer is idle and takes `start` at `u`, is busy over
     `u + 1 .. c - 1` (an idle cycle inside would show `done` / `fail` and the sequencer would leave `L_W` there),
     and is idle at `c` (`exit_idle`).
   - `idle_gap`: from the previous transition out of `L_W` (or reset) to the next entry the layer stays idle (the
     sequencer passes `L_S` only on its way into `L_W`, and `L_S -> L_W` would need another exit before the entry),
     so there is no completion: `lnd` at the entry = `lnd` at the previous exit (0 for the first run).
   - `shist_hold`: the history is unchanged while waiting in `L_W`; `sev_nidle`: outside `IDLE` an event carries only
     its transition.
4. THE INDUCTION OVER THE RUNS (`runs_align`, dedicated configuration vs top; strong induction on the run index
   `k`). Hypotheses: the contracts / wiring, and `LCmdPre`, `EPre`, `BPre8`, `BPre17` up to `B1` / `B2`. At the `k`-th
   transitions out of `L_W` at `c1 < B1` / `c2 < B2`:
   - the outcome lists `boutS 16` before them are equal (induction hypothesis), so `BPre16` up to `c1` / `c2`
     (`bpreS_of_exits`), so `SHistPre` up to there (`shist_pre3`), so `BPre` (`bpre_of_shist`), so `LKAgree` up to
     there (`lka_ext`: `runpair_ext`, `signpair_of_ext`, `keypair_of_hist`, `ded_otherkeys`, `top_lkagree`);
   - `lnd` at the run entries `u1` / `u2` equal (`idle_gap` from the previous exits, whose `lnd` agree by the
     induction hypothesis, or from reset);
   - `l_run_out`: the same layer `done` / `fail` (all of `lOutR`) at `c1` / `c2` and equal `lnd` there;
   - so the same transition out of `L_W` (`l16_out`), appended: `boutS 16` equal just after the transitions.
   `bpre16_ext`: `BPre16` up to the bounds (all runs, any `k`). `bpre_ext`: `BPre` up to the bounds from `BPre8` +
   `BPre17` (+ `LCmdPre`, `EPre`).
5. THE HISTORIES AT THE RUN BOUNDARIES (`shist_runs`). For the `k`-th transitions out of `L_W` at `c1 < B1` /
   `c2 < B2` (any `k`; failed runs and runs with zero captures included) with entries `u1` / `u2`: the histories
   `shist` are EQUAL at the entries and just after them (`u + 1`), UNCHANGED while waiting in `L_W` (`u + 1 .. c`),
   EQUAL just before the exits (`c1` / `c2`), the layer's `done` / `fail` AGREE there, the transition out of `L_W` is
   the SAME, and the histories are EQUAL at the next boundary (`c1 + 1` / `c2 + 1`); `nrun` (at `c + 1`) and `lnd`
   (at `c`) agree. (Proof: `SHistPre` from `bpre_ext`; at `c + 1` both histories end with the exit event and contain
   `k + 1` exit events (`boutS_of_shist`), so the compatible histories are equal (`eq_of_pre_last'`); the earlier
   boundaries follow by cancelling the equal last events.)
6. THE CHAIN / OUTCOME / LIVE-MODEL THEOREMS WITH `BPre` REPLACED BY `BPre8` + `BPre17`: `top_layer_chain_b`,
   `layer_outcome_b` (via the primed `layer_outcome_ra'`; `LCmdPre` up to the result cycles, which `bpre_ext` needs
   there), `top_layer_chain_elive_b` (the concrete model on the live sponge).

Main theorems (one line each):
- `run_dn`: every layer run that returns to `IDLE` has a port completion.
- `first_idle_out`: the first idle cycle after a busy one shows `done` or `fail`.
- `l_run_out`: two runs with equal `lnd` at their starts end with equal `lOutR` and `lnd` at their first idle cycles.
- `shist_pre3`: `EPre` + `BPre8` + `BPre16` + `BPre17` -> `SHistPre`.
- `bpre_iff`: with `EPre`, `BPre` <-> `BPre8` /\ `BPre16` /\ `BPre17`.
- `bpreS_of_exits`: equal outcome lists after corresponding transitions -> `BPreS`.
- `run_shape`, `idle_gap`, `shist_hold`: a layer run in the sequencer; no completion between runs; history held in `L_W`.
- `lka_ext`: `LKAgree` up to the bounds from `LCmdPre` + `EPre` + `BPre`.
- `runs_align`: the induction over the runs (equal outcome lists, `lOutR`, `lnd` at corresponding exits).
- `bpre16_ext`: `BPre16` discharged; `bpre_ext`: `BPre` from `BPre8` + `BPre17`.
- `shist_runs`: equal histories at the entries, held in `L_W`, equal before / after the exits, same done / fail.
- `top_layer_chain_b`, `layer_outcome_b`, `top_layer_chain_elive_b`: chain / outcome / live model with `BPre8` + `BPre17`.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: the layer's done / fail part of `BPre` (`BPre16`) for all runs up to the bounds; the exact
equality of the sequencer histories at every layer-run boundary (entries, wait, exits, next boundary).

STILL ASSUMED / OPEN (precisely):
- `BPre8` (`BPreS 8#5`): the transitions out of `D_W` (digest found -> 9, fail -> 19) agree up to the bounds. The model
  leaves the digest free (`dig.found` / `dig.fail` are `DIn` fields).
- `BPre17` (`BPreS 17#5`): the transitions out of `CP_L` at a layer copy's end (last layer -> 18, otherwise -> 14) agree
  up to the bounds. In the top the flag is `lyR == 2` with `lyR <~ cmdSign ? 0 : (CP_L & cpEnd) ? lyR + 1 : lyR`
  (generated `SignerTopHWSharedAll`), i.e. the number, mod 4, of the copy ends at `CP_L` since the last accepted sign
  command; in the model it is the free `ly2`. What remains: a kernel-`rfl` view of the `lyR` register line (top side)
  and, for the model, `ly2` at every copy end at `CP_L` = (that count == 2); then `BPre17` follows from the history up
  to the copy end by the same induction pattern. Not done.
- `LCmdPre` (the layer's command data); `FCmdPre`, `DCmdPre`; the dedicated `CopySeq` and `RD` read; the dedicated
  message / digest data path (`dE`'s `g` separate, `lxD` reads only `ext`); a concrete layer request; liveness; `F`.

### 15.19 Round 13: the outcome form with the short `LCmdPre`; the last-layer flag (`BPre17`) discharged by a count

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing statement changed), new, in `IP/PQC/Proof/`: `LayerOutB.lean`, `TopLyView.lean`,
`LyCount.lean`, `Bpre17.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main
theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake env lean`, dependencies built): LayerOutB
about 3 s, TopLyView about 8 s (kernel `rfl` view facts), LyCount about 23 s, Bpre17 about 3 s.

Reviewer's points (round 12): both deviations of 15.18 accepted; `BPre16` is discharged under `BPre8` / `BPre17`,
`EPre`, `LCmdPre`. Two tasks: (1) shorten `LCmdPre` in `layer_outcome_b`; (2) remove `BPre17` without depending on
`bpre_ext` up to the same exit, by aligning the history before the current exit and comparing `lyR` through the
number of copy ends at `CP_L` since the sign start.

1. THE OUTCOME FORM WITH `LCmdPre` UP TO THE COMPLETIONS (LayerOutB). `lcmdpre_result_b`: `bpre_ext` at `d1 + 1` /
   `d2 + 1` (`LCmdPre` there; `EPre`, `BPre8`, `BPre17` shrunk from the result bounds) gives `BPre` there;
   `top_layer_chain_ra` (with `EPre` / `BPre` shrunk to `d1` / `d2`) gives equal observations, so (field `cm`) equal
   accepted command lists at `d1 + 1` / `d2 + 1`; the existing `lcmdpre_extend` with `hfirst` gives `LCmdPre` up to
   `e1` / `e2 = d2 + (e1 - d1)`. `layer_outcome_b'`: `layer_outcome_b` at the result bounds with that `LCmdPre`, so
   its hypothesis is `LCmdPre` up to `d1 + 1` / `d2 + 1` only. (`lcmdpre_result`, which needs the long `BPre`, is not
   used.)
2. A KERNEL-`rfl` VIEW OF THE `lyR` LINE (TopLyView, the sixth view, TopSeqView's `#cdo_widen_rl`, nothing copied):
   `lyR` is state slot 7; `lyR <~ cmdSign ? 0 : (isCP_L & cpEnd) ? lyR + 1 : lyR`; reset 0; `isCP_L` = (`stR` ==
   17); `stR`, `lyR`, `cpEnd`, `cmdSign` are the sequencer view's (`ly_regs`, `ly_next`, `ly_init`, `ly_comb`,
   `ly_same`, `ly_run`).
3. THE COUNT (LyCount, for ANY sequencer `W`). `sgn W t = cSOk || cSNo` (the generated `cmdSign`), `cpl W t = (st ==
   17 && cp)`, and `lyc W t`: the number of copy ends at `CP_L` since the last accepted sign command (0 at reset and
   just after a sign command). THE CONDITION ON A DEDICATED MODEL'S FLAG, stated precisely:
   `LyOK W := ∀ t, W.st t = 17 → W.cp t = true → W.ly2 t = decide (lyc W t % 4 = 2)`,
   i.e. at every copy end at `CP_L` the flag is "the count of copy ends at `CP_L` since the sign command == 2", read
   through the top's two-bit register (`lyc % 4 = 2` is exactly `lyR == 2`; within one sign the counts at the copy
   ends are 0, 1, 2 when the flag is so defined, so the `% 4` does not matter there, but that bound is not proved
   and not needed).
   - TOP SIDE (`lyR_top`): `lyR = BitVec.ofNat 2 (lyc (topW x) t)` at every cycle (induction on the `ly_run` line;
     `cmdSign = cmdSignOk || cmdSignNo` from `sq_comb`); `top_lyOK`: `LyOK (topW x)`.
   - THE COUNT IS A FUNCTION OF THE HISTORY (`lyc_hist`, any configuration with `SeqOK` + `SeqE`): `lyc W T = lyH
     (shist W D E T)` (`lyH`: reset at an accepted sign command event, plus one at a transition out of 17); a sign
     command is an accepted `IDLE` event (`sgn_idle`), a copy end at `CP_L` is exactly a transition out of 17
     (`cp17`, `cp17_iff`: in `CP_L`, `stNext` gives 18 with the flag, 14 without, 17 without `cp`).
   - EQUAL HISTORIES IN `CP_L` (`shist_eq17`): two configurations in `CP_L` at `c1` / `c2`, with compatible histories
     there and the same number of earlier transitions out of 17, have EQUAL histories at `c1` / `c2`: the abstract
     sequencer is deterministic in its end state (`vstep_det`, `vrun_det`, `vrun_split`), it is in `CP_L` after the
     shorter history, and any further event from `CP_L` is a transition out of 17 (`step17`), which would make the
     counts differ.
   - THE CLOSED MODEL: `clR sp ext` runs the dedicated model (DedModel) and the top's `lyR` line side by side, feeding
     back `ly2 = (counter == 2)`; `extC sp ext` is the model's input with that flag. `dR_extC`, `lyc_extC` (the
     counter is `BitVec.ofNat 2 (lyc (WD sp (extC sp ext)) t)`), `ded_lyOK`: `LyOK (WD sp (extC sp ext))` for ANY
     sponge definition and ANY `ext`. The model definition itself (DedModel) is unchanged; the closed model is the
     same model on a particular input stream.
4. `BPre17` DISCHARGED (Bpre17). `exits17` (strong induction on the index `k` of the transitions out of 17,
   dedicated configuration vs top): at the `k`-th transitions out of 17 at `c1 < B1` / `c2 < B2`, using only the
   EARLIER ones: equal outcome lists before them (induction hypothesis), so `BPre17` up to `c1` / `c2`
   (`bpreS_of_exits`); with `BPre8`, `bpre16_ext` AT `c1` / `c2` gives `BPre16` there, so compatible histories up to
   `c1` / `c2` (`shist_pre3`); both in `CP_L` with `k` earlier exits, so the histories just before the exits are
   EQUAL (`shist_eq17`); so equal counts (`lyc_hist`), so equal flags (`LyOK` on the dedicated side, `top_lyOK` on
   the top); both exits are copy ends (`out17_cp`), so the same transition (`cp17`); appended: equal outcome lists.
   `bpre_ext` is not applied up to the current exit. `bpre17_ext`: `BPre17` up to the bounds from `LCmdPre`, `EPre`,
   `BPre8` and `LyOK W`; `bpre_ext8`: `BPre` from `BPre8` (+ `LyOK W`, `LCmdPre`, `EPre`).
5. THE FORMS WITH `BPre8` ONLY: `top_layer_chain_b8` (chain), `layer_outcome_b8` (outcome, `LCmdPre` only up to
   `d1 + 1` / `d2 + 1`: `bpre17_ext` at the completions, `bpre_ext`, the chain, `lcmdpre_extend`, `bpre17_ext` at the
   result cycles, `layer_outcome_b`), `top_layer_chain_elive_b8` (the model on the live sponge, any input stream with
   `LyOK` of the model's sequencer), `top_layer_chain_eclosed` (the closed model `extC`: `LyOK` proved, so the only
   branch-outcome hypothesis is `BPre8`).

Main theorems (one line each):
- `lcmdpre_result_b`, `layer_outcome_b'`: `LCmdPre` up to `d1 + 1` / `d2 + 1` extends / suffices in the outcome form.
- `ly_run`: the top's `lyR` line (kernel `rfl` view: slot 7, reset 0, `cmdSign ? 0 : (CP_L & cpEnd) ? +1 : hold`).
- `lyR_top`, `top_lyOK`: the top's `lyR` is the count (mod 4) of copy ends at `CP_L` since the sign command.
- `lyc_hist`: the count is a function of the sequencer history.
- `shist_eq17`: compatible histories in `CP_L` with equal earlier exit counts are equal.
- `ded_lyOK`: the closed dedicated model's flag satisfies `LyOK`.
- `exits17`, `bpre17_ext`: `BPre17` discharged from `LCmdPre` + `EPre` + `BPre8` + `LyOK`.
- `bpre_ext8`: `BPre` from `BPre8` (+ `LyOK`).
- `top_layer_chain_b8`, `layer_outcome_b8`, `top_layer_chain_elive_b8`, `top_layer_chain_eclosed`: chain / outcome /
  live-model forms with `BPre8` only.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: the long `LCmdPre` bound in `layer_outcome_b` (now `d1 + 1` / `d2 + 1`); `BPre17` (the
last-layer flag), for any dedicated sequencer with `LyOK`, and outright for the closed model `extC`.

STILL ASSUMED / OPEN (precisely):
- `BPre8` (`BPreS 8#5`): the digest's found / fail at `D_W` agree up to the bounds (the model leaves the digest free).
- `LyOK W` for a dedicated sequencer other than the closed model (an explicit hypothesis of the generic forms;
  proved for the top and for `extC`).
- `LCmdPre` (the layer's command data up to `d1 + 1` / `d2 + 1`); `FCmdPre`, `DCmdPre`; the dedicated `CopySeq` and
  `RD` read (in the model `cp` and the RD address are still free inputs); the dedicated message / digest data path
  (`dE`'s `g` separate, `lxD` reads only `ext`); a concrete layer request; liveness; `F`.

### 15.20 Round 14: the digest's found / fail (`BPre8`) discharged; a closed model with its own digest unit

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; DedModel unchanged; no existing statement changed), new, in `IP/PQC/Proof/`: `TopDigView.lean`,
`DigRun.lean`, `TopDigRun.lean`, `Bpre8.lean`, `BpreD.lean`, `DigClosed.lean`. CI: the step "Build PQC shared-sponge
arbiter proofs ..." builds them; every main theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake
env lean`, dependencies built): TopDigView about 8 s (kernel `rfl` view facts), DigRun about 5 s, TopDigRun about
40 s (the run contract of the top's digest on its explicit record: the proof of `top_digest_runOK`, generic in the
record), Bpre8 about 4 s, BpreD about 3 s, DigClosed about 3 s.

Task (reviewer, round 13): remove `BPre8` as `BPre16` / `BPre17` were removed; connect the top's REAL digest outputs
and the model's `df` / `dfl` (the model condition or a closed model is required); derive `BPre8` using only the
history and `DCmdPre` BEFORE the current `D_W` exit; keep the `LCmdPre` used for the digest outcome from anticipating
the current digest result.

1. WHAT DECIDES THE STATE-8 BRANCH (TopDigView, TopDigRun, Bpre8). `stNext` at `D_W` (8): `dig.found` -> 9 (`LD_I`),
   else `dig.fail` -> 19 (`ERR`), else stay (`stNext8`, `st8`); `D_W` is entered only from `D_S` (7, any command
   lets: `stNext_8_in`), and 7 -> 8 unconditionally (`st7`). A seventh kernel-`rfl` view (TopDigView, TopSeqView's
   `#cdo_widen_rl`, nothing copied) shows which unit that is: `dig = digestHWPortMem isD_S isLD_D digByte bdR capR
   rdyD ovD shByte dnD` (`dg_unit`), `isD_S` = (`stR` == 7), `isLD_D` = (`stR` == 5) (`dg_comb`), the sequencer
   view's and the first view's `dig` are this instance (`dg_same`), its port is the arbiter's client 1 (`dg_port`).
   With the explicit record `iD x`: `top_dig_runOK` (the run contract, `dig_runOK_of` = the proof of
   `top_digest_runOK` for a given record), `top_df` (`(topW x).df` / `.dfl` are the `found` / `fail` registers of the
   digest state, `found_fn`: the outputs ARE the registers), `top_dstart` (`start` = `st == 7`).
   THE CONDITION on a sequencer `W` and a digest input stream `x`, stated precisely:
   `DigOK W x := (∀ t, (x t).start = (W.st t == 7)) ∧ (∀ t, W.df t = dFo (R x t)) ∧ (∀ t, W.dfl t = dFa (R x t))`,
   i.e. the digest is started exactly at `D_S` and the sequencer's `df` / `dfl` are the `found` / `fail` registers
   of the digest run on `x`; on the dedicated side `x` runs on its own sponge (`DedWired x SD`, `SD.OK`,
   `SvcOrdered SD`, `SD.F = F`; bundled as `DigCfg`). `top_digOK`: the top satisfies it.
2. ONE DIGEST RUN AND TWO RUNS (DigRun, generic in input streams with `RunOK`). Step facts from the generated step
   (`d_st0` .. `d_st7`, `fo_step` / `fa_step` by `rfl`): the digest becomes idle only from FE / FAIL
   (`d_busy_idle`); in every run `found` = `fail` = false while busy (`d_ff`: cleared by the accepted `start`, set by
   FE / FAIL on the way to idle). With `RunOK`: no request, launch or port `done` while idle (`d_idle_q`). A run
   `DRun x u e` (idle with `start` at `u`, busy over `u + 1 .. e - 1`, idle at `e`) contains a port `done`
   (`run_has_done`: OL / OW are left only through one), has a last one `d` (`last_done`), and is busy and launch-free
   over `d + 1 .. e - 1` (`after_last`: a launch opens a window that only a `done` closes). `d_run_out`: two runs with
   equal `ndone` at their starts and `DCmdPre` up to `B1 >= e1`, `B2 >= e2` end with the SAME STATE at `e1` / `e2`
   and equal `ndone` there (leader / follower by the rank of the last `done`, `ndone_hit`, `d_chain_loc`, `d_after`
   in lockstep; the argument of `top_digest_result_loc` for two arbitrary runs).
3. THE RUNS IN THE SEQUENCER AND THE INDUCTION (Bpre8, any `W` with `SeqOK`, `x` with `DigOK` + `RunOK`).
   `dig_inv`: outside `D_W` the digest is idle, in `D_W` it is busy or shows `found` / `fail`. `run8`: the run ending
   with the transition out of `D_W` at `c` is `DRun x u c` with `u` the entry (state 7); the sequencer leaves `D_W`
   at the digest's first idle cycle. `nd_entry`: from the previous transition out of `D_W` (or reset) to the entry
   the digest is idle, so `ndone` at the entry = `ndone` at the previous exit (0 for the first run).
   `exits8` (strong induction on the exit index `k`, two configurations), at the `k`-th transitions out of 8 at
   `c1 < B1` / `c2 < B2`, using only the EARLIER exits: the `ndone` at the entries agree (induction hypothesis at the
   previous exits, or 0); `d_run_out` with `DCmdPre` LOCALIZED TO `c1` / `c2` gives the same digest state at
   `c1` / `c2`, so the same `found` / `fail`, so (`DigOK`) the same `df` / `dfl`, so the same transition (`st8`);
   appended: equal outcome lists; and equal `ndone` at `c1` / `c2` for the next run. `bpre8_of`: `BPre8` up to the
   bounds; `bpre8_ext`: dedicated `W` with `DigOK W xD` (`xD` on its own sponge) vs the top, from
   `DCmdPre xD (inAt (iD x))` up to the bounds.
   ON THE BOUNDS AND THE ORDER: the proof of the `k`-th digest outcome uses the digest's commands only up to that
   exit (the loads at `LD_D` and the start at `D_S` of this and earlier signatures; the next signature's are not
   compared), the digest's own count `ndone` at the earlier exits, and nothing decided by the current result. It uses
   NO `LCmdPre`, NO `EPre`, NO sequencer history and no other branch outcome: the digest's result depends only on its
   idle commands and its own sponge's responses (`d_chain`), so the alignment needed before the current exit is the
   digest's (`ndone` at the entries, equal states at the results), not the sequencer's. (Deviation from the task's
   wording "align the histories": the sequencer histories are not needed for this branch; their equality just
   before a `D_W` exit would follow as for `CP_L` (`shist_eq17`) but is not stated.) So the layer's command data
   after the digest (which depend on its result) cannot enter the digest outcome; `LCmdPre` enters only the layer
   forms, at their own completions.
4. THE CLOSED MODEL (DigClosed). `cdR sp ext gD` runs the model (DedModel), the top's `lyR` line (as `extC`) and a
   dedicated digest unit `dPhi` on a sixth instance of the sponge definition `sp`, driven as in the top (`start` =
   `st == 7`, `loadEn` = `st == 5`; data `loadData` / `bIn` / `attemptCap` from a separate free stream `gD`, since
   the dedicated data path is not modelled), its port wired to its own sponge (request = rising edge of its `req`,
   `ds` / `len`, offered pair); the flag and the digest's `found` / `fail` are fed back (`extD`: the model's input
   with `ly2`, `df`, `dfl` replaced). PROVED for any `sp`, `ext`, `gD`: `ded_lyOK_D` (`LyOK`), `ded_digOK_D`
   (`DigOK (WD sp (extD ..)) (xDc ..)`), `ded_dwired_D` (`DedWired`), `ded_digCfg_D` (with `SpongeOK`). The model
   definition is unchanged; `extC` (15.19) replaced only `ly2`, `extD` replaces `ly2`, `df`, `dfl`.
5. THE FORMS WITH `BPre` FULLY REMOVED (BpreD, DigClosed): `bpre_ext_d` (`BPre` up to the bounds),
   `top_layer_chain_d` (chain), `layer_outcome_d` (outcome; `LCmdPre` up to `d1 + 1` / `d2 + 1`, `DCmdPre` up to the
   result cycles), `top_layer_chain_elive_d` (model on the live sponge, any input stream with `LyOK` and `DigOK` of a
   dedicated digest on its own sponge), `top_layer_chain_eclosed_d` (the closed model `extD` on the live sponge: only
   `EPre`, `LCmdPre` and `DCmdPre` remain; no outcome hypothesis and no model condition).

Main theorems (one line each):
- `dg_unit`, `dg_comb`, `dg_same`, `dg_port`: the digest the sequencer reads (kernel `rfl`: start `st == 7`, port 1).
- `top_dig_runOK`, `top_df`, `top_dstart`: the top's digest on `iD x`: run contract, `df` / `dfl` = its registers.
- `d_busy_idle`, `d_ff`, `found_fn`: the digest becomes idle only from FE / FAIL; `found` / `fail` clear while busy.
- `run_has_done`, `last_done`, `after_last`: one digest run (a `done`, the last one, launch-free after it).
- `d_run_out`: two digest runs with equal `ndone` at their starts end in the same state with equal `ndone`.
- `top_digOK`: the top satisfies `DigOK` with its own digest.
- `stNext_8_in`, `st8`: `D_W` entered only from `D_S`; its transition is found -> 9, fail -> 19, else stay.
- `dig_inv`, `run8`, `nd_entry`: the digest runs in the sequencer; `ndone` at an entry = at the previous exit.
- `exits8`, `bpre8_of`, `bpre8_ext`: `BPre8` from `DigOK` + `DCmdPre` up to the current exit (earlier exits only).
- `bpre_ext_d`: `BPre` from `LCmdPre` + `EPre` + `DCmdPre` + `LyOK` + `DigOK`.
- `top_layer_chain_d`, `layer_outcome_d`, `top_layer_chain_elive_d`: chain / outcome / live forms without `BPre`.
- `ded_lyOK_D`, `ded_digOK_D`, `ded_dwired_D`: the closed model with its own digest satisfies both model conditions.
- `top_layer_chain_eclosed_d`: the closed model vs the top: only `EPre`, `LCmdPre`, `DCmdPre` remain.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: `BPre8` (the digest's found / fail at `D_W`), for any dedicated sequencer with `DigOK` of a
dedicated digest on its own sponge, and outright for the closed model `extD`; so `BPre` is removed from the chain /
outcome / live forms; the connection of the top's real digest outputs to the sequencer's `df` / `dfl`
(`top_df`, `top_dstart`).

STILL ASSUMED / OPEN (precisely):
- `DCmdPre` (the digest's idle commands: the loads at `LD_D` with `digByte` — message / key / randomizer bytes from
  the top's data path — and the start at `D_S` with `bdR` / `capR`; prefix-compatible up to the bounds). Only the
  start's timing comes from the sequencer; the loaded bytes come from the data path (message memory, keygen's key
  bytes, the randomizer), which is not modelled on the dedicated side (`gD` free), so it is not derived.
- `LCmdPre` (the layer's command data, up to `d1 + 1` / `d2 + 1`); `FCmdPre`.
- `LyOK W` / `DigOK W xD` for a dedicated sequencer other than the closed models (explicit hypotheses of the
  generic forms; proved for the top and for `extC` / `extD`).
- The dedicated `CopySeq` and `RD` read (in the model `cp` and the RD address are still free inputs; `extD`
  replaces only `ly2`, `df`, `dfl`), the dedicated message / digest / layer data path (`gD`, the layer's data inputs
  free); a concrete layer request; liveness; `F`.

### 15.21 Round 15: the digest's idle commands (`DCmdPre`) derived from the sign settings and the memory windows

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing statement changed), new, in `IP/PQC/Proof/`: `DigFeed.lean`, `TopFdView.lean`,
`TopDigFeed.lean`, `DcmdFeed.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main
theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake env lean`, dependencies built): DigFeed about
10 s (the `decide +kernel` facts over the 111 load offsets and over `BitVec 5` included), TopFdView about 8 s (kernel
`rfl` view facts), TopDigFeed about 65 s (`top_dfeed`: case analysis on the generated lets), DcmdFeed about 5 s.

Task (reviewer, round 14): derive `DCmdPre` itself without circularity, at bounds that depend neither on the current
digest result nor on later `LCmdPre`: the settings `bdR` / `capR` from the history up to the sign acceptance; the load
stream from `LD_D` (`segR`, the address sequence, the read latency, the contents of `bMem` / `mMem`); state `DCmdPre`
as following from the sign acceptance history and equal memory contents at the corresponding points; say what remains.

1. THE FEEDER CONDITION (DigFeed, `DFeed W E x F`, stated for ANY sequencer `W`, external inputs `E`, digest input
   stream `x` and feeder signals `F : FdS` = segment / byte counters `seg`, `c`, pointers `fP`, `pP`, `tP`, `mP`,
   memory CONTENTS `bM`, `mM` (functions of the cycle: contents after the writes of the earlier cycles), settings
   `bd`, `cap`): `loadEn` = (`st` == 5), `bIn` = `bd`, `attemptCap` = `cap`; `bd` / `cap` latched at `cSOk || cSNo`
   from the external `bD` / `cap`; in state 5 `stEnd` = (`c == lvD seg`) and `seg == 3` (`lvD` = 31 / 19 / 19 / 39);
   in state 5 (staying) the generated counter / pointer / memory lines (segment 0 advances `fP` and clears `bM` at
   `fP`, segment 1 advances `pP` mod 20, segment 2 `tP` mod 20, segment 3 `mP` mod 40, `mM` unchanged); at the
   `RD -> LD_D` step `seg = c = 0`, `fP` advances by one and `bM` changes at most at the old `fP`; and the byte loaded
   at a cycle in `LD_D` is `byteOf` (segment 0: `bM` at `fP`, 1: `bM` at `pP + 32`, 2: `bM` at `tP + 64`, else `mM`
   at `mP`) of the CURRENT pointers read from the memory contents of the PREVIOUS cycle (registered read).
2. THE TOP SATISFIES IT (TopFdView, the eighth kernel-`rfl` view, and TopDigFeed). `fd_bmem` / `fd_mmem`: `bMem` /
   `mMem` ARE `Signal.memory` of the generated ports; the read address of `bMem` is `fN` / `pN + 32` / `tN + 64`
   chosen by `segR` and `segLast` (the next pointer: `fP <~ fN` etc., `fd_next`), of `mMem` is `mN`; `digByte` muxes
   them by `segR` (`fd_mem`). `top_dfeed`: `DFeed (topW x) (topE x) (inAt (iD x)) (topF x)`, where `topF` takes the
   registers and `Signal.memState` of the two memories' write ports. So the read latency is one cycle and the address
   sequence is the pointer sequence.
3. ONE LOAD PHASE (`ld_run`, `ld_byte`). From the entry `u` (`RD -> LD_D` at `u - 1`) the sequencer is in `LD_D` for
   exactly 112 cycles and in `LD_F` at `u + 112`; the counters / pointers are in closed form (`segOf`, `cOf`, `fPOf =
   fP u + min r 32`, `pPOf` / `tPOf` / `mPOf`: iterated wrap-around increments from the entry values; the counter
   arithmetic is `decide +kernel` over the 111 offsets); the byte loaded at `u + r` is `winAt F u r`: the contents AT
   THE ENTRY of `bM` / `mM` at the address designated by the ENTRY pointers and `r` (a clear of segment 0 never hits
   an address read later: distinct `fP` offsets, and segments 1 / 2 read addresses >= 32; `mM` is not written; the
   `RD` write of the entry step is at the old `fP`).
4. THE COMMAND LIST (`isCmd_feed`, `phI`, `cmds_pre_blocks`). With `SeqOK` and `DigOK` the digest's idle commands are
   exactly the cycles in states 5 and 7 (`dig_inv`). The phase invariant `PhI` (by cycles: outside 5 / 6 / 7 the list
   is the concatenation of the blocks of the phases entered so far; in 5 a prefix of the current block; in 6 / 7 its
   112 loads) gives `cmds x T <+: FB F (ent W T)`, the blocks (`blkAt F t0` = the 112 loads of `winAt F (t0 + 1)` and
   the start with `bd t0`, `cap t0`) of the load phases whose entry steps lie before `T`. States 5 / 6 / 7 are entered
   only from 4 / 5 / 6 (`into5`, `into6`, `into7`).
5. THE SIGN SETTINGS FROM THE EXTERNAL OFFERS (the reviewer's item 1; `sacc_eoff`, `setl_pre`). `sacc W E T`: the
   `(bD, cap)` of the accepted sign-OK commands before `T`. `nu_eoff`: (`keyValidR` normalized to the next `IDLE`,
   `seedCntR`) is a fold of the idle machine `sgS` over the external offer history `eoff` — a branch outcome never
   changes those registers between two `IDLE` visits (`into2`, `into3`: key generation is entered only by a command;
   `keyValidR` is set only on `KG_W -> IDLE`). Hence `sacc W E T = sAccL (eoff W E T)` (a function of the offers);
   `setl_sacc`: the settings at the load phases' entry steps are a prefix of `sacc` (`RD` is entered only by an
   accepted sign-OK, `into4`; `bdR` / `capR` hold outside `IDLE`). This is stronger than "the history up to the sign
   acceptance": only EXTERNAL offers enter, no branch outcome and no `LCmdPre`.
6. MAIN (`dcmdpre_feed`): two configurations with `SeqOK`, `SeqE`, `DigOK`, `DFeed`, with `EPre` up to `B1` / `B2`
   and `WinPre W1 F1 W2 F2 B1 B2` (for every index `k`, the `k`-th load phases entered before the bounds on both sides
   have equal windows `winL` = the 112 designated bytes) give `DCmdPre x1 x2 B1 B2` (the two block lists are
   index-wise equal, so compatible; every `cmds` up to the bounds is a prefix of its side's block concatenation).
   NO CIRCULARITY: the bounds are the target bounds themselves; nothing uses a digest result, a layer command or any
   branch outcome (`bpre8_ext` then uses this `DCmdPre` only up to the current exit, as in 15.20).
7. THE FORMS (DcmdFeed). `dcmdpre_top` (the top vs a dedicated `W` with a feeder of the same shape), `bpre8_feed`,
   `bpre_ext_f`, `top_layer_chain_f`, `layer_outcome_f`, `top_layer_chain_elive_f`: the 15.20 forms with `DCmdPre`
   replaced by `DFeed W E xD FD` + `WinPre` at the same bounds as `EPre`.
8. WHAT THIS IS NOT (the reviewer's item 3). It is NOT equivalence on common external inputs alone: the dedicated
   side's feeder is a hypothesis (`DFeed`), and `WinPre` compares memory CONTENTS at the load phases, which are not
   derived from external inputs. In the top, `bMem`'s window bytes are keygen's key / PRF bytes written during `RD`
   (`kdR`, segments 0..2 of `RD`) and `mMem`'s are the message bytes loaded at `IDLE` (`mLoadEn`, data `loadData`, at
   `mP`; the sweep at `SWP` clears both). Deriving `WinPre` needs (a) the `RD` phase in closed form (the keygen read
   addresses and `kdR` latency) plus keygen's key memory from the seed history (`KeyPair`), and (b) `mMem` and `mP`
   at each entry as a function of the masked message offers since the last sweep; neither is done (not cheap). The
   closed model `extD` still feeds its digest from the free `gD` (no feeder), so `top_layer_chain_eclosed_d` is
   unchanged; a closed dedicated feeder was not built.

Main theorems (one line each):
- `fd_dec`, `fd_seg`, `fd_ptr`, `fd_mem`, `fd_bmem`, `fd_mmem`, `fd_regs`, `fd_next`, `fd_same`: the top's feeder (kernel `rfl`).
- `top_fd_run`: the feeder registers along the top's run (generated register lines).
- `top_dfeed`: the generated top's digest feeder satisfies `DFeed`.
- `into5`, `into6`, `into7`, `into4`, `into2`, `into3`: where states 5, 6, 7, 4, 2, 3 are entered from.
- `ld_run`: a load phase lasts 112 cycles with counters / pointers in closed form.
- `ld_byte`: the byte loaded at offset `r` is the entry-memory byte at the address designated from the entry pointers.
- `isCmd_feed`, `phI`, `cmds_pre_blocks`: the digest's idle commands are a prefix of the blocks of the load phases.
- `nu_eoff`, `sacc_eoff`: the accepted sign-OK settings are a function of the external offers.
- `setl_pre`: the settings at the load phases are a prefix of the accepted sign-OK settings.
- `dcmdpre_feed`: `DCmdPre` from `EPre` + `WinPre` (+ `SeqOK`, `SeqE`, `DigOK`, `DFeed` on both sides).
- `dcmdpre_top`: `DCmdPre xD (inAt (iD x))` for the top vs a dedicated configuration with a feeder.
- `bpre8_feed`, `bpre_ext_f`, `top_layer_chain_f`, `layer_outcome_f`, `top_layer_chain_elive_f`: forms without `DCmdPre`.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool` (the `decide +kernel` facts are checked by the kernel), no new axiom.

DISCHARGED this round: `DCmdPre` as a hypothesis, replaced by `EPre` (the sign settings are derived from the external
offers) + `WinPre` (memory contents at the load phases) + the dedicated feeder condition `DFeed`; the top's load
stream connected to `LD_D` (`segR` / counters, the pointer sequence, the registered read, `bMem` / `mMem`).

STILL ASSUMED / OPEN (precisely):
- `WinPre` (the 112 bytes of `bMem` / `mMem` at the load phases: key / PRF bytes from keygen via `RD`, message bytes
  from the `IDLE` loads) — not derived from the external inputs.
- `DFeed` for a dedicated configuration (an explicit hypothesis; proved for the top; no closed dedicated feeder).
- `LCmdPre` data (the layer's command data); `FCmdPre`; `LyOK` / `DigOK` of other dedicated sequencers (proved for
  the top and for `extC` / `extD`); the dedicated `CopySeq` and `RD` read; the rest of the dedicated data path; a
  concrete layer request; liveness; `F`.

### 15.22 Round 16: the load-phase windows (`WinPre`) derived from the history up to the `LD_D` entry

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing statement changed), new, in `IP/PQC/Proof/`: `TopMemView.lean`, `MemWin.lean`,
`TopMemFeed.lean`, `WinFeed.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main
theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake env lean`, dependencies built): TopMemView
about 6 s (kernel `rfl` view facts), MemWin about 9 s (the `decide +kernel` facts over the 287 `RD` offsets included),
TopMemFeed about 75 s (`top_mfeed`: case analysis on the generated lets), WinFeed about 3 s.

Task (reviewer, round 15; the `DCmdPre` derivation of 15.21 accepted): derive `WinPre` (the 112 bytes compared at each
`RD -> LD_D` step `u < B`, read from the memories at `u + 1`): (1) from the ENTRY SNAPSHOT, the history up to the entry
only; (2) `mMem` / `mP` with the simultaneous offers at `IDLE`, the sweep at `SWP` and the pointer's return after
`LD_D`'s 40 rotations, the window as a function of the message offers since the last sweep (external offers only); (3)
the `bMem` key / PRF bytes written in `RD` (`kdR` from keygen's kept memory), with the one-cycle gap between the last
`RD` write and the read at the entry, connected to the key word through `sign_key` / `top_rd_read`, so a function of
keygen's state at the last keygen completion before the sign start; (4) the `dcmdpre` / chain / outcome forms with
`WinPre` replaced; (5) if cheap, a dedicated feeder for `extD`.

1. A NINTH KERNEL-`rfl` VIEW (TopMemView, TopSeqView's `#cdo_widen_rl`, nothing copied): `kphR` (slot 3) and `swR`
   (slot 10) with their generated lines (`kphR <~ changed ? 0 : (isRD | isCP_F | isCP_L) ? kphR + 1 : ..`,
   `swR <~ changed ? 0 : isSWP ? swR + 1 : swR`), `kph3 = (kphR == 3)`, `sweepEnd = (swR == 8191)`, the reset values
   of `fP`, `pP`, `tP`, `mP`, `swR` (0), and the registers / lets shared with the feeder and sequencer views.
2. THE MEMORY-WIRING CONDITION (MemWin, `MFeed W E kx F M`, for ANY sequencer; `M` = the `RD` byte phase `kph`, the
   keygen read register `kd`, the sweep counter `sw`): pointer reset values and `inc20` / hold steps; `RD` entered
   with `seg = c = kph = 0`, `kph` counting mod 4, the byte counters stepping at `kph = 3` (segment ends 19 / 19 / 31,
   `lvR`), the step end at `kph = 3` of the end of segment 2; at `kph = 3` the byte `kd` written into `bM` at
   `pP + 32` / `tP + 64` / `fP` (segment 0 / 1 / 2, `addrRD`) and that pointer advanced; keygen's read address in `RD`
   level 12 / 14 / 13 by segment, index 0, byte `c[4:0]` (`lvlR`); `kd (t + 1)` = keygen's read data at `t`; at `IDLE`
   an offered message byte (`mLd`, WHATEVER command comes with it) written at `mP`, `mP` advanced mod 40; at `SWP` the
   byte at `sw[6:0]` cleared; elsewhere `mM` held and `mP` advanced only in `LD_D` segment 3; `sw` restarted on
   entering `SWP`, counting there, `sweepEnd = (sw == 8191)`. `top_mfeed` (TopMemFeed): the generated top satisfies
   it (`bMem` / `mMem` write ports, `mP` / `pP` / `tP` / `fP` lines, `kdR <~ kg.rdData`, keygen's `RD` read mux).
3. POINTERS AND SWEEP (`ptr_lt`, `sweep_end`): `pP`, `tP` < 20 and `mP` < 40 always (`inc20` / `inc40` iterated are
   `+ i` mod 20 / 40, so `inc20^20` / `inc40^40` are the identity); at the step `SWP -> IDLE` every `mM` byte is 0
   (in `SWP`, every address below `sw` holds 0; `sw` reaches 8191 > 127).
4. THE MESSAGE WINDOW (the reviewer's item 2; `mStep`, `mwin`, `mq`, `mem_entry`). A machine over the external offer
   history `eoff`: the idle machine `sgS` (15.21), the window `w` of the 40 last message bytes, and a pending-sweep
   flag. One offer: a pending sweep clears `w`; an offered byte is shifted in (whatever command comes with it: a
   simultaneous sign is preceded by the write, a simultaneous clear is followed by the sweep); the sweep becomes
   pending unless the offer's target is `IDLE` or `KG_S` (clear, sign-OK, sign-NO, keygen-NO all return through
   `SWP`: `SWP`, `ERR`, `OUT` lead to `SWP`; `IDLE` is entered only from `SWP`, `KG_W` or `IDLE`, `into1`). Invariant
   (`MQ`): outside `SWP` and `LD_D` the 40 bytes of `mM` from `mP` on are `w` (0 at an `IDLE` after a sweep), the flag
   is clear in `KG_S` / `KG_W` and set outside `IDLE` / `KG_S` / `KG_W`; across a load phase (`ld_run`) `mM` is
   unchanged and `mP` returns after its 40 rotations. `mem_entry`: at an `LD_D` entry `t0 + 1` the 40 bytes are
   `mwin (eoff W E (t0 + 1))`, a function of the EXTERNAL offers only (no branch outcome).
5. THE `RD` PHASE AND THE KEY BYTES (the reviewer's item 3; `rd_run`, `addrR_ne`, `bC_look`, `g_rd_word`). From its
   entry the `RD` phase lasts 288 cycles (72 bytes, 4 cycles each; counters by `decide +kernel` over the 287 offsets),
   pointers in closed form; at the `LD_D` entry the pointers are back at their `RD`-entry values and `bM` is the chain
   of the 72 writes at 72 DISTINCT addresses (`pP + 32 + i mod 20`, `tP + 64 + i mod 20`, `fP + i mod 32`). The last
   write (byte 71, `fP`) is made AT the `RD -> LD_D` step `t0`, so it is in `bM (t0 + 1)`, the contents at the entry;
   the read at the entry is registered (from the contents before `t0`'s write) at the next address `fP + 1`, and the
   window byte 31 (address `fP (t0)`) is read 31 cycles later from `bM (t0 + 1)` (the one-cycle gap; DigFeed's
   `ld_byte`). The byte written at `kph = 3` of `RD` byte `j` is `kd`, keygen's read data two cycles after the address
   presented at `kph = 0` of the same byte (same `seg`, `c`), which is the kept word of keygen's state at `d`
   (`g_rd_word`: the read-port argument of `top_rd_read` for any `SeqOK` configuration, with keygen held up to `nrm`
   from `d` by `g_sign_key`).
6. MAIN (`win_entry`): at an `LD_D` entry `t0 + 1` (`RD -> LD_D` at `t0`), with `GKey W kx (t0 + 1) s0 d` (`s0` the
   sign start, `d` the last keygen completion before it),
   `winL F (t0 + 1) = winSpec (KR kx d) (mwin (eoff W E (t0 + 1)))`: offsets 0..31 are `kWord` at level 13 bytes
   0..31, 32..51 level 12 bytes 0..19, 52..71 level 14 bytes 0..19, 72..111 the message window. Every quantity is at
   or before the entry: the memories at `t0 + 1`, the offers before `t0 + 1`, keygen's state at `d < s0 < t0 + 1`
   (the ENTRY SNAPSHOT, the reviewer's item 1). `top_win_entry`: the top's form with `SignKey` and `kState`.
7. TWO CONFIGURATIONS (`eoff_entry`, `eq_of_last`, `winpre_of`, `dcmdpre_mem`). The offer history up to the `k`-th load
   phase ends with its sign-OK offer, the `k + 1`-th accepted one (`setl_sacc`, `sacc_eoff`), so two prefix-compatible
   offer histories (`EPre`) up to the `k`-th load phases are EQUAL. With `KeyEq` (the keys at the load phases with the
   same index equal up to `nrm`), `winpre_of` gives `WinPre`; `dcmdpre_mem` gives `DCmdPre` from `EPre` + `KeyEq`.
8. THE FORMS (WinFeed; the reviewer's item 4). `KeyPairD` (the form of DedKeys' `KeyPair`, at the load phases with the
   same index: the same number of keygen port `done`s before the two sign starts, keygen idle commands prefix-compatible
   up to them); `keyeq_ded`: `KeyEq` from it by DedKeys' `same_key`; `winpre_ded`: `WinPre W FD (topW x) (topF x)` for
   the top vs a dedicated configuration (own keygen `i1` on its own sponge, `SeqOK`, `SeqE`, `DFeed`, `MFeed`);
   `dcmdpre_m`, `bpre_ext_m`, `top_layer_chain_m`, `layer_outcome_m`: the 15.21 forms with `WinPre` replaced by
   `MFeed` + `KeyPairD` at the same bounds as `EPre`.
9. NOT DONE (the reviewer's item 5): a dedicated feeder for the closed model `extD` (its digest still reads the free
   stream `gD`); building one needs the model's own `bMem` / `mMem`, sweep and `RD` phase and proofs of `DFeed` /
   `MFeed` for it, not cheap. `KeyPairD` is a new hypothesis of the existing key-pairing kind (stated at the load
   phases instead of the layer captures; not derived from `KeyPair`). The live-model form (`top_layer_chain_elive_f`)
   was not restated (its keygen is not given as a `KIn`).

Main theorems (one line each):
- `mv_dec`, `mv_regs`, `mv_next`, `mv_init`, `mv_same`: the ninth view (kernel `rfl`).
- `ptr_lt`: the memory pointers stay below 20 / 20 / 40.
- `sweep_end`: at `SWP -> IDLE` the message memory is clear.
- `into1`: `IDLE` is entered only from `SWP`, `KG_W` or `IDLE`.
- `mq`, `mem_entry`: the 40 message bytes at an `LD_D` entry are the window of the external offers (`mwin`).
- `rd_run`: an `RD` phase lasts 288 cycles; at the `LD_D` entry `bM` is the chain of its 72 writes, pointers returned.
- `addrR_ne`: the 72 `RD` write addresses are distinct.
- `g_rd_word`: a read in the sign returns the kept word of keygen's state at the last completion before the sign start.
- `win_entry`: the window at an `LD_D` entry is `winSpec` of keygen's key state and the offer window.
- `eoff_entry`: the offer history up to the `k`-th load phase ends with the `k + 1`-th accepted sign-OK offer.
- `winpre_of`, `dcmdpre_mem`: `WinPre` / `DCmdPre` from `EPre` + `KeyEq` (+ `SeqOK`, `SeqE`, `DFeed`, `MFeed`, quiet keygens).
- `top_mem_run`, `top_mfeed`: the generated top satisfies `MFeed`.
- `signkey_of_gkey`, `top_win_entry`: the top's window at an `LD_D` entry from its history up to the entry.
- `keyeq_ded`, `winpre_ded`: `KeyEq` / `WinPre` for the top vs the dedicated configuration from `KeyPairD`.
- `dcmdpre_m`, `bpre_ext_m`, `top_layer_chain_m`, `layer_outcome_m`: the forms without `WinPre`.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: `WinPre` as a hypothesis, replaced by the dedicated side's memory-wiring condition `MFeed`
(proved for the top) and the key pairing at the load phases (`KeyPairD`, or `KeyEq` in the generic form); the message
bytes from the external offers alone (since the last sweep, simultaneous offers included), the key / PRF bytes from
keygen's state at the last keygen completion before the sign start; the top's `RD` phase in closed form.

STILL ASSUMED / OPEN (precisely):
- `DFeed` and `MFeed` for a dedicated configuration (explicit hypotheses; proved for the top; no closed dedicated
  feeder: `extD` reads the free `gD`).
- `KeyPairD` (the key pairing at the load phases; same kind as `KeyPair`).
- `LCmdPre` data (the layer's command data); `FCmdPre`; `LyOK` / `DigOK` of other dedicated sequencers; the
  dedicated `CopySeq` and the dedicated `RD` read beyond `MFeed`; the rest of the dedicated data path; a concrete
  layer request; liveness; `F`.

### 15.23 Round 17: the key pairing at the load phases (`KeyPairD`) derived from the external offers

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing statement changed), new: `IP/PQC/Proof/KeyHist.lean`. CI: the step "Build PQC
shared-sponge arbiter proofs ..." builds it; every main theorem prints its axioms. Build cost (measured,
`MEM=24G memlimit lake build IP.PQC.Proof.KeyHist`, dependencies built): about 3 s.

Task (reviewer, round 16; the `WinPre` derivation of 15.22 accepted): derive `KeyPairD` WITHOUT the capture-oriented
`KeyPair` and WITHOUT `BPre` or `LCmdPre`: equal offer histories up to the two load-phase entries (`eoff_entry`,
`eq_of_last`); the accepted history `hist` as a fold over the offers (the idle machine `sgS`; message-only offers
excluded; simultaneous load etc. exactly as `cmdAt`), hence `HistPre` up to the entries; no accepted sign between the
sign start `s0` and the entry, so `nsign` agrees; then CmdHist's `kcmds_at_sign` / `kndone_at_sign`; the dcmdpre /
chain / outcome forms with `KeyPairD` removed.

1. THE HISTORY AS A FUNCTION OF THE OFFERS (`hOut`, `hL`, `hist_eoff`). `hL s L` folds the offer list `L` carrying
   the idle machine `sgS` of 15.21 (`keyValidR` normalized to the next `IDLE`, `seedCntR`); each offer contributes
   `[aCmd a e]` if `aAcc a e` (ExtHist's command lets at state 1 with `a = (1, kv, sc)`), else nothing. So a
   message-only offer, a refused keygen (`cmdKgNo` is recorded as a command, as in `cmdAt`) and every other offer
   contribute exactly what `accepted` / `cmdAt` record; the simultaneous seed load and command are one `Cmd` with
   both flags, data masked by their own enables (`cmd_mask`). `hist_eoff`: `hist W D T = hL (false, 0) (eoff W E T)`
   for every `SeqOK` + `SeqE` configuration (at `IDLE` the machine state is `(keyValidR, seedCntR)` by `nu_eoff`; the
   lets and data are those of `SeqE`; outside `IDLE` nothing is accepted, `SeqOK.off`, and nothing is offered).
   `hist_const`: the history is constant over a stretch without `IDLE` (from `eoff_const`).
2. AT CORRESPONDING LOAD PHASES (`hist_entry`, `histpre_entry`). With `SeqOK`, `SeqE`, `DFeed` on both sides and
   `EPre` up to `B1` / `B2`: for the `k`-th `RD -> LD_D` steps `u1 < B1`, `u2 < B2` the offer histories up to
   `u1 + 1` / `u2 + 1` are EQUAL (`eoff_entry`: each ends with its sign-OK offer, the `k + 1`-th accepted one;
   `eq_of_last`), so `hist W1 D1 (u1 + 1) = hist W2 D2 (u2 + 1)` and `HistPre` holds up to the entries
   (`histpre_of_eq`: every earlier history is a prefix of the equal ones).
3. AT THE SIGN STARTS (`hist_sign`, `hist_eq_sign`). `GKey`'s sign start `s0` (the top's `SignKey` via
   `gkey_of_signkey`) has `cSOk s0` and sign states (never `IDLE`) over `s0 + 1 .. u`; so no further command, in
   particular no sign, is accepted there: `hist u = hist (s0 + 1) = hist s0 ++ [cmdAt s0]`. Equal histories at the
   entries therefore give equal histories at `s0` (and at `s0 + 1`). Hence `nsign` agrees at the two sign starts
   (instead of the rank argument in `sacc`, the equality of the histories gives it directly) and `HistPre` holds up
   to `s0 + 1`.
4. THE KEY PAIRING (`keypair_gen`, `keypaird_ext`). `keypair_gen` (any two configurations with `SeqOK`, `SeqDOK`,
   `SeqE`, `DFeed`, `LInv2` of their layers and keygen run contracts `KRunOK`): at the `k`-th load phases with `GKey`
   on both sides, `kndone` agrees at the two sign starts (CmdHist's `kndone_at_sign`, which uses `kcmds_at_sign` and
   KeygenSync's `kndone_sync_loc`, with `HistPre` up to `s0 + 1`) and `KCmdPre` holds up to them (`kcmdpre_of_hist`
   with `HistPre` up to `s0`). `keypaird_ext`: `KeyPairD x W i1 B1 B2` for the top vs the dedicated configuration from
   `EPre W E (topW x) (topE x) B1 B2` (top side: `top_seqOK`, `top_seqDOK`, `top_seqE`, `top_dfeed`, `top_linv2`,
   `top_keygen_runOK_of`). Neither `KeyPair`, `SignPair`, `BPre`, `LCmdPre` nor any branch outcome is used; the
   dedicated side needs its data wiring `SeqDOK` and `LInv2` of its layer (both already hypotheses / derived in the
   chain and outcome forms).
5. THE FORMS. `winpre_k`, `dcmdpre_k` (`winpre_ded`, `dcmdpre_m` with `KeyPairD` derived; the dedicated `SeqDOK` and
   `LInv2` of `x1` added as explicit model conditions), `top_layer_chain_k`, `layer_outcome_k` (`top_layer_chain_m`,
   `layer_outcome_m` with `KeyPairD` derived; `LInv2` from the layer wiring as in DedKeys, `SeqDOK` was already a
   hypothesis). Remaining hypotheses of the chain / outcome forms: `EPre`, `LCmdPre` up to the completions, the
   dedicated `DFeed` / `MFeed`, `LyOK`, `DigCfg`, the sponge contracts and the dedicated wiring (`SeqOK`, `SeqDOK`,
   `SeqE`, `LDedWired`, `KDedWired`). `bpre_ext_m` was not restated.

Main theorems (one line each):
- `hist_eoff`: the accepted command history is a fold over the external offers carrying `sgS`.
- `hist_const`: the history is constant over a stretch without `IDLE`.
- `histpre_of_eq`: equal histories at two points give `HistPre` up to them.
- `hist_entry`, `histpre_entry`: equal histories / `HistPre` up to the `k`-th load-phase entries from `EPre`.
- `hist_sign`: from the sign start to the entry only the sign-OK command is added.
- `hist_eq_sign`: equal histories at the entries give equal histories at the two sign starts.
- `keypair_gen`: same keygen `done` count before and `KCmdPre` up to the sign starts of the `k`-th load phases.
- `keypaird_ext`: `KeyPairD` for the top vs the dedicated configuration from `EPre` alone.
- `winpre_k`, `dcmdpre_k`, `top_layer_chain_k`, `layer_outcome_k`: the forms without `KeyPairD`.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`
(`histpre_of_eq`: `[propext, Quot.sound]`). No `sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: `KeyPairD` (the key pairing at the load phases), replaced by `EPre` (already a hypothesis) +
the dedicated data wiring `SeqDOK` (+ `LInv2` of the dedicated layer, derived from the layer wiring in the chain /
outcome forms); the accepted command history as a function of the external offers alone.

STILL ASSUMED / OPEN (precisely):
- `DFeed` and `MFeed` for a dedicated configuration (explicit hypotheses; proved for the top), and their connection to
  the closed model's digest data `gD` (no closed dedicated feeder).
- `LCmdPre` data (the layer's command data); `FCmdPre`; `LyOK` / `DigOK` of other dedicated sequencers; the
  dedicated `CopySeq` and the dedicated `RD` read beyond `MFeed`; the rest of the dedicated data path; the live-model
  restatement (`top_layer_chain_elive_f` not restated with `KeyPairD` removed); a concrete layer request; liveness; `F`.

### 15.24 Round 18: a closed dedicated feeder (`DFeed` / `MFeed` by construction) and the live form from the external inputs

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; DedModel / DigClosed unchanged; no existing statement changed), new, in `IP/PQC/Proof/`:
`FeedClosed.lean`, `FeedLive.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main
theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake build`, dependencies built): FeedClosed about
6 s (the `decide +kernel` facts over `BitVec 3` / `BitVec 2` included), FeedLive about 3 s.

Task (reviewer, round 17; `KeyPairD` of 15.23 accepted): (1) a dedicated-side feeder satisfying `DFeed` and `MFeed`:
extend the closed model with its own `mMem` / `mP` and `bMem` with the top's register lines, driven from the same
sequencer state, and drive the digest's data and the `RD` inputs / end conditions from that state instead of free
inputs; (2) the live form of the top's layer against it, driven only by its external inputs, without `KeyPairD` /
`WinPre` / `DCmdPre` / `BPre`, listing the inputs and hypotheses that remain; (3) `bpre_ext_m` only if needed.

1. THE CLOSED MODEL WITH ITS FEEDER (FeedClosed, `cfR sp ext g`). One state `CF`: the model state (DedModel), the
   `lyR` counter (as `extC`), the dedicated digest unit and its sponge with the edge register (as `extD`), and the
   feeder: `seg`, `cc` (segment / byte counters), `kph` (`RD` byte phase), `sw` (sweep counter), `fP`, `pP`, `tP`,
   `mP` (pointers), `bM`, `mM` (the two byte memories as contents), `pb`, `pm` (the previous contents, for the
   registered read), `bd`, `cap` (sign settings). Every register line is the generated top's, as a value-level
   function of the closed state (TopFdView `fd_seg` / `fd_ptr` / `fd_mem` / `fd_next`, TopMemView `mv_next`):
   `seg` / `cc` restart on a state change and step on `byteStep` (`LD_D`, `LD_F`, `LD_I`, `CP_R`, `LD_L`, `RD` at
   `kph = 3`) with the generated `segLastV` table (`segLV`); `kph` restarts on a change and counts in `RD` / `CP_F` /
   `CP_L`; `sw` restarts on a change and counts in `SWP`; `fInc` / `pInc` / `tInc` / `mInc` as generated; `bM` written
   at `SWP` (0 at `sw[6:0]`), at `RD` with `kph = 3` (the model's own `kdR`, i.e. its keygen's kept word, at
   `pP + 32` / `tP + 64` / `fP` by segment) and at `LD_D` segment 0 (0 at `fP`); `mM` written at `IDLE` with an
   offered message byte at `mP` and at `SWP` (0 at `sw[6:0]`); `bd` / `cap` latched at the accepted sign command.
   DEVIATIONS from the generated lines (stated): the registered read (`Signal.memory`: the contents before the
   previous cycle's write, at the next-pointer address) is modelled by keeping the previous contents and reading them
   at the current pointers (`byteOf seg fP pP tP mP pb pm`; the same value, which is what `DFeed.byte` states); the
   `OUT` branch of `kphR` (it reads the output handshake, not modelled) is replaced by "hold"; the message byte is
   `g.mB` (the top's is `loadData`; `dE` takes it from `g`).
   THE MODEL'S INPUTS DRIVEN FROM THAT STATE (`mixF`; `extF sp ext g t = mixF (ext t) (cfR sp ext g t)`): `ly2`,
   `df`, `dfl` (as `extD`); the sweep end `sw := (sw == 8191)`; the step end `se :=` the generated `stEnd`
   (`byteStep && segLast && lastSeg`) in EVERY state (so `se` is no longer free at all); keygen's `RD` read address
   `rdL / rdI / rdB := lvlR seg / 0 / cc[4:0]`. The digest's data (`dgInF`): `loadData` = the feeder's byte, `bIn` =
   `bd`, `attemptCap` = `cap`, `start` = (`st` == 7), `loadEn` = (`st` == 5); its sponge on its own request stream.
   So the free digest stream `gD` of `extD` is gone. `dE_extF`: `dE (extF sp ext g) g = dE ext g` (`rfl`: the
   offers read only fields `mixF` does not change).
2. THE CONDITIONS BY CONSTRUCTION (FeedClosed, for ANY sponge definition `sp`, ANY `ext`, ANY `g`): `dfeed_F`:
   `DFeed (WD sp (extF ..)) (dE (extF ..) g) (xDf ..) (FDc ..)`; `mfeed_F`: `MFeed (WD sp (extF ..)) (dE (extF ..) g)
   (kxD sp (extF ..)) (FDc ..) (MDc ..)`. The proofs follow the top-side ones field by field (`top_dfeed`,
   `top_mfeed`), but each field is the corresponding line of `cfStep` at the state value (`segLV_4` = `lvR`,
   `segLV_5` = `lvD`, `bStep_4` = (`kph == 3`), `bStep_5`, `lastSeg_4` / `lastSeg_5`, by `decide +kernel`); the `RD ->
   LD_D` step uses `w_st4` (`se` true there, so `kph = 3`, `seg = 2`: `fP` advances and `bM` changes only at the old
   `fP`); `kdl` is `kR_ded`. The model conditions as in DigClosed: `ded_lyOK_F`, `ded_digOK_F`, `ded_dwired_F`,
   `ded_digCfg_F`; `dR_extF`, `dg_runF`, `sd_runF`, `lyc_extF` identify the components of the closed run.
3. THE LIVE FORMS (FeedLive, `sp = liveSponge F`; every dedicated hypothesis discharged: `ded_hyps_live`,
   `ded_svcOK` with `liveSponge_ok`, `ded_seqE`, `ded_lyOK_F`, `ded_digCfg_F`, `dfeed_F`, `mfeed_F`; `KeyPairD`,
   `WinPre`, `DCmdPre`, `BPre` derived from `EPre` by KeyHist): `winpre_c`, `dcmdpre_c` (from `EPre` alone),
   `top_layer_chain_elive_c` (the chain: `top_layer_chain_k`), `layer_outcome_c` (the outcome: `layer_outcome_k`).
   `bpre_ext_m` was not restated (not needed: the chain / outcome forms derive `BPre` internally).
4. WHAT REMAINS, PRECISELY. Hypotheses of `top_layer_chain_elive_c`: the shared sponge's contracts (`hS`, `hO`);
   `EPre (WD (liveSponge F) (extF ..)) (dE ext g) (topW x) (topE x) d1 d2` (prefix-compatible external offers);
   `LCmdPre (lxD ..) (lInAt (lI0 x)) (d1 + 1) (d2 + 1)` (the layer's command data up to the completions); the matched
   completions `hd1`, `hd2`, `hn`. `layer_outcome_c` adds the dedicated run's end (`hde`, `hidle`, `hfirst`, `hlast`)
   and has `EPre` up to the result cycles. FREE INPUTS of the dedicated side: in `ext` the commands and seed loads
   (`clr`, `kgStart`, `signStart`, `loadEn`, `loadData`, `bIn`; these are the offers compared by `EPre`), FORS's `fd`
   (no dedicated FORS; `FCmdPre` not derived), the copy end `cp` (the dedicated `CopySeq` not modelled), the output
   `dlIn`, and the layer's data inputs (`lLd`, `lByte`, `lMLd`, `lLayer`, `lTree`, `lLeaf`, `lH`, `lCap`, `lRd`;
   `LCmdPre` data); in `g` the message bytes and the sign settings (`mLd`, `mB`, `bD`, `cap`; `h`, `nT` unused by the
   model). Overridden in `ext` (not free): `sw`, `se`, `df`, `dfl`, `ly2`, `rdL`, `rdI`, `rdB`.

Main theorems (one line each):
- `segLV_4`, `segLV_5`, `bStep_4`, `bStep_5`, `lastSeg_4`, `lastSeg_5`: the generated segment table in `RD` / `LD_D`.
- `dR_extF`, `dg_runF`, `sd_runF`, `lyc_extF`: the closed run's model, digest, sponge and `lyR` components.
- `dE_extF`: the closed model's external offers are those of `dE ext g`.
- `ded_lyOK_F`, `ded_digOK_F`, `ded_dwired_F`, `ded_digCfg_F`: `LyOK`, `DigOK`, `DedWired`, `DigCfg` of the closed model.
- `dfeed_F`: the closed model's feeder satisfies `DFeed`.
- `mfeed_F`: the closed model's memories satisfy `MFeed`.
- `winpre_c`, `dcmdpre_c`: `WinPre` / `DCmdPre` for the top vs the closed model from `EPre` alone.
- `top_layer_chain_elive_c`: the chain form on the live sponge: only `EPre`, `LCmdPre` and the matched completions.
- `layer_outcome_c`: the outcome form on the live sponge with the same remaining hypotheses (+ the run's end).

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool` (the `decide +kernel` facts are checked by the kernel), no new axiom.

DISCHARGED this round: `DFeed` and `MFeed` for a dedicated configuration (the closed model `extF`, by construction),
the free digest data `gD` of `extD`, the free dedicated step end `se`, sweep end `sw` and `RD` read address; the live
form without `KeyPairD` / `WinPre` / `DCmdPre` / `BPre` / model conditions / feeder hypotheses.

STILL ASSUMED / OPEN (precisely):
- `LCmdPre` data (the layer's command data; the model's layer inputs are free in `ext`); `FCmdPre` (FORS's idle
  commands; FORS's `fd` free); the dedicated `CopySeq` (`cp` free); the output phase (`dlIn` free; the `OUT` branch of
  `kphR` not modelled); a concrete layer request; liveness; `F`.
- `EPre` itself (the external offers of the two sides) is the comparison hypothesis, not a gap.

### 15.25 Round 19: FORS connected on both sides; FORS's idle commands (`FCmdPre`) derived up to the seed windows

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `ForsFeed.lean`, `TopFView.lean`,
`TopForsFeed.lean`, `ForsClosed.lean`, `ForsLive.lean`, `ForsBlk.lean`, `ForsLiveW.lean`, `ForsWin.lean`. CI: the step
"Build PQC shared-sponge arbiter proofs ..." builds them; every main theorem prints its axioms. Build cost (measured,
`MEM=24G memlimit lake env lean`, dependencies built): TopForsFeed about 145 s (`top_ffeed`: case analysis on the
generated lets), TopFView about 6 s (kernel `rfl` view facts), ForsFeed about 7 s, the others 2 .. 5 s each.

Task (coordinator, after the informal check of 15.24): (1) connect FORS's `done` (`fd`, free in `ext`) to a real FORS
output on both sides: in the top the FORS unit the sequencer reads, in the closed model its own FORS unit on its own
sponge started from the same sequencer state; (2) derive `FCmdPre` without using the current FORS result or later
layer inputs, from `EPre`, the digest outputs already agreed before the FORS start and a FORS-feeder condition both
sides satisfy; (3) hold `h` / `nT` latched at the sign acceptance in the closed model, as the top does; (4) state the
scope of `EPre` for a simultaneous `g.mB` / `loadData` offer. `LCmdPre` was not started this round.

1. FORS READ BY THE SEQUENCER (ForsFeed, `FOK W xf`): FORS's `start` = (`st` == 10, `F_S`) and the sequencer's `fd`
   = FORS's `doneR`. `f_st_idle` / `f_busy_idle` (FORS step facts: an idle FORS goes to `SC_L` on `start` and stays
   idle otherwise; a busy FORS becomes idle only from `FE`, which sets `doneR`), `fors_inv`: outside `F_W` (11) FORS
   is idle, in `F_W` it is busy or shows `done`. `top_fOK` (TopForsFeed): the top satisfies it (`sq_fors`,
   `fors_done_eq`).
2. THE FORS FEEDER CONDITION (ForsFeed, `FFeed W E xf F G xD`; `F` the digest feeder's `FdS`, `G` the FORS-side
   signals `GS` = seed buffer pointer `sP` and contents `sM`, index register `idx`, settings `nT`, `h`; `xD` the
   digest input stream): `loadEn` = `LD_F` (6), `loadIdxEn` = `LD_I` (9), `loadIdx` = `idx[175:166]`, tree / leaf =
   `0 ++` the digest's `tree0` / `leaf0` as functions of the digest state (`dTreeS`, `dLeafS`), `nTIn` = `nT`;
   `nT` / `h` latched at `cSOk || cSNo` from the offer; `idx` cleared at `SWP`, loaded with the digest's 176 index
   bits (`dBitsS`) at `D_W` with `found`, shifted by 10 in `LD_I`; the segment ends in `LD_F` (19 / 31) and `LD_I`
   (16); the `LD_D -> LD_F` step restarts the counters and leaves `pP`, `sP`, `bM`, `sM` unchanged; in `LD_F` `pP`
   advances mod 20 in segment 0, `sP` (+1) in segment 1, no memory is written; the byte loaded in `LD_F` is the
   registered read of `bM` at `pP + 32` (segment 0) / `sM` at `sP` (segment 1). The top satisfies it
   (`top_ffeed`, from the tenth kernel-`rfl` view TopFView: `sP`, `sMem` as `Signal.memory` of its generated ports,
   `idxSh`, `nTR`, `hR`, `wipeR` lines, `forsByte`, `treeF`, `leafF`; `dig_outs`: the digest's `tree0`, `leaf0`,
   `bitHi ++ bitMid ++ bitLo` are `dTreeS`, `dLeafS`, `dBitsS` of its state).
3. THE PHASES AND THE COMMAND LIST (ForsFeed). `lf_run` / `lf_byte`: an `LD_F` phase lasts 52 cycles, its bytes are
   `fwinAt` (contents at the entry: 20 bytes of `bM` from `pP + 32`, 32 bytes of `sM` from `sP`). `li_run` /
   `li_idx0`: an `LD_I` phase lasts 17 cycles, its indices are the 10-bit chunks of the digest's index bits at the
   `D_W -> LD_I` step; `fs_cmd`: `F_S` follows, with the digest's `tree0` / `leaf0` AT THAT STEP (`dig_hold`: the
   digest is idle there and given no command) and the latched `nT`. `fisCmd_feed`: FORS's idle commands are exactly the
   cycles in 6, 9, 10. `phF`, `fcmds_pre_blocks`: `fcmds` is a prefix of the concatenation of the blocks of the phase
   entries before `T` (`pent`: the `LD_D -> LD_F` and `D_W -> LD_I` steps; an `LD_F` block = 52 loads, an `LD_I`
   block = 17 index loads and the start). `fcmdpre_feed`: `FBlkPre` (the blocks of the phase entries with the same
   index before the bounds are equal) gives `FCmdPre`. Every block of an entry `t0 < B` is determined at or before
   `t0 + 1` (window contents at the entry, digest state and `nT` at the step itself), so nothing after the bound is
   compared, in particular no FORS result and no layer input.
4. THE CLOSED MODEL WITH ITS OWN FORS (ForsClosed, `cgR sp ext g`): FeedClosed's state plus FORS (`fP`) on its own
   sponge instance with its edge register, the seed buffer (`sM`, `sP`, previous contents `psM` for the registered
   read, wipe flag `wp`), `idx`, and `nT` / `h` latched from `g.nT` / `g.h` at the accepted sign command (item 3 of
   the task). `fd` is fed back as FORS's `doneR` (`setFd`), so the closed component IS `cfR sp (extG sp ext g) g`
   (`cg_q`) and every FeedClosed / FeedLive theorem applies to `extG`; the offers are unchanged (`dE_extG`). FORS's
   inputs are the top's wiring as value-level functions of the closed state; DEVIATION: `rdAddr` (the copy read
   address) is 0, the copy phase is not modelled (not read by the commands, the run contract or `FDedWired`).
   `ded_fOK_G`, `ded_ffeed_G`, `ded_fwired_G`, `ded_fRunOK_G`: `FOK`, `FFeed`, `FDedWired`, FORS's run contract, by
   construction, for any sponge definition, `ext`, `g`.
5. THE BLOCKS DERIVED (ForsBlk). `pk_form`: the kinds of the phase entries are `Fl (boutS 8 W T)` (per transition
   out of `D_W`: `[5, 8]` found, `[5]` fail) plus a pending `LD_F`, and `|ent W T| = |boutS 8 W T| + [st in 5..8]`;
   `pk_compat_of`: `BPre8` gives compatible kinds. `exits8_st`: the digest STATES are equal at the `k`-th exits of
   `D_W` below the bounds (with `DCmdPre` up to the bounds). `ent_last`, `nT_eoff`, `last_sign`: an `LD_I` entry
   lies in the attempt of the last `RD -> LD_D` step, with no `IDLE` in between, so its offer history is the one at
   that entry, which ends with the attempt's sign-OK offer (`eoff_entry`), and the latched `nT` is a fold over the
   offers. `fblkpre_of`: `EPre` + `DCmdPre` + `FWinPreK` (the `LD_F` windows of the `k`-th phase entries) give
   `FBlkPre`.
6. THE KEY BYTES DERIVED (ForsWin). `lf_att`: an `LD_D -> LD_F` step is 112 cycles after its attempt's `RD -> LD_D`
   step; `fwin_key`: the first 20 `LD_F` bytes are the `LD_D` window's bytes 32 .. 51 of the same attempt (`bM` is
   written below 32 only in `LD_D`, not in `LD_F`; `pP` returns after 20 increments, `ptr_lt`); `fwinpre_of`:
   `WinPre` + `SWinPreK` (the 32 seed bytes `sM` from `sP` at the `LD_F` entries) give `FWinPreK`.
7. THE FORMS (ForsLive, ForsLiveW, ForsWin). `fcmdpre_cg` (from `FBlkPre`), `fcmdpre_cgw` (from `EPre` +
   `FWinPreK`), `fcmdpre_cgs` (from `EPre` + `SWinPreK`): `FCmdPre (xfG ..) (fInAt (fI0 x)) B1 B2` for the top vs the
   closed model on the live sponge (`DCmdPre`, `WinPre` from `EPre`, FeedLive). `top_fors_chain_cg` / `_cgw` / `_cgs`:
   FORS in the top vs the closed model's FORS at port completions of the same rank (`FSim`, same requests, accepted
   pairs and received bytes; `ForsLoc.f_chain_loc`), the hypotheses only up to `d1 + 1` / `d2 + 1`.
   `top_layer_chain_cg`, `layer_outcome_cg`: FeedLive's chain / outcome forms for the closed model whose `fd` is its
   own FORS's `done` (remaining hypotheses unchanged: `EPre`, `LCmdPre` up to the completions, matched completions).
8. THE SCOPE OF `EPre` FOR SIMULTANEOUS SEED / MESSAGE BYTES (item 4). In the top the seed byte and the message byte
   share the input `loadData` (`topE`: `ldD = mB = loadData`); in `dE ext g` the seed byte is `ext.loadData` and the
   message byte is `g.mB`, separate fields. `EPre` compares the MASKED offers field by field (`mask`: `ldD` kept iff
   `ld`, `mB` kept iff `mLd`). So when an offer has both `loadEn` and `mLoadEn`, `EPre` compares the top's `loadData`
   with `ext.loadData` (seed field) AND with `g.mB` (message field): `EPre` against the top then forces the model's
   two bytes to be equal at that offer; a model input with different bytes there is not related to any top input by
   `EPre`. With only one of the two enables, only that field is compared and the other datum is ignored (masked to
   0). The closed model writes `sM` from `ext.loadData` and `mM` from `g.mB`, the top writes both from `loadData`.

Main theorems (one line each):
- `f_st_idle`, `f_busy_idle`: FORS's idle step and its only way back to idle (through `FE`, setting `doneR`).
- `fors_inv`: FORS idle outside `F_W`, busy or done in `F_W` (`FOK` + quiet port).
- `fisCmd_feed`, `fcmds_step`: FORS's idle commands are the cycles in `LD_F`, `LD_I`, `F_S`.
- `lf_run`, `lf_byte`: an `LD_F` phase in closed form; its bytes are the window at the entry.
- `li_run`, `li_idx0`, `fs_cmd`: an `LD_I` phase, its indices, and the start with the digest's outputs at the exit.
- `dig_hold`: an idle digest without a command keeps its state (up to the latch and the done pulse).
- `phF`, `fcmds_pre_blocks`: FORS's commands are a prefix of the phase blocks.
- `fcmdpre_feed`: `FBlkPre` -> `FCmdPre`.
- `fv_dec`, `fv_s`, `fv_out`, `fv_smem`, `fv_regs`, `fv_next`, `fv_same`: the tenth view (kernel `rfl`).
- `dig_outs`: the digest's `tree0`, `leaf0`, index bits as functions of its state.
- `top_fOK`, `top_ffeed`: the generated top satisfies `FOK` and `FFeed`.
- `cg_q`, `dE_extG`, `fR_G`: the closed run with FORS is FeedClosed's run on `extG`; same offers; FORS's run.
- `ded_fOK_G`, `ded_ffeed_G`, `ded_fwired_G`, `ded_fRunOK_G`: the closed model's FORS conditions by construction.
- `pk_form`, `pk_compat_of`: phase kinds and attempt count from the digest outcomes; compatible under `BPre8`.
- `ent_last`, `nT_eoff`: the attempt of an `LD_I` entry and its `nT` from the offers.
- `exits8_st`: equal digest states at matched exits of `D_W`.
- `fblkpre_of`: `EPre` + `DCmdPre` + `FWinPreK` -> `FBlkPre`.
- `lf_att`, `fwin_key`, `fwinpre_of`: the key bytes from `WinPre`; `WinPre` + `SWinPreK` -> `FWinPreK`.
- `fcmdpre_cg`, `fcmdpre_cgw`, `fcmdpre_cgs`: `FCmdPre` for the top vs the closed model (from `FBlkPre` / `EPre` +
  `FWinPreK` / `EPre` + `SWinPreK`).
- `top_fors_chain_cg`, `top_fors_chain_cgw`, `top_fors_chain_cgs`: FORS's chain, top vs closed model.
- `top_layer_chain_cg`, `layer_outcome_cg`: the layer forms with `fd` connected to FORS.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool` (the `decide +kernel` facts are checked by the kernel), no new axiom.

DISCHARGED this round: FORS's `fd` free in the closed model (now its own FORS's `doneR`, FORS on its own sponge);
`FCmdPre` as a hypothesis of FORS's chain, replaced by `EPre` + `SWinPreK`; the closed model's `h` / `nT` latches.

STILL ASSUMED / OPEN (precisely):
- `SWinPreK`: the 32 seed-buffer bytes `sM` from `sP` at the `k`-th `LD_F` entries. Deriving it from the external
  seed loads needs (a) a seed-buffer wiring condition in all states (`sP` advances at `idle & loadEn` and in `LD_F` /
  `LD_L` segment 1, `sM` written at `idle & loadEn` and at `SWP` with `wipeR`), (b) the `LD_L` phase in closed form
  (so that `sP` returns after each `LD_F` / `LD_L` phase), and (c) the clear-sweep of `sM` (`wipeR` held over a
  sweep entered by `clr`); not done.
- FORS's own result in the closed form (`f_result_loc` is stated for signal-level records; a value-stream restatement
  for the closed model's FORS, the public key at its `done` and the copy, not done).
- `LCmdPre` (the layer's command data; the layer's loads `lLd` / `lByte` / `lMLd` and `lLayer`, `lTree`, `lLeaf`,
  `lH`, `lCap`, `lRd` are still free in `ext`; the top drives them from `bMem` / `sMem` / `mCur` (FORS's public key or
  the root below), `lyR`, the digest's tree / leaf outputs, `hR` / `bkR`, `capR`, `aR`), the dedicated `CopySeq` /
  copy address (`rdAddr` 0 in the model), the output phase, a concrete layer request, liveness, `F`.
- `EPre` itself is the comparison hypothesis (scope: item 8).

### 15.26 Round 20: the seed windows (`SWinPreK`) derived from the external seed loads

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `SeedWin.lean`,
`TopSeedFeed.lean`, `SeedClosed.lean`, `SeedLive.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..."
builds them; every main theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake env lean`,
dependencies built): TopSeedFeed about 50 s (`top_sfeed`: case analysis on the generated lets), SeedWin about 5 s (the
`decide +kernel` facts over the 71 `LD_L` offsets and over `BitVec 5` x 32 included), SeedClosed about 4 s, SeedLive
about 3 s.

Task (reviewer, informal check of 15.25 accepted): derive `SWinPreK` (the 32 seed bytes at each `LD_F` entry): (1) the
window `swinL` is based at `sP`; show that `LD_F` and `LD_L` advance `sP` exactly 32 times in segment 1, so the pointer
returns, and reduce the window at each `LD_F` entry to the offer history on EACH SIDE INDEPENDENTLY (no equal layer
counts); (2) distinguish the wipe on clear from the normal sweep and keep the generated write order of a seed byte
offered with another command; (3) a seed-buffer wiring condition for all states, proved for the top and for the
closed model by construction, a seed window function of the external offers (like `mwin`) and `swinpre_of` from
`EPre`; the `FCmdPre` / FORS chain / layer forms without `SWinPreK`; (4) keep FORS's `rdAddr = 0` in the closed model
listed.

1. THE SEED-BUFFER WIRING CONDITION (SeedWin, `SFeed W E F G M wp`, for ANY sequencer; `G` = ForsFeed's `GS` (`sP`,
   `sM`), `M` = MemWin's `MS` (the sweep counter `sw`), `wp` = the wipe flag), in EVERY state: `sM` 0 and `wp` false at
   reset; `wp (t + 1)` = `cClr t ? true : (SWP && sw) ? false : wp t`; at `IDLE`, when the offer has `ld` (WHATEVER
   command comes with it), `sM` written with `ldD` at `sP` and `sP + 1`; at `SWP` `sP` held and `sM` written with 0
   at `sw[6:0]` ONLY when `wp`; in every other state `sM` held and `sP` advanced only in `LD_F` / `LD_L` with
   segment 1; the `LD_L` counters: restarted at the entry, segment ends 19 / 31 / 19 (`lvL`), step end at the end of
   segment 2. `sid_cmd`: the seed write at `IDLE` is the one the accepted-command record (`cmdAt`'s `ld` / `ldD`, via
   `SeqE`) names.
   `top_sfeed` (TopSeedFeed): the generated top satisfies it with `wp` = `wipeR` (`sMem` as `Signal.memState` of its
   generated port: address `isSWP ? swR[6:0] : 0 ++ sP`, data `isSWP ? 0 : loadData`, enable
   `idle & loadEn | isSWP & wipeR`; `sP <~ sN`; `wipeR <~ cmdClr ? 1 : (isSWP & sweepEnd) ? 0 : wipeR`; the generated
   `segR` / `cR` lines with `segLastV` in state 14; `fv_wipe0`: the reset value of `wipeR`, kernel `rfl`).
   `ded_sfeed_G` (SeedClosed): the closed model `cgR` satisfies it with `wp` = its `wp` register, by construction (its
   `sP` / `sM` / `wp` lines and FeedClosed's `segN` / `ccN` / `seF`), for any sponge definition, `ext`, `g`.
2. THE POINTER RETURNS (the reviewer's item 1; `ll_run`, `ll_ret`, `lf_ret`): an `LD_L` phase lasts 72 cycles
   (20 + 32 + 20; counters by `decide +kernel` over the 71 offsets), `sP` is `sP0 + min (r - 20) 32` at offset `r`;
   an `LD_F` phase (ForsFeed's `lf_run`) lasts 52 cycles, `sP` is `sP0 + (r - 20)`; in both the last step is in a
   segment other than 1, so at the exit `sP` has advanced exactly 32 times (`+ 32 = + 0` on 5 bits) and `sM` is
   unchanged.
3. THE TWO SWEEPS (the reviewer's item 2; `wp_off`, `wp_entry`, `normal_sweep`, `wipe_step`, `wipe_end`): `wp` is false
   outside `SWP`; a sweep entered from another state wipes exactly when it was entered by an accepted clear
   (`wp (t + 1) = cClr t`); the normal sweep (after a sign, an error, the reset: `wp` false) leaves `sM` and `sP`;
   in a wiping sweep every address below `sw` holds 0 and at its step `SWP -> IDLE` (`sw = 8191 > 127`) EVERY byte of
   `sM` is 0. (The message memory `mM` is cleared by every sweep, MemWin's `sweep_end`; the seed buffer only by the
   clear's.)
4. THE SEED WINDOW (`sStep`, `swin`): a fold over the external offer history `eoff` (MemWin; masked offers at `IDLE`):
   a clear gives the zero window; otherwise an offer with `ld` shifts its byte in (`spush`: the write at `sP` then the
   increment, so the 32 bytes from the new `sP` are the old ones from position 1 with the new byte last); other offers
   leave it. THE WRITE ORDER OF SIMULTANEOUS OFFERS is the generated one: the byte is written at `IDLE` whatever
   command comes with it; with a clear it is written and then wiped by the clear's sweep (zero window); a sign or a
   keygen offered with a seed byte is refused (`aSOk` / `aKg` require `!ld`; `ERR`, then a NORMAL sweep), so the byte
   stays in the window.
5. THE INVARIANT (`SP`, `SQ`, `sq`; for one configuration, nothing compared): outside `LD_F` / `LD_L`: `wp` false
   outside `SWP`; in a wiping sweep the swept addresses are 0 and the offer window is the zero window; otherwise the 32
   bytes of `sM` from `sP` are `swin (eoff W E t)`; in `LD_F` (resp. `LD_L`) the invariant holds at the step before the
   entry, at most 52 (resp. 72) cycles back, and carries to the exit by item 2 (`sp_hold`: no `IDLE` and no `SWP` in
   between, so the offers and `wp` are unchanged). Steps: `sp_idle` (offer / no offer, clear / no clear, with or without
   a seed byte), `sp_swp` (wiping / normal, end / not end), the phases, the other states (buffer held). Layer runs and
   their number play no role: an `LD_L` phase is one more phase that returns the pointer.
   `seed_entry`: at an `LD_F` entry `t0 + 1` (`LD_D -> LD_F` at `t0`),
   `swinL G (t0 + 1) = (List.range 32).map (swin (eoff W E (t0 + 1)))`.
6. TWO CONFIGURATIONS (`pent_att`, `swinpre_of`, `fwinpre_s`). `pent_att`: the `k`-th phase entries (both `LD_F`) below
   the bounds lie in attempts whose `RD -> LD_D` steps have the same index `j` in `ent` (phase kinds from `BPre8`,
   which follows from `DCmdPre`, as in ForsWin's `fwinpre_of`), and the offer history at each entry is the one at its
   attempt's `LD_D` entry (`ent_last`: no `IDLE` in between). `swinpre_of`: by `eoff_entry` both histories end with
   the `j + 1`-th accepted sign-OK offer, so `EPre` makes them equal (`eq_of_last`) and `seed_entry` on each side gives
   `SWinPreK`. Hypotheses: `SeqOK`, `SeqE`, `DFeed`, `MFeed`, `FFeed`, `SFeed`, `DigOK`, the digests' run contracts,
   `DCmdPre` (attempt alignment) and `EPre`. `fwinpre_s`: `FWinPreK` from `WinPre` + `EPre` (no `SWinPreK`).
7. THE FORMS (SeedLive; the reviewer's item 3). `swinpre_cg`: `SWinPreK` for the top vs the closed model on the live
   sponge from `EPre` alone (every condition discharged on both sides; `DCmdPre` from `EPre`, FeedLive's `dcmdpre_c`).
   `fcmdpre_cgx`: `FCmdPre (xfG ..) (fInAt (fI0 x)) B1 B2` from `EPre` alone; `top_fors_chain_cgx`: FORS in the top vs
   the closed model's FORS at port completions of the same rank (`FSim`, same requests, accepted pairs, received bytes)
   from `EPre` up to `d1 + 1` / `d2 + 1` and the matched completions only. The layer forms (`top_layer_chain_cg`,
   `layer_outcome_cg`, ForsLive) never assumed `SWinPreK`; their hypotheses stay `EPre`, `LCmdPre` up to the
   completions and the matched completions.
8. NOT CHANGED (the reviewer's item 4): FORS's copy read address `rdAddr` is 0 in the closed model (ForsClosed's stated
   deviation; the copy phase is not modelled and is not read by FORS's commands, its run contract or `FDedWired`).
   When the dedicated `CopySeq` is built it must drive `rdAddr` from the real address (the top's `aR`), including the
   registered read of the previous cycle and the read-valid `okR`; listed below.

Main theorems (one line each):
- `sid_cmd`: the seed write at `IDLE` is the accepted-command record's `ld` / `ldD`.
- `ll_run`, `ll_ret`: an `LD_L` phase in closed form (72 cycles); `sP` returns after 32 increments, `sM` unchanged.
- `lf_ret`: the same for an `LD_F` phase (52 cycles).
- `wp_off`, `wp_entry`, `normal_sweep`: `wp` only in `SWP`, set exactly by a clear; the normal sweep keeps the buffer.
- `wipe_step`, `wipe_end`: a wiping sweep clears the swept addresses; at its end the whole buffer is 0.
- `sq`: the seed invariant at every cycle.
- `seed_entry`: the 32 seed bytes at an `LD_F` entry are the window of the external offers (`swin`).
- `pent_att`: the `k`-th `LD_F` entries lie in attempts with the same `ent` index; their offer histories.
- `swinpre_of`: `SWinPreK` from `EPre` (+ the wiring conditions, `DCmdPre` for the attempt index).
- `fwinpre_s`: `FWinPreK` from `WinPre` + `EPre`.
- `fv_wipe0`, `top_sfeed`: the generated top satisfies `SFeed`.
- `ded_sfeed_G`: the closed model satisfies `SFeed` by construction.
- `swinpre_cg`, `fcmdpre_cgx`, `top_fors_chain_cgx`: the live forms, top vs closed model, from `EPre` alone.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool` (the `decide +kernel` facts are checked by the kernel), no new axiom.

DISCHARGED this round: `SWinPreK` (the seed windows at the `LD_F` entries), replaced by the seed-buffer wiring condition
`SFeed` (proved for the top and for the closed model) and `EPre`; so FORS's idle commands and FORS's chain for the top
vs the closed model need only `EPre` (and the matched completions for the chain).

FREE INPUTS of the dedicated side (unchanged from 15.24 / 15.25): in `ext` the commands and seed loads (`clr`,
`kgStart`, `signStart`, `loadEn`, `loadData`, `bIn`; compared by `EPre`), the copy end `cp` (no dedicated `CopySeq`),
the output `dlIn`, the layer's data inputs (`lLd`, `lByte`, `lMLd`, `lLayer`, `lTree`, `lLeaf`, `lH`, `lCap`, `lRd`);
in `g` the message bytes and the sign settings (`mLd`, `mB`, `bD`, `cap`, `h`, `nT`). Overridden (not free): `fd`
(FORS's `done`), `sw`, `se`, `df`, `dfl`, `ly2`, `rdL`, `rdI`, `rdB`.

STILL ASSUMED / OPEN (precisely):
- `LCmdPre` (the layer's command data; the layer's loads and settings are still free in `ext`).
- FORS's result as a value-stream form for the closed model (the public key at its `done`; `f_result_loc` is stated
  for signal-level records).
- The dedicated `CopySeq` / copy address and the output phase: `rdAddr` is 0 in the closed model; a `CopySeq` must
  connect it to the real address (`aR`), including the previous-cycle registered read and `okR`; `cp`, `dlIn` free.
- A concrete layer request; liveness; `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.27 Round 21: FORS's result at the `F_W` exits, and the closed model's FORS copy `CP_F` from its own copy address

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `ForsEv.lean`, `ForsFin.lean`,
`ForsExit.lean`, `CopyClosed.lean`, `CopyAgree.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds
them; every main theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake build`, dependencies built):
ForsEv about 4 s, ForsFin about 2 s, ForsExit about 3 s, CopyClosed about 5 s, CopyAgree about 3 s. (A first version of
ForsFin took 5.5 min in the kernel: comparing `fr_curR (nrm (R x (f + 1)))` with `fr_curR (R x (f + 1))` by
definitional unfolding lets the kernel unfold the run at a successor index into FORS's whole step; `nrm_parts` states
the projections for state variables, so the comparison never sees a run.)

Task (reviewer, informal check of 15.26 accepted): (1) align FORS's result at the `F_W` exits, in order, from the history
before each exit only (no later `LCmdPre`): both sides' FORS in matching state at the exit, and at FORS's `done` the
public key outputs, `okR`, the signature memory `Msig` and the cumulative completion count; (2) connect the closed
model's FORS `rdAddr` to a real copy address (`aR` from its sequencer, like the top) and show that the bytes copied in
`CP_F` agree, each the previous-cycle `Msig` at the address gated by `okR` at use, on both sides, without the later
`LCmdPre`; the closed model's copy feeder by construction.

1. FORS AT ITS COMPLETIONS (ForsEv, ForsFin; value-level, any two FORS runs with the run contract `FRunOK`). A FORS
   completion is the cycle `f` in state `FE` (33); `f + 1` is idle with `doneR` (`doneR_succ`). It is not a port
   `done`: after the last hash `done` FORS runs non-hash steps (copy / write / `FE`) before going idle, so `f_chain`
   (port dones of the same rank) does not reach it. EVENTS are port `done`s and `FE` cycles (`fev`; disjoint:
   `dn_notFE`, a port `done` needs a running request, which is a W state). `fnext_ev`: from `FRel` (ForsChain: equal
   states up to `nrm`, no request, equal command / port / request lists, equal port-done count) at `t1` / `t2` to the
   first events `e1` / `e2` at or after them: `FRel` after the events and the same kind. Cases: an event at a boundary
   is an `FE` (no request runs there), and `nrm` carries the state, so an `FE` on one side is one on the other; a hash
   launch makes the next event a port `done` (the request waits, `win_wait`; a W state is not `FE`) and is
   `fnext_req`; idle steps with / without commands and busy non-hash steps as in `fnext_req`. `fev_key`: at events of
   the same rank (`nev`), by strong induction over the previous event. `f_fin`: at `FE` cycles of the same rank among
   the completions (`nfe`, the number of earlier completions): if the event ranks differed, say `nev x1 f1 < nev x2 f2`,
   the run 2 event of rank `nev x1 f1` (`cnt_rank`) is matched to `f1` by `fev_key`, so it is an `FE` cycle `g2 < f2`,
   and since the events are the port dones plus the completions (`nev_split`) and `FRel` carries the port-done count,
   `nfe x2 g2 = nfe x1 f1 = nfe x2 f2`, contradicting `g2 < f2` (`rank_le`, both directions). `f_fin_loc`: the idle
   commands compared only up to `B1 > f1`, `B2 > f2` (`FCmdPre`, the truncation `ftr` of ForsLoc). `f_fin_res`: at
   `f + 1` both show `doneR`, `FSim`, the same `fOutsS` (busy, done, stage, the public key `pkLo` / `pkMid` / `pkHi`
   gated by `okR`, `rdOk`), `Msig`, `okR`, `nTR`, `fndone`, requests, accepted pairs and received bytes.
2. THE `F_W` EXITS (ForsExit; any sequencer `W` with `SeqOK` reading FORS by `FOK`). `isExit W t` = `st = 11` and `fd`;
   `exit_iff`: an exit at `t + 1` is exactly an `FE` cycle at `t` (`fd` = `doneR`; FORS busy only in `F_W`,
   `fors_inv`; the `FE` cycle has no `doneR` itself, so the sequencer is still in `F_W` at `t + 1`); no exit at 0.
   `nexit_succ`: the exits up to and including `T` are the completions before `T`, so the `k`-th exits are the `k`-th
   completions plus one. `nT_fw` (with `FFeed`): in `F_W` the sequencer's latched `nT` is FORS's `nTR` (FORS latches
   `nTIn = nT` at its idle start in `F_S`; `nT` changes only at an accepted sign command, which is in `IDLE`; FORS's
   `nTR` is held while busy). `f_exit_res`, `nT_exit`: two sequencers at their `k`-th exits `t1` / `t2`, with
   `FCmdPre` up to `t1` / `t2` (the commands strictly before the exits): item 1's results at the exits, and equal `nT`.
   `top_fors_exit_cgx`: the top vs the closed model `cgR (liveSponge F) ext g` from `EPre` up to the exits alone
   (SeedLive's `fcmdpre_cgx` with the bounds at the exits): FORS in the closed model (`R (xfG ..) t1`) and in the top
   (`fState (fI0 x) t2`) are `FSim`, both show `doneR`, the top's seven FORS output signals (`fOuts (fU (fI0 x)) t2`:
   public key, `rdOk`, ...) are the closed FORS's `fOutsS`, and `Msig`, `okR`, `nTR`, `fndone`, requests, accepted
   pairs, received bytes and the sequencers' `nT` agree. No `LCmdPre`, no input after the exits, no matched-completion
   hypothesis other than the exit rank.
3. THE CLOSED MODEL'S COPY FEEDER (CopyClosed, `ccR sp ext g`; any sponge definition, `ext`, `g`). ForsClosed's `cgR`
   plus the generated top's copy registers, stepped from the same sequencer state: `aR` (0 on a state change, `+ 1` in
   `CP_F` / `CP_L` after `kph = 3`; `kph` is FeedClosed's register, the top's `kphR`), `lenR` (`fLenV nT` when the
   sequencer sees FORS's `done` in `F_W`, else held) and `dsig` (FORS's sig read latch: `Msig` at `aR` of the cycle
   before). The sequencer's copy end in `CP_F` is the generated `cpEnd = kph3 && aR + 1 == lenR` (`cpEndC`), fed back
   as `cp` while in `CP_F` (`setCp`; outside `CP_F` the external `cp` passes unchanged, so `CP_L`'s copy end stays
   free). The closed component IS `cgR sp (extC sp ext g) g` (`cc_c`; the offers are unchanged, `dE_extC`), so every
   earlier closed-model theorem, and item 2, apply with `ext := extC sp ext g`. THE MODEL'S FORS reads at
   `rdAddr = aR`: its input stream is `xfC` (ForsClosed's `xfG` with `rdAddr := aR`), its state `fCC` (the closed
   FORS's registers and memories with the latch `dsig`), and `fCC_run`: `R (xfC ..) t = fCC .. t` (`fP_rd`, kernel
   `rfl`: the sig latch is the only part of FORS's step that reads `rdAddr`, and no part of the step reads the sig
   latch; so `cgR`'s internal FORS, still stepped with `rdAddr = 0`, differs from the model's FORS only in that latch,
   which feeds nothing but `rdData`, `fCC_G`). The copy writes `wEnC` = `kph = 3` in a copy state (the top's `wEn`)
   with data `wDataC` = FORS's `rdData` = `okR ? Dsig : 0` (`fRd`, the generated output, ForsResult `f_outs`) in `CP_F`.
   Proved by construction: `cpC_addr` (`m` cycles into a copy stretch `kph = m % 4`, `aR = m / 4`; `cp_addr_g` for any
   counters with the copy lines), `cpC_stretch` (entered with `lenR = L >= 1`: `4 L` cycles in `CP_F`, then `LD_L`),
   `cpC_use` (at a write cycle `u`: the address `aR(u)` was FORS's `rdAddr` at `u - 1` in `CP_F`, and the byte is
   `Msig` AT `u - 1` at that address, gated by `okR` AT `u`, by `f_sig_latch` on the model's FORS run), `cpC_wlist`,
   `fors_copy_g` (after an `F_W` exit only `CP_R` / `CP_F` until `LD_L`, for any sequencer with `SeqOK`), `cpfC_seq`
   (after the exit at `d` with `nT <> 0`, the bytes written over the `CP_F` stretch are FORS's `Msig` AT `d` at
   addresses `0 .. L - 1` gated by `okR` AT `d`, `L = fLenV nT`; FORS idle and given no command from `d` on: `start` /
   `loadEn` / `loadIdxEn` are `F_S` / `LD_F` / `LD_I`).
4. THE COPY, TOP vs CLOSED MODEL (CopyAgree). `closed_copyseq_fors`: the closed model's `CP_F` satisfies CopyLen's
   `CopySeq` (the statement `top_copyseq_fors` proves for the top). `cpf_copy_agree`: at the `k`-th `F_W` exits `d1`
   (closed, sequencer `WC (liveSponge F) ext g`) / `d2` (top), with `EPre` up to the exits, `nTR <> 0` at the top's
   exit, and the `CP_F` entries `e1 + 1` / `e2 + 1` after them (no `LD_L` in between; the same hypotheses as the top's
   `cpf_seq`): both stretches last `4 L` cycles (`L = fLenV nTR`; the closed `nT` is the top's `nTR` at the exits by
   `nT_exit` and `top_nTR`), both are left to `LD_L`, and the byte lists written over them are EQUAL (`copyseq_eq`), the
   top's being FORS's `Msig` at its completion at addresses `0 .. L - 1` gated by `okR` there.

Main theorems (one line each):
- `cnt_rank`, `nev_split`: counting; the events are the port dones plus the completions.
- `fnext_ev`: from `FRel` to the next events, `FRel` after them, same kind.
- `fev_key`, `rank_le`, `f_fin`, `f_fin_loc`: `FRel` after completions of the same rank (localized commands).
- `nrm_parts`, `doneR_succ`, `f_fin_res`: FORS's result at the cycle after the completions.
- `exit_iff`, `nexit_succ`, `exit_fe`: `F_W` exits are FORS completions plus one.
- `nT_fw`, `nT_exit`: the sequencer's `nT` is FORS's `nTR` in `F_W`; equal at matched exits.
- `f_exit_res`: FORS's result at the `k`-th exits of two sequencers.
- `top_fors_exit_cgx`: the same, top vs closed model, from `EPre` up to the exits.
- `cc_c`, `fCC_run`, `fCC_G`: the closed model with the copy registers; its FORS reads at `rdAddr = aR`.
- `cp_addr_g`, `cpC_addr`, `cpC_stretch`, `cpC_use`, `cpC_wlist`, `fors_copy_g`, `cpfC_seq`: the closed `CP_F` copy.
- `top_nTR`, `closed_copyseq_fors`, `cpf_copy_agree`: the copy, top vs closed model.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`
(`cnt_rank`, `cp_addr_g`: `[propext, Quot.sound]`). No `sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: FORS's result as a value-stream form for the closed model at the `F_W` exits (public key,
`okR`, `Msig`, completion count, from `EPre` before the exits); the closed model's FORS `rdAddr = 0` (now `aR` of its
own copy registers, with the registered read and `okR`) and its `CP_F` copy end (now the generated `cpEnd`); the
`CP_F` byte sequence of the top vs the closed model.

FREE INPUTS of the dedicated side (changed from 15.26): `cp` is now overridden in `CP_F` (`setCp`; free only outside
`CP_F`, i.e. `CP_L`'s copy end); otherwise as 15.26: in `ext` the commands and seed loads (`clr`, `kgStart`,
`signStart`, `loadEn`, `loadData`, `bIn`; compared by `EPre`), `cp` outside `CP_F`, the output `dlIn`, the layer's data
inputs (`lLd`, `lByte`, `lMLd`, `lLayer`, `lTree`, `lLeaf`, `lH`, `lCap`, `lRd`); in `g` the message bytes and the
sign settings (`mLd`, `mB`, `bD`, `cap`, `h`, `nT`). Overridden: `fd`, `sw`, `se`, `df`, `dfl`, `ly2`, `rdL`, `rdI`,
`rdB`, and `cp` in `CP_F`.

REMAINING HYPOTHESES of the main forms: `top_fors_exit_cgx`: `EPre` up to the exits, the two exits and equal exit
counts. `cpf_copy_agree`: in addition `nTR <> 0` at the top's exit (the profile ties `nTIn = 17`, `cpf_seq_profile`)
and the `CP_F` entries after the exits as hypotheses (as in the top's `cpf_seq`). The shared sponge's contracts
(`hS`, `hO`) for the top, as before.

STILL OPEN (precisely):
- `LCmdPre` (the layer's command data; the layer's loads and settings are still free in `ext`).
- `CP_L`: the closed model's layer copy (its `cp` is free outside `CP_F`, `lenR` is not set at `L_W`, the layer's
  `rdAddr` is not connected) and the dedicated output phase (`dlIn` free).
- A concrete layer request; liveness; `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.28 Round 22: `F_W` exit -> `CP_R` -> `CP_F` -> `LD_L` derived on both sides; the closed model's layer copy `CP_L`

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `CprFeed.lean`,
`TopCprFeed.lean`, `CopyFAgree.lean`, `CopyLay.lean`, `LayResX.lean`, `CopyLAgree.lean`. CI: the step "Build PQC
shared-sponge arbiter proofs ..." builds them; every main theorem prints its axioms. Build cost (measured,
`MEM=24G memlimit lake env lean`, dependencies built): CprFeed about 4 s, TopCprFeed about 26 s (`top_rfeed`: the
generated `segR` / `cR` lines), CopyFAgree about 18 s, CopyLay about 12 s, LayResX about 2 min (`layer_result_x`:
elaboration of the nested closed-model input streams; `maxHeartbeats 4000000`), CopyLAgree about 100 s.

Task (reviewer, informal check of 15.27: the `ccR`-over-`cgR` design accepted): (1) derive on both sides `F_W` exit ->
`CP_R` (20 cycles) -> `CP_F` entry, and with `nTR_profile` remove the `CP_F`-entry hypotheses and `nTR <> 0` from
`cpf_copy_agree`; this should also give the correspondence of the following `LD_L`; (2) `CP_L`: the layer's `Dsig`
latch is also read in `POP`, so do not simply generalize FORS's `fP_rd`; either show that a difference introduced by an
`IDLE`-time read is resolved before `POP`, or (preferred) pass the real `rdAddr` to the layer in the closed model from
the start; add the closed model's `CP_L` copy feeder (`cp` outside `CP_F`, `lenR` at `L_W`, the layer's `rdAddr`) by
construction, and show agreement of the `CP_L` copied byte sequences, top vs closed model, at matched layer completions
(existing layer result forms, no later results anticipated).

1. `CP_R` (CprFeed, TopCprFeed). `RFeed W F`: the `CP_R` (12) counters as generated (restart on entry, `+ 1` per
   cycle, segment end `segLastV 12 0 = 19`, last segment 0; the step end `se` = count 19 in segment 0). `cpr_run`: for
   any sequencer with `SeqOK` and `RFeed`, after an `F_W` exit at `d` the sequencer is in `CP_R` exactly over
   `d + 1 .. d + 20` and in `CP_F` at `d + 21`; `cpr_entry`: the same as the `CP_F` entry hypotheses of CopyLen /
   CopyClosed / CopyAgree with `e = d + 20`. `ded_rfeed_G`: the closed model (FeedClosed's generated `segN` / `ccN` /
   `seF`) satisfies it by construction; `top_rfeed`: the generated top does (its `segR` / `cR` lines and `stEnd`).
2. THE FORS COPY WITHOUT ENTRY HYPOTHESES (CopyFAgree). `after_exit`: for any sequencer with `SeqOK`, `RFeed`, `SFeed`,
   `CP_R` over `d + 1 .. d + 20`, `CP_F` from `d + 21`, and after a `CP_F` stretch of `4 L` cycles left to `LD_L`, the
   `LD_L` phase lasts 72 cycles and is left to `L_S` (SeedWin's `ll_run`). `cpf_copy_agree_p`: at the `k`-th `F_W` exits
   `d1` (closed `ccR (liveSponge F) ext g`) / `d2` (top), from `EPre` up to the exits, the exit rank and the profile's
   tied `nTIn = 17` (`nTR_profile`: `nTR = 17`, so `L = fLenV 17 = 3740`): `CP_R` over `d + 1 .. d + 20` and `CP_F` over
   `d + 21 .. d + 21 + 4 * 3740 - 1` on both sides, equal `CP_F` byte lists (FORS's signature memory at the top's exit,
   addresses `0 .. 3739`, gated by `okR` there), and THE FOLLOWING `LD_L` ALIGNED: entered at `d + 21 + 4 * 3740` on both
   sides, 72 cycles, then `L_S` at the same offset. (What the layer loads in `LD_L` is its command data, `LCmdPre`.)
3. THE LAYER'S READ ADDRESS (CopyLay; the reviewer's item 2, preferred option). The new closed model `cxR sp ext g`
   (state CopyClosed's `CC`) drives the layer's `rdAddr` with `aR[10:0]` AT EVERY CYCLE (`setX` overrides the external
   `lRd`; `lxX_rd`), as the top does. So the layer's sig latch `Dsig` is loaded exactly as in the top, including the
   reads while the layer is idle outside `CP_L` and the values that later reach `POP`; no argument about `IDLE`-time
   reads is needed. (Independently, the layer relation of the chain / result forms already ignores `rdAddr`: `lxn`
   zeroes it and `LSim` compares `Dsig` only in `POP`, so those forms hold with any read address.)
4. THE `CP_L` FEEDER BY CONSTRUCTION (CopyLay). `cxR` = `ccR` with the generated `cpEnd` fed back as `cp` in `CP_F`
   AND `CP_L` (outside the copy states the external `cp` passes unchanged), and `lenR` also set when the sequencer sees
   the layer's `done` in `L_W`: `lLenV lyR h` from the model's own `lyR` counter (FeedClosed's `c`) and latched `h`.
   `cx_cc`: `cxR` IS `ccR` on the input stream `extX` (same closed component, `aR`, sig latch at every cycle, same
   `lenR` in `CP_R` / `CP_F`, since every `F_W` exit overwrites the `L_W` setting before `CP_R`; `into12`, `into13`), so
   every CopyClosed / CopyAgree / CopyFAgree theorem applies with `ext := extX` (same offers, `dE_extX`).
   `cplX_seq`: after the model sees the layer's `done` in `L_W` at `c`, `CP_L` lasts `4 L` cycles,
   `L = lLenV lyR h >= 804` taken at `c`, is left to `LD_L` / `OUT`, and the bytes written (`wEnX`, `wDataX` = the
   layer's `rdData` in `CP_L`) are the layer's signature memory AT `c` at addresses `0 .. L - 1` gated by `okR` AT `c`
   (the layer idle from `c` on with no `start`; idle loads, still free in `ext`, change neither its signature memory
   nor `okR`, `l_idle_mem`).
5. THE LAYER RESULT FOR THE CLOSED MODEL (LayResX). `layer_result_m`: the result form (`LSim` and the register outputs
   `lOutR` at the result cycles, `RunAlign.top_layer_result_ra`) with only the outcome chain's hypotheses, by the same
   derivations the outcome chain uses (`KeyPairD`, `WinPre`, `DCmdPre`, `BPre8` at the result cycles; `BPre17` / `BPre`
   at the completions; the chain's equal command lists; `LCmdPre` extended by `lcmdpre_extend`; `BPre17` / `BPre` at the
   result cycles); it also returns the outcome, the equal command lists at `d1 + 1` / `d2 + 1` and compatible sequencer
   histories up to the result cycles. `layer_result_x`: for `cxR (liveSponge F) ext g`, every dedicated condition
   discharged.
6. THE `CP_L` COPY, TOP vs CLOSED MODEL (CopyLAgree). Matched layer completions as in the outcome / result forms (`d1` /
   `d2` with equal `lnd`, `e1` the closed result cycle, `e2 = d2 + (e1 - d1)` derived), with the closed layer's `done`
   at `e1`. THE RUN INDEX: `nrun_bout` (the `L_S -> L_W` count is the number of `L_W` exits plus one while in `L_W`);
   the `L_S -> L_W` count is the layer's start count (`nrun_lnst`), equal at `d1 + 1` / `d2 + 1` from the equal command
   lists and unchanged in `L_W` (`nrun_const`); so equally many `L_W` exits before `e1` / `e2`, and compatible histories
   in `L_W` with equally many exits are EQUAL (`shist_eq16`). THE LENGTH: `lyR` on both sides is the copy-end count since
   the sign command mod 4 (`lyX`, `lyR_top`), a function of the history (`lyc_hist`); `h` on both sides is a fold over
   the offer history (`h_eoff`), a function of the history (`eoff_of_shist`), both reset to 0 (the top's by kernel
   `rfl`, `fv_h0`), and the top's `lenR` reads the same `hR` (`hv_hR`, kernel `rfl`). `cpl_copy_agree`: equal
   `lLenV lyR h`, both `CP_L` stretches `4 L` cycles, and EQUAL byte lists (the layer's signature memory at the result
   cycle, gated by `okR` there; equal by `LSim` / `lOutR`), from `EPre` up to the result cycles and `LCmdPre` up to the
   completions only. `cpf_copy_agree_x`: item 2 for the same model `cxR` (its states and `wEnX` / `wDataX`).

Main theorems (one line each):
- `cpr_run`, `cpr_entry`: `CP_R` is `d + 1 .. d + 20` after an `F_W` exit, `CP_F` at `d + 21` (any sequencer, `RFeed`).
- `ded_rfeed_G`, `top_rfeed`: the closed model and the generated top satisfy `RFeed`.
- `after_exit`: `CP_R`, `CP_F`, then the 72-cycle `LD_L` and `L_S`, for any sequencer with `RFeed` / `SFeed`.
- `cpf_copy_agree_p`: exit -> `CP_R` -> `CP_F` -> `LD_L`, top vs closed model, equal `CP_F` bytes (`EPre`, `nTIn = 17`).
- `cx_cc`, `stX`, `lX_run`, `lxX_rd`, `cpX17`, `lyX`, `hX`: the model `cxR` is `ccR` on `extX`; layer reads `aR[10:0]`.
- `cplX_seq`: the closed model's `CP_L` stretch and bytes.
- `layer_result_m`, `layer_result_x`: the layer result form with the outcome chain's hypotheses; for `cxR`.
- `nrun_bout`, `nrun_const`, `eq_of_pre16`, `shist_eq16`, `h_eoff`: run index, equal histories in `L_W`, `h` fold.
- `hv_hR`, `fv_h0`, `top_hR`, `top_h0`: the top's `hR` (kernel `rfl`).
- `cpl_copy_agree`: the `CP_L` copy, top vs closed model, at matched layer completions.
- `cpf_copy_agree_x`: the FORS copy for the same closed model `cxR`.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: the `CP_F` entry hypotheses and `nTR <> 0` of `cpf_copy_agree` (now `EPre`, the exit rank and
the profile's `nTIn = 17`); the closed model's layer `rdAddr` (now `aR[10:0]`), its `CP_L` copy end (generated `cpEnd`)
and its `L_W` length (`lLenV lyR h`); the `CP_L` byte sequence of the top vs the closed model.

FREE INPUTS of the dedicated side (model `cxR`; changed from 15.27): in `ext` the commands and seed loads (`clr`,
`kgStart`, `signStart`, `loadEn`, `loadData`, `bIn`; compared by `EPre`), `cp` outside the copy states (passed
unchanged there), the output `dlIn`, the layer's data inputs `lLd`, `lByte`, `lMLd`, `lLayer`, `lTree`, `lLeaf`, `lH`,
`lCap`; in `g` the message bytes and the sign settings (`mLd`, `mB`, `bD`, `cap`, `h`, `nT`). Overridden: `fd`, `sw`,
`se`, `df`, `dfl`, `ly2`, `rdL`, `rdI`, `rdB`, `cp` in `CP_F` and `CP_L`, `lRd`.

REMAINING HYPOTHESES of the main forms: `cpf_copy_agree_p` / `_x`: `EPre` up to the exits, the two exits and equal exit
counts, `nTIn = 17`. `cpl_copy_agree`: `EPre` up to the result cycles, `LCmdPre` up to the completions `d1 + 1` /
`d2 + 1`, the matched completions (`lDn` at `d1` / `d2`, equal `lnd`), the closed run's end (`d1 < e1`, idle at `e1`,
not idle and no completion over `d1 + 1 .. e1 - 1`) and the closed layer's `done` at `e1`. The shared sponge's
contracts (`hS`, `hO`) for the top, as before.

NOT STATED: that the two `CP_L` stretches are left to the same state (`LD_L` vs `OUT`); both are left to one of the two
(`cplX_seq`, `cpl_seq`).

STILL OPEN (precisely):
- `LCmdPre` (the layer's command data; the layer's loads and settings are still free in `ext`).
- The dedicated output phase (`dlIn` free; `kph` holds in `OUT` in the closed model).
- A concrete layer request; liveness; `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.29 Round 23: the `CP_L` copy with its exit and the layer counter

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `CopyLExit.lean`. CI: the step
"Build PQC shared-sponge arbiter proofs ..." builds it; every main theorem prints its axioms. Build cost (measured,
`MEM=24G memlimit lake env lean`, dependencies built): about 50 s.

Task (reviewer, informal check of 15.28 accepted; small follow-up): `cpl_copy_agree` drops both sides' exit
disjunctions and the local equal counter; state a form that keeps them: both sides leave `CP_L` to `LD_L`, or both to
`OUT`, plus the equal layer counter at the `CP_L` stretch (the length `lLenV lyR h` alone cannot tell `lyR = 0` from
`lyR = 1`), without later `LCmdPre` or `BPre17`.

1. GENERIC (`cpl_keep`, `cpl_exit`; any sequencer with `SeqOK` and `LyOK`). After an `L_W` exit at `c` (state 16 at
   `c`), `n >= 1` cycles of `CP_L` over `c + 1 .. c + n` and a state other than `CP_L` at `c + 1 + n`: `lyc` is the same
   at `c` and at the last `CP_L` cycle `c + n` (no sign command outside `IDLE`, `sgn_off`; no copy end before the last
   cycle, since in `CP_L` the state changes exactly at a copy end, `cp17_iff`; the last copy end counts only from
   `c + n + 1`), so the flag at the last cycle is `lyc c % 4 = 2` (`LyOK`) and the state at `c + 1 + n` is `OUT` (18)
   if `lyc c % 4 = 2`, else `LD_L` (14) (`cp17`). Only cycles up to `c + 1 + n` are used.
2. EQUAL COUNTS (`cpl_lyc_x`). At matched layer completions (the hypotheses of `cpl_copy_agree`): `lyc` equal at the
   result cycles `e1` / `e2 = d2 + (e1 - d1)` (`lyc_hist` and the equal histories in `L_W`, `shist_eq16`; the same
   derivation as inside `cpl_copy_agree`), with both sequencers in `L_W` and both layers `done` there.
3. `cpl_copy_agree'`. `cpl_copy_agree`'s conclusion, plus: the closed model's `lyR` equals the top's at the result
   cycles, `lyc` equal there, `lyc` unchanged up to the last `CP_L` cycles `e1 + 4 L` / `e2 + 4 L`, and either both
   sides are in `OUT` at `e1 + 1 + 4 L` / `e2 + 1 + 4 L` with `lyc % 4 = 2`, or both in `LD_L` there with
   `lyc % 4 <> 2`. The closed side's `LyOK` is FeedClosed's `ded_lyOK_F` (the model's flag is its own counter), the
   top's `top_lyOK`.

Main theorems (one line each):
- `cpl_keep`: `lyc` unchanged from the `L_W` exit to the last `CP_L` cycle (any sequencer, `SeqOK`).
- `cpl_exit`: `CP_L` is left to `OUT` iff `lyc % 4 = 2` at the `L_W` exit, else to `LD_L` (`SeqOK`, `LyOK`).
- `cpl_lyc_x`: equal `lyc` at matched layer result cycles, top vs closed model `cxR`.
- `cpl_copy_agree'`: the `CP_L` copy with equal `lyR` / `lyc` and the same exit state (`OUT` / `LD_L`) on both sides.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: 15.28's NOT STATED item (the two `CP_L` stretches are left to the same state); the equal layer
counter at the `CP_L` stretch is stated.

REMAINING HYPOTHESES of `cpl_copy_agree'`: those of `cpl_copy_agree` (15.28), unchanged. NOT DONE: the byte comparison
of `CP_R` (its timing is aligned over 20 cycles, 15.28 item 1); the following layer run (from `LD_L`) or the output
phase (from `OUT`); the items of 15.28's STILL OPEN.

### 15.30 Round 24: from the `CP_L` exit to the next layer run (chain over the three layers), and the output phase

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `CopyLNext.lean`,
`TopOutView.lean`, `OutPhase.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main
theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake env lean`, dependencies built): CopyLNext about
3 min 20 s (two uses of `cpl_copy_agree'`; `maxHeartbeats 4000000`), TopOutView about 25 s (kernel `rfl` against the
generated top), OutPhase about 17 s.

Task (coordinator; reviewer's informal check of 15.29 accepted, with a follow-up): (1) from `LD_L` after a `CP_L`
exit to 14, the 72-cycle `LD_L` phase and `L_S` on both sides at the same offsets, and a chained theorem over the layer
index (the `k`-th layer run of the same sign) without anticipating results decided after each bound; the reviewer's
follow-up: on both sides the count after the `CP_L` copy end is the entry value + 1 (needed for the next layer's
settings); (2) from `OUT` after a `CP_L` exit to 18: characterize the top's output phase and either prove agreement of
the byte stream or state precisely what the closed model lacks.

1. GENERIC (CopyLNext; any sequencer with `SeqOK`, plus `LyOK` / `SFeed` where named). `lyc_hold`: `lyc` is unchanged
   over cycles in neither `IDLE` nor `CP_L`. `cpl_succ`: after an `L_W` exit at `c`, `n >= 1` cycles of `CP_L` and a
   state other than `CP_L` at `c + 1 + n`, `lyc (c + 1 + n) = lyc c + 1` (the last `CP_L` cycle is a copy end, no
   sign command there). `cpl_next`: if moreover `lyc c % 4 <> 2`, `LD_L` covers `c + 1 + n .. c + n + 72`, `L_S` is at
   `c + 1 + n + 72` (SeedWin's `ll_run`), and `lyc` is `lyc c + 1` over the phase and at `L_S`.
2. ONE RUN TO THE NEXT, TOP vs CLOSED MODEL (`cpl_next_x`). The hypotheses of `cpl_copy_agree` are bundled as `RunH`
   (`LCmdPre` up to the completions, the matched completions, the closed run's end and `done`, `EPre` up to the result
   cycles). Conclusion: `cpl_copy_agree'`'s stretches, lengths (`cL = tL`) and equal byte lists, equal `lyc` at the
   result cycles; THE REVIEWER's COROLLARY: `lyc` at `e + 1 + 4 L` is the entry value + 1 on both sides (the same
   value), and both `lyR` registers there are `ofNat 2 (lyc + 1)` (closed: CopyLay `lyX`; top: `lyR_top`); and either
   both sides are in `OUT` with `lyc % 4 = 2`, or both run the 72-cycle `LD_L` phase and are in `L_S` at
   `e + 1 + 4 L + 72` (`SFeed`: SeedClosed `ded_sfeed_G` on `extC (extX ..)`, TopSeedFeed `top_sfeed`), with `lyc + 1`
   on both sides there.
3. THE CHAIN OVER THE LAYER RUNS OF ONE SIGN (`cpl_chain`). Runs `j = 0 .. K`, `K <= 2`, given by `d1 j`, `d2 j`,
   `e1 j`, each with its OWN `RunH` (only up to its own bounds); the count is 0 at the first closed result cycle
   (`lyc (e1 0) = 0`); run `j + 1` is the closed model's next run: `sX j = e1 j + 1 + 4 L_j + 72 < e1 (j + 1)` and the
   closed sequencer is in `L_W` over `sX j + 1 .. e1 (j + 1)` (a closed-model fact before run `j + 1`'s bound). For every
   `j <= K`: `lyc = j` on both sides at the result cycles (closed by induction with `cpl_next_x` and `lyc_hold`, top by
   the equal counts), both `lyR` registers `ofNat 2 j` (so the length `lLenV lyR h` and the layer index the next layer
   is given agree), equal `CP_L` length and byte lists; for `j < 2` both sides run `LD_L` and reach `L_S` at
   `e + 1 + 4 L + 72`, for `j = 2` both are in `OUT` at `e + 1 + 4 L`. Run `j`'s conclusion uses only run `j`'s
   hypotheses and, for the count, the earlier runs' `RunH` and the closed-model ordering before `e1 j`.
   The top's side of "the next run" is not assumed: the top's count follows from the equal histories at its own result
   cycle (`cpl_lyc_x`), so the top's `L_W` stretch between `L_S` and `e2 (j + 1)` is not needed.
4. THE TOP's OUTPUT PHASE (TopOutView, OutPhase). Kernel-`rfl` view of the generated top (`ov_regs`, `ov_next`,
   `ov_init`, `ov_comb`, `ov_mem`, `ov_same`, `ov_run`): the signature buffer `sigByte = Signal.memory wAddr wData wEn
   oaR` (registered read at `oaR`; written at `dR` in `CP_R` / `CP_F` / `CP_L`, zero in `SWP`), `oaR` (0 on a state
   change, + 1 on `outAcc`), `totR` (`dR + 1` at the last-layer copy end `CP_L & cpEnd & lyR == 2`), `outValidR`
   (in `OUT`: low on `outAcc`, else set by `outValidR | kph3`; low outside `OUT`), `outAcc = OUT & outValidR & outReady`,
   `outLastV = outValidR & (oaR + 1 == totR)`, `doneLast = outAcc & outLastV`, and the ports `outValid = outValidR`,
   `outData = outValidR ? sigByte : 0`, `outLast = outValidR & outLastV`. `out_step` (any `SeqOK`): in `OUT` the next
   state is `SWP` if `dl`, else `OUT`. `top_out`: over an `OUT` stretch `u + 1 .. u + n` (`u` not in `OUT`), with
   `Mb` = the buffer contents after the writes of cycles `<= u` (no buffer write in `OUT`): `outValid` low at the entry;
   `oaR` at `u + 1 + m` is the number `k` of bytes accepted over `u + 1 .. u + m`; THE ACCEPTED BYTES are `Mb` at
   addresses `0 .. k - 1` in order (a byte is shown only after `oaR` was stable for a cycle, so the registered read
   returns the current address); `totR` is constant; `outLast = outValid & (k + 1 == totR)`; the state goes to `SWP`
   exactly at the accepted byte with `k + 1 == totR`, else stays in `OUT`. `outReady` is a free external input.
5. THE CLOSED MODEL IN `OUT` (OutPhase `wx_dl`, `out_align`, `out_align_x`). The closed model `cxR` has NO signature
   buffer, no `oaR` / `totR` / `outValidR`, and its `kph` holds in `OUT`; its `dl` is `OUT & dlIn` with the EXTERNAL
   `dlIn` (`wx_dl`, by `rfl`). `out_align_x`: at the `OUT` branch of `cpl_next_x`, with `OPre` (the closed model's
   `dlIn` equals the top's `doneLast` over `n` cycles of the phase, the extended comparison of the output handshake),
   both stay in `OUT` up to the first `doneLast` and both are in `SWP` just after it, at the same offset. The byte
   stream cannot be compared: WHAT IS NEEDED is a closed output feeder by construction, as for the copies: the buffer
   (written as the top's in `SWP` / `CP_R` / `CP_F` / `CP_L` at a closed `dR`), `oaR`, `totR`, `outValidR` and the
   `OUT` branch of `kph`, with `outReady` as an external input compared by `OPre` (then `dlIn` is no longer needed);
   and, for equal buffer contents, the `CP_R` bytes (still open) besides the `CP_F` / `CP_L` byte lists (done) and the
   copy addresses `dR` on both sides.

Main theorems (one line each):
- `lyc_hold`: `lyc` unchanged outside `IDLE` / `CP_L` (any sequencer, `SeqOK`).
- `cpl_succ`: `lyc` after a `CP_L` stretch is the entry value + 1 (`SeqOK`).
- `cpl_next`: `CP_L` exit -> 72-cycle `LD_L` -> `L_S`, `lyc + 1` throughout, when `lyc % 4 <> 2` (`SeqOK`, `LyOK`, `SFeed`).
- `cpl_next_x`: one layer run to the next, top vs closed model: `lyc + 1` / `lyR` on both sides, `OUT` both or `L_S` both.
- `cpl_chain`: the layer runs 0 .. K (K <= 2) of one sign: count `j`, `lyR = j`, equal `CP_L` bytes, `L_S` / `OUT` aligned.
- `ov_regs`, `ov_next`, `ov_init`, `ov_comb`, `ov_mem`, `ov_same`, `ov_run`: the top's output registers / ports (kernel `rfl`).
- `stNext18`, `out_step`, `out_align`: `OUT` exits to `SWP` exactly at `dl`; two sequencers with the same `dl` agree.
- `memState_hold`: a memory without writes keeps its contents.
- `top_out`: the top's output stream = the buffer at the `OUT` entry, addresses `0 ..` in order, with `outLast` / exit at `totR`.
- `wx_dl`: the closed model's `dl` is `OUT & dlIn` (external).
- `out_align_x`: the output phase, top vs closed model, aligned in state under `OPre` (`dlIn` = the top's `doneLast`).

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: 15.29's NOT DONE "the following layer run (from `LD_L`)" (timing to `L_S` and the count; the
chain over the three layers of one sign); the reviewer's corollary (`lyc` + 1 after the copy end on both sides, with
the `lyR` registers); the top's output phase characterized; the closed model's output phase aligned in state under
`OPre`.

FREE INPUTS (changed from 15.28): the top's `outReady` (characterized in `top_out`, not compared); the closed model's
`dlIn` (compared to the top's `doneLast` by `OPre` in `out_align_x`); otherwise as 15.28.

REMAINING HYPOTHESES: `cpl_next_x`: `RunH` (= those of `cpl_copy_agree`). `cpl_chain`: `RunH` per run, `lyc (e1 0) = 0`
(the first run of the sign), the closed run order (`sX j < e1 (j + 1)`, `L_W` in between), `K <= 2`. `top_out`: the `OUT`
stretch. `out_align_x`: `RunH`, `lyc % 4 = 2`, `OPre` over the phase. The shared sponge's contracts (`hS`, `hO`).

NOT DONE: that the run after `L_S` actually reaches matched completions (`RunH` of run `j + 1`; it needs `LCmdPre`, what
the layer loads in `LD_L`); `lyc (e1 0) = 0` derived from the sign start; the closed output feeder and the byte-stream
comparison (item 5); the `CP_R` byte comparison.

STILL OPEN (precisely):
- `LCmdPre` (the layer's command data; the layer's loads and settings are still free in `ext`).
- The `CP_R` byte comparison (timing aligned, 15.28 item 1).
- The closed model's output feeder (item 5) and the byte-stream comparison.
- A concrete layer request; liveness; `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.31 Round 25: the `CP_R` bytes, the closed output feeder, and the output byte stream of one signature

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `TopRView.lean`,
`OutGen.lean`, `OutClosed.lean`, `TopOutFeed.lean`, `CprAgree.lean`, `OutHist.lean`, `OutSig.lean`, `OutAgree.lean`.
CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main theorem prints its axioms. Build cost
(measured, `MEM=24G memlimit lake env lean`, dependencies built): TopRView about 22 s (kernel `rfl` against the
generated top), OutGen about 5 s, OutClosed about 10 s, TopOutFeed about 23 s, CprAgree about 1 min 50 s, OutHist about
50 s, OutSig about 4 s, OutAgree about 12 s. (Two kernel pitfalls, avoided: unifying `?t + 1` with
`d + 21 + 4 * 3740 + 72 + 1` normalizes the offset to a literal and the kernel then unfolds `Nat.add` 15054 times, "deep
recursion"; and checking `dE (eX ..) g = dE (extO ..) g` by unfolding takes minutes. Explicit arguments, the rfl
lemmas `dE_extG` / `dE_extC` / `dE_extX` / `dE_extO` and `topW_st` by rewriting avoid both.)

Task (coordinator; reviewer's informal check of 15.30: `cpl_next_x`, `cpl_chain` accepted, with specifics): (1) the
`CP_R` bytes: what they are in the top, the same writes in the closed model, agreement at matched `F_W` exits from data
agreed before the bound; (2) a closed output feeder on top of `cxR` (buffer written at a closed `dR` as the top's in
`CP_R` / `CP_F` / `CP_L`, `oaR` / `totR` / `outValidR`, the `OUT` branch of `kph`, `outReady` external), all earlier
closed results still applying; (3) the output byte stream: buffer contents at the `OUT` entry after layer 2, equal
streams under equal `outReady`, ending in `SWP` together. Reviewer: (a) `hnext` constrains only the closed side; show
for the shared side too that from `L_S` to the next exit it is the same run with no other writes; (b) the buffer and
`totR` from the write sequence including `CP_R`; at the official profile `totR = 20 + 3740 + 904 + 904 + 1204 = 6772 <
8192` (13-bit index, no wrap); (c) from a common `outReady` stream, the accepted count, `outValid` / `outLast` and
`doneLast` agree, DISCHARGING `OPre`.

1. WHAT THE `CP_R` BYTES ARE (TopRView, kernel `rfl`). In `CP_R` (state 12, the 20 cycles after the `F_W` exit) the
   buffer is written (`wEn` = `SWP | CP_R | (CP_F | CP_L) & kph3`) at `wAddr = SWP ? swR : dR` with
   `wData = rR[159:152]`, and `rR` rotates left by one byte per cycle (`rR[151:0] ++ rR[159:152]`). `rR` is loaded at
   `D_W & found` with the digest's `rHi ++ rMid ++ rLo` (the randomizer `R`, 20 bytes big-endian; the digest's own
   `rR` register gated by `foundR`: `dig_r`, `dRS` of the digest state), cleared in `SWP`, else held. `dR` is 0 at
   `cmdSign` and + 1 at every buffer write outside `SWP`. So the 20 `CP_R` bytes are `R` from the digest at its found
   exit, most significant first (`rBytes`), at addresses `0 .. 19` (`dR = 0` from the sign command through `F_W`:
   `dr_zero`).
2. GENERIC (OutGen; any sequencer with `SeqOK`). `fnd_inv`: the `D_W -> LD_I` (found) exits before `T` are the `F_W`
   exits before `T` plus one while in `LD_I` / `F_S` / `F_W`; `exit_fnd`, `rr_exit`: an `F_W` exit `d` has a last found
   exit `c` (9 .. 11 in between) with as many found exits before `c` as `F_W` exits before `d`, and `rR (d + 1)` is
   `dRS` of the digest at `c` (`RRFeed`); `cpr_bytes`: the 20 `CP_R` writes are `rBytes (rR (d + 1))` (`RFeed`);
   `count_pos`, `cnt89`: in prefix-compatible `D_W` outcome lists, found exits of equal count sit at equal positions;
   `dr_zero` (`DRFeed`); `wr_buf`: a `Signal.memState`-shaped buffer written at a pointer counting the writes from 0
   holds, at addresses `0 .. L - 1`, exactly the `L <= 8192` written bytes; `out_agree` (`OutF`: the output registers
   as generated): two sequencers entering `OUT` with the same `totR = N` (`1 <= N < 8192`), buffers equal at
   `0 .. N - 1` and the same `outReady` stream have, at every offset up to the first `doneLast`, both `OUT`, equal
   `outValid`, `oaR` (`< N`), `kphR`, `outAcc`, `outLast`, `doneLast`, `outData`, and both `SWP` just after it.
3. THE `CP_R` BYTES, TOP vs CLOSED (CprAgree `cpr_agree`). At the `k`-th `F_W` exits, from `EPre` up to the exits only:
   the last found exits `c1` / `c2` have EQUAL digest states (found exits of equal count, `exit_fnd`; positions equal
   by `count_pos` in the outcome lists made compatible by `bpre8_of` from `DCmdPre` (FeedLive `dcmdpre_c`); ForsBlk
   `exits8_st`), both are in `CP_R` over `d + 1 .. d + 20`, and the 20 bytes are EQUAL, `rBytes (dRS ..)`.
4. THE CLOSED OUTPUT FEEDER (OutClosed; `coR sp ext g r`, `r` the external `outReady`). CopyLay's `cxR` with the
   generated output lines from the model's own state: `rR` (from `dRS` of its own digest), `dR` (0 at `cSignD`), the
   buffer `Mb` (enable / address / data as the top's: data `rR[159:152]` in `CP_R`, FORS's `rdData` in `CP_F`, the
   layer's `rdData` in `CP_L`, 0 at the sweep address in `SWP`), its registered read `rd` at `oa`, `oa`, `tot`, `ov`,
   and `kph` with the top's full line including the `OUT` handshake; the sequencer's `dl` is the model's own
   `doneLast` (`setO` overrides `dlIn`; `dlWO`). `co_x`: the closed component IS `cxR` on `extO`, so every earlier
   closed-model theorem applies with `ext := extO` (offers unchanged, `dE_extO`); `kph_eq`: outside `OUT` the model's
   `kph` is the component's, so its copy writes are CopyLay's (`wO_cpf`, `wO_cpl`). Feeder conditions by construction:
   `co_outF`, `co_rrfeed`, `co_drfeed`, `co_mem`, `co_cpr`, `co_tot`; for the top (TopOutFeed): `top_outF`,
   `top_rrfeed`, `top_drfeed`, `top_mem`, `top_cpr`, `top_tot`.
5. THE SHARED SIDE BETWEEN THE RUNS (OutHist; the reviewer's point (a)). `gap_gen`: two sequencers with equal
   histories at `a1` / `a2`, the same states over `a + 0 .. a + n`, the second changing state at its last step, and equal
   histories again at `b1` / `b2` where the first waits in `L_W` over `a1 + n .. b1`: then `a2 + n <= b2` and the
   second waits in `L_W` over `a2 + n .. b2` (the history length grows at every state change). Equal histories:
   `hist_eq_x` at matched result cycles (the step inside CopyLExit's `cpl_lyc_x`, stated), `hist_exit` at the matched
   `F_W` exits (from the run-0 equality: both prefixes of one history, with equal `F_W` exit counts, `eq_of_preS`).
   OutAgree `top_gaps`: the top is in `L_S` after the `CP_F` stretch's `LD_L` and after each `CP_L` stretch's `LD_L`
   and then stays in `L_W` up to its own next result cycle `e2 (j + 1)` (so no other state and no buffer write in
   between); the closed side's waits remain the closed run order hypotheses.
6. THE OUTPUT BYTE STREAM (OutSig, OutAgree `sig_out_agree`; the reviewer's (b), (c)). With the three runs' `RunH`, the
   closed run order (`hord0`: after the `CP_F` `L_S` it waits in `L_W` up to `e1 0`; `hnext` as in `cpl_chain`),
   `EPre` up to the `F_W` exits, the exit rank and `nTIn = 17`: `lyc (e1 0) = 0` is derived (`lyc_zero`: 0 from the
   sign command through `F_W`; no `CP_L` up to `e1 0`); over `d + 1 .. U` (`U` the last `CP_L` cycle) all states are
   12 .. 17 (`seg_states`); the write list is `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2` (`acc_whole`) and EQUAL on both
   sides; the buffer at the `OUT` entry `U + 1` at addresses `0 .. N - 1` IS that list on both sides (`side_buf`),
   `N = 20 + 3740 + L0 + L1 + L2 <= 7372`, and `totR = dR = N` on both (`side_tot`); with equal `outReady` streams from
   the `OUT` entries, `out_agree`'s conclusion (equal `outValid`, `oaR` (the accepted count, `< N`), `outAcc`,
   `outLast`, `doneLast`, `outData`; both `SWP` after the first `doneLast`). The closed `doneLast` is the model's own,
   so `OPre` is a conclusion, not a hypothesis. `profile_len`: with `hIn = 5` (`hR_profile`: `hR = 5` in a sign) the
   lengths are 904, 904, 1204 and `N = 6772`.

Main theorems (one line each):
- `rv_regs`, `rv_next`, `rv_init`, `rv_comb`, `rv_same`, `rv_run`, `dig_r`: the top's `rR`, `dR`, `wAddr`, digest `R` (kernel `rfl`).
- `fnd_inv`, `last_fnd`, `exit_fnd`: found exits vs `F_W` exits (any `SeqOK`).
- `rr_exit`, `cpr_bytes`: `rR` at an `F_W` exit is the digest's `R` at the last found exit; the 20 `CP_R` bytes.
- `count_pos`, `cnt89`: equal found counts give equal positions in compatible outcome lists.
- `dr_zero`, `wr_buf`: the write pointer is 0 through `F_W`; the buffer after a write sequence is the written list.
- `out_agree`: two output phases with equal buffers / `totR` / `outReady` emit the same stream and end together.
- `cpr_agree`: the `CP_R` bytes, top vs closed, at matched `F_W` exits, from `EPre` before them.
- `co_x`, `stWO`, `dlWO`, `kph_eq`: the closed output feeder is `cxR` on `extO`; its `dl` is its own `doneLast`.
- `co_outF`, `co_rrfeed`, `co_drfeed`, `co_mem`, `co_cpr`, `co_tot`, `wO_cpf`, `wO_cpl`, `wO_off`: its feeder conditions.
- `top_outF`, `top_rrfeed`, `top_drfeed`, `top_mem`, `top_addr`, `top_cpr`, `top_tot`, `top_off`, `top_wcp`: the top's.
- `hl_mono`, `no_change`, `hl_const`, `hl_same`, `gap_gen`, `eq_of_preS`, `nexit_bout`, `hist_exit`, `hist_eq_x`: histories.
- `seg_states`, `acc_whole`, `side_buf`, `side_tot`, `lyc_zero`: one signature's states, write list, buffer, `totR`.
- `run_facts`, `pre_facts`, `top_gaps`: per run / from the exit / the top between the runs, top vs closed.
- `sig_out_agree`: the buffer at the `OUT` entry and the output byte stream of one signature, top vs closed.
- `hR_profile`, `profile_len`: at the official profile `N = 6772`.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`
(`acc_add`: `[propext]`; `same_cp`, `same_run`: `[propext, Quot.sound]`). No `sorryAx`, no `Lean.ofReduceBool`, no new
axiom.

DISCHARGED this round: the `CP_R` byte comparison; the closed model's output feeder (buffer, `rR`, `dR`, `oaR`,
`totR`, `outValidR`, `kph`'s `OUT` branch); `OPre` (the closed `dlIn` is no longer an input: its `dl` is its own
`doneLast`, and the two `doneLast` streams are proved equal); the byte-stream comparison of one signature (buffer
contents at the `OUT` entry, `totR`, the stream under equal `outReady`, `SWP` together); the top's side of "the next
run" (`L_S` -> `L_W` up to its own next result cycle, from the histories); `lyc (e1 0) = 0` given the closed run order
to run 0; the profile's `totR = 6772`.

FREE INPUTS (changed from 15.30): the closed model's `outReady` stream `r` (compared to the top's `outReady` from the
`OUT` entries on, `hr`); the closed `dlIn` is no longer read. Otherwise as 15.28: in `ext` the commands and seed loads
(`clr`, `kgStart`, `signStart`, `loadEn`, `loadData`, `bIn`; compared by `EPre`), `cp` outside the copy states, the
layer's data inputs `lLd`, `lByte`, `lMLd`, `lLayer`, `lTree`, `lLeaf`, `lH`, `lCap`; in `g` the message bytes and the
sign settings. Overridden: `fd`, `sw`, `se`, `df`, `dfl`, `ly2`, `rdL`, `rdI`, `rdB`, `cp` in the copy states, `lRd`,
`dlIn`.

REMAINING HYPOTHESES: `cpr_agree`: `EPre` up to the exits, the two exits, equal exit counts. `sig_out_agree`: in
addition `nTIn = 17`, `RunH` for each of the three runs (`LCmdPre` up to each run's completions, the matched
completions, the closed run's end, `EPre` up to its result cycles), the closed run order (`hord0`, `hnext`: closed-model
facts before each run's bound) and equal `outReady` streams from the `OUT` entries (`hr`). `profile_len`: in addition
`hIn = 5`. The shared sponge's contracts (`hS`, `hO`).

STILL OPEN (precisely):
- `LCmdPre` (the layer's command data; the layer's loads and settings are still free in `ext`).
- The closed run order (`hord0`, `hnext`: that the closed model, after each `L_S`, waits in `L_W` up to the next
  matched result cycle; `lyc (e1 0) = 0` is reduced to it), and that the run after each `L_S` reaches matched
  completions (`RunH` of runs 1, 2).
- A concrete layer request; liveness; `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.32 Round 26: the layer's feeder (`LFeed`) on both sides, the `LD_L` stage of the command list, the first `LD_L` of a sign, and the accepted bytes of a completed output

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `LayFeed.lean`,
`TopLView.lean`, `TopLayFeed.lean`, `LayClosed.lean`, `LayStage.lean`, `OutDone.lean`, `LayFirst.lean`. CI: the step
"Build PQC shared-sponge arbiter proofs ..." builds them; every main theorem prints its axioms. Build cost (measured,
`MEM=24G memlimit lake env lean`, dependencies built): LayFeed about 5 s, TopLView about 6 s (kernel `rfl` against the
generated top), TopLayFeed about 26 s (`l_root`: kernel `rfl` of the layer's root outputs), LayClosed about 4 s,
LayStage about 3 s, OutDone about 7 s, LayFirst about 14 s.

Task (coordinator; reviewer's informal check of 15.31 accepted, with the note that 6772 is the buffer length and that
`outReady` may stay low forever): derive `LCmdPre` in the style of `DCmdPre` / `FCmdPre`: (1) what drives each layer
command input at `LD_L` / `L_S` in the top, kernel-`rfl` views, a layer-feeder condition the top satisfies; (2) a closed
model with a layer feeder driven from its own state (replacing the free `lLd` .. `lCap`), layered on `coR`, and the
condition for it; (3) extend the layer's command list one stage at a time (the first `LD_L` from the FORS result, each
next one from the previous layer's result), never using the current run's `RunH` for the current run's inputs; derive
`LCmdPre` up to each run's bound and restate `sig_out_agree` without it; (4) for completed runs: the accepted bytes at
the first `doneLast` are the 6772-byte buffer at the `OUT` entry (completion needs `outReady`). Done: items 1, 2, 4,
and of item 3 the generic stage, the instantiated stage (top vs closed model) and the first `LD_L` of a sign with part
of its entry data derived; NOT done: the rest of the entry data, the next `LD_L`s, `sig_out_agree` without `LCmdPre`.

1. WHAT DRIVES THE LAYER IN THE TOP (TopLView, kernel `rfl`): `start` = `isL_S`; `loadEn` = `layLd` = `LD_L & segR <> 2`;
   `mLoadEn` = `layMLd` = `LD_L & segR == 2`; `loadData` = `layByte` = `segR == 0 ? bMem : segR == 1 ? sMem :
   mCur[159:152]` (`bMem` registered read at `pN + 32`, `sMem` at `sN`: in `LD_L` segment 0 the 20 key-buffer bytes
   from `pP + 32`, segment 1 the 32 seed bytes from `sP`, segment 2 the 20 bytes of `mCur`); `layerIn` = `0 ++ lyR`;
   `treeIn` / `leafIn` = `treeL` / `leafL` (the digest's `tree0` / `leaf0` at `lyR = 0`, `tree1` / `leaf1` at
   `lyR = 1`, `0` / `leaf2` at `lyR = 2`, leaves masked by `mask5 = m5 hR` / `maskB = mB bkR`); `hIn` = `hL` =
   `lyR == 2 ? 0 ++ bkR : hR`; `attemptCap` = `capR`; `rdAddr` = `aR[10:0]` (15.28). `mCur` (slot 11): 0 in `SWP`,
   FORS's `pkHi ++ pkMid ++ pkLo` at `F_W & fors.done`, the layer's `rootHi ++ rootMid ++ rootLo` at `L_W & lay.done`,
   rotated by a byte in `LD_L` segment 2, else held (`lv_dec`, `lv_out`, `lv_regs`, `lv_next`, `lv_same`).
2. THE FEEDER CONDITION (LayFeed, `LFeed W D F G mc xD xf lx`, for ANY sequencer): the above as value-level
   functions of the configuration's signals (`treeOf`, `leafOf`, `hOf` of `lyB W t = ofNat 2 (lyc W t)`, the digest
   state, `G.h`, `D.bk`; `lbyteOf` of the segment, `pP`, `sP`, the buffers BEFORE the previous cycle's write and `mc`;
   `pkOfS` / `rootOfS` of FORS's / the layer's state), `pP` / `bM` on the entry into and inside `LD_L`, the segment
   counter restarted at `LD_L -> L_S`. `top_lfeed` (TopLayFeed; `dig_outs2`: the digest's `tree1` / `leaf1` / `leaf2`
   from its state; `l_root`: the layer's root outputs from its state) and `cl_lfeed` (LayClosed) prove it.
3. THE CLOSED MODEL WITH THE LAYER FEEDER (LayClosed, `clR sp ext g r`, state `CL` = OutClosed's `CO` + `mCur`):
   `setL` overrides `lLd`, `lMLd`, `lByte`, `lLayer`, `lTree`, `lLeaf`, `lH`, `lCap` from the model's own state (its
   segment counter, `pP`, `sP`, the previous buffer contents `pb` / `psM`, `mCur`, its counter `c`, digest state,
   latched `h`, `bk`, `cap`); `mCur` has the top's line from the model's own FORS and layer. `cl_o`: the closed
   component IS `coR` on `extL` (offers unchanged, `dE_extL`), so every earlier closed-model theorem (FeedClosed ..
   OutAgree) applies with `ext := extL sp ext g r`. The layer's data inputs are no longer free.
4. THE COMMAND LIST, ONE STAGE AT A TIME (LayFeed). `lisCmd_feed` / `lcmds_step`: with the layer busy only in `L_W`
   (`g_inv`), the layer accepts a command exactly at the `LD_L` / `L_S` cycles (an idle layer has no port request,
   `idle_noreq`; the record is `lcmdC` of the command inputs, `lxn_idle`). `lcmds_blk`: an `LD_L` phase entered at
   `t0 + 1` (72 cycles, `ll_run`) and its `L_S` add exactly the 73-command block `lblk lx t0`; `lcmds_quiet`: no
   command elsewhere. `lblk_data`: the block is `lblkD (entOf .. (t0 + 1))`, a function of the data AT THE ENTRY only
   (`pP`, `sP`, the two buffers, `mCur`, `lyR`, tree / leaf / height / attempt cap; these are held over the phase:
   `lyc_hold`, `dig_hold`, the settings change only at accepted commands). `lcmds_stage`: equal lists before two entries
   (no command in between) and equal blocks give equal lists after the two `L_S` cycles; `lcmdpre_after`: equal lists
   at `a1` / `a2` and no command of the first configuration over `[a1, b1)` give `LCmdPre` up to `b1` and ANY `b2`.
   LayStage `lcmds_stage_cl`: the same for the top vs `clR (liveSponge F) ext g r` with every wiring condition
   discharged (`lblk_top`, `lblk_cl`), the block hypothesis stated on the entry data.
5. THE FIRST `LD_L` OF A SIGN (LayFirst `first_stage_cl`). At the `k`-th `F_W` exits `d1` / `d2` (`EPre` up to the
   exits, the exit rank, `nTIn = 17`): both enter `LD_L` at `u = d + 21 + 4 * 3740` (`cpf_copy_agree_x`); `mCur` at the
   entries is FORS's public key at the exits on both sides (`mc_exit`, `mc_hold`) and the two keys are EQUAL
   (`top_fors_exit_cgx`: FORS's outputs at the exits from `EPre` before them); `lyR = 0` on both sides (`lyc_zero`,
   `lyc_hold`). With the command lists equal at `d + 1` (`hbase`: the commands of earlier signs) and the other entry
   data equal (`hkw` key-buffer window, `hsw` seed window, `htr` / `hlf` / `hhi` tree / leaf / height at layer 0,
   `hcp` attempt cap; `lblkD_congr` reads only these), the lists are equal after the two `L_S` cycles and `LCmdPre`
   holds up to any bound before the closed model's next `LD_L` / `L_S` (so up to run 0's completion bound when it waits
   in `L_W` up to its result cycle, `hord0`), with any bound of the top. Only data at or before the entries is used;
   no result of run 0 is anticipated.
6. THE ACCEPTED BYTES OF A COMPLETED OUTPUT (OutDone `sig_out_done`, item 4). Under `sig_out_agree`'s hypotheses
   (including `RunH` of the three runs, so still with `LCmdPre`), IF there is a first `doneLast` at offset `m` after
   the top's `OUT` entry `U + 1`: the top's accepted byte list over `U + 1 .. U + 1 + m` has exactly
   `N = 20 + 3740 + L0 + L1 + L2` elements (6772 at the profile, `profile_len`) and IS the buffer at the `OUT` entry at
   addresses `0 .. N - 1` = the write list `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2` = the closed model's buffer, and
   both are in `SWP` right after. Output completion is NOT claimed: `outReady` is free and may stay low forever.

Main theorems (one line each):
- `idle_noreq`, `lxn_idle`: an idle layer has no port request; its command record is `lcmdC` of its command inputs.
- `lisCmd_feed`, `lcmds_step`, `lcmds_quiet`: the layer's commands are exactly the `LD_L` / `L_S` cycles (`LFeed`).
- `w_into14`, `w_into15`, `w_st15`: `LD_L` entered from `CP_F` / `CP_L`, `L_S` only from `LD_L`, `L_S -> L_W`.
- `lcmds_blk`: one `LD_L` phase and its `L_S` add exactly their 73-command block.
- `lblk_data`: the block is a function of the entry data.
- `lcmds_stage`, `lcmdpre_after`: one stage for two configurations; `LCmdPre` from equal lists and a quiet stretch.
- `lv_dec`, `lv_out`, `lv_regs`, `lv_next`, `lv_same`: the top's layer-feeder lets and `mCur` (kernel `rfl`).
- `dig_outs2`, `l_root`, `lv_dec_at`: the digest's `tree1` / `leaf1` / `leaf2` and the layer's root from their states.
- `top_lfeed`: the generated top satisfies `LFeed`.
- `cl_o`, `dE_extL`, `cl_c`, `cl_q`, `cl_m`, `cl_lx`: the closed model `clR` is `coR` on `extL`; its components.
- `cl_lfeed`: the closed model satisfies `LFeed` by construction.
- `lblk_top`, `lblk_cl`, `lcmds_stage_cl`: the stage for the top vs the closed model.
- `lblkD_congr`, `mc_hold`, `mc_exit`: equal blocks from the read data; `mCur` held / FORS's key at an `F_W` exit.
- `first_stage_cl`: the first `LD_L` of a sign, top vs closed model (`mCur`, `lyR` derived; see item 5).
- `bv13_succ`, `sig_out_done`: the accepted bytes at the first `doneLast` are the `N`-byte buffer at the `OUT` entry.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: the free layer data inputs of the closed model (`lLd`, `lByte`, `lMLd`, `lLayer`, `lTree`,
`lLeaf`, `lH`, `lCap` are driven from its state in `clR`); the layer-feeder condition for the top and the closed model;
the reduction of `LCmdPre` to equal command lists before an `LD_L` entry plus equal entry data (one stage at a time);
at the first `LD_L` of a sign the `mCur` (= FORS's public key, equal on both sides) and `lyR` parts of the entry data;
the explicit statement that a completed output delivers exactly the `N` buffer bytes.

FREE INPUTS (changed from 15.31; model `clR`): in `ext` the commands and seed loads (`clr`, `kgStart`, `signStart`,
`loadEn`, `loadData`, `bIn`; compared by `EPre`), `cp` outside the copy states; the external `outReady` stream `r`; in
`g` the message bytes and the sign settings. Overridden (not free): `fd`, `sw`, `se`, `df`, `dfl`, `ly2`, `rdL`, `rdI`,
`rdB`, `cp` in the copy states, `lRd`, `dlIn`, and now `lLd`, `lByte`, `lMLd`, `lLayer`, `lTree`, `lLeaf`, `lH`, `lCap`.

REMAINING HYPOTHESES: `first_stage_cl`: `EPre` up to the exits, the exit rank, `nTIn = 17`, `hbase` (equal command
lists at the exits: the layer commands of earlier signs), the entry-data equalities `hkw`, `hsw`, `htr`, `hlf`, `hhi`,
`hcp` at the first `LD_L` entries, and the closed model's quiet stretch up to the bound. `lcmds_stage_cl`: equal lists
before the entries and equal entry data. `sig_out_done`: those of `sig_out_agree` and the first `doneLast` at `m`.
The shared sponge's contracts (`hS`, `hO`).

NOT DONE (precisely): the entry-data equalities at the first `LD_L` (key window: the 20 `bM` bytes from `pP + 32`,
which are the `LD_F` window's first 20 bytes of the same attempt (`fwin_key`) when `pP` returns, needs `pP < 20` and the
path `LD_F .. CP_F` on each side; seed window: SeedWin's invariant at the `CP_F -> LD_L` step and equal offer histories
at the two entries; tree / leaf: the digest states at the last found exits (equal, CprAgree) held to the entry;
`h` / `bk` / `cap`: folds over the offer history, equal histories at the entries); `hbase` (by an induction over the
signs, from the previous sign's last stage); the next `LD_L`s (`mCur` = the previous layer's root from `LSim` /
`lOutR` at the matched result cycles, `lyR` = `j` from `cpl_chain`, the windows unchanged); and so `sig_out_agree`
without `LCmdPre` is not restated.

STILL OPEN (precisely):
- `LCmdPre` for the runs of a sign: reduced to the entry-data equalities and `hbase` above (not derived).
- The closed run order (`hord0`, `hnext`) and runs 1, 2 reaching matched completions (`RunH` of runs 1, 2).
- A concrete layer request; liveness (in particular output completion needs `outReady`); `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.33 Round 27: the entry data of the first `LD_L` of a sign derived, `hbase` for the first sign, and the command lists from one `F_W` exit to the next

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `LayEnt.lean`,
`LayFirstE.lean`, `LayBase.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main
theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake env lean`, dependencies built): LayEnt about
6 s, LayFirstE about 7 s (one kernel `rfl`: the reset value of `capR`), LayBase about 13 s.

Task (coordinator; reviewer's informal check of 15.32 accepted: `first_stage_cl` does not anticipate, `sig_out_done`
OK): (1) `hbase`: empty lists at the first `F_W` exit; for later signs an induction from one exit to the next that
carries exactly the blocks really issued (no assumption of three successful layers); (2) the six entry equalities of
`first_stage_cl` (`hkw`, `hsw`, `htr`, `hlf`, `hhi`, `hcp`); (3) `first_stage_cl` with them discharged; if time
permits, the next `LD_L` stage. Done: (2), (3), (1) for the first sign, and for later signs the induction step with the
entry data of the later layer stages as its hypothesis; NOT done: those later stages' entry data (the next `LD_L`
stages), so `hbase` for later signs is not unconditional.

1. THE KEY-BUFFER HOLD CONDITION (LayEnt `KStep W F`): `pP` holds outside `RD`, `LD_D`, `LD_F`, `LD_L` and in `LD_F`
   outside segment 0; `bM` holds outside `SWP`, `RD`, `LD_D`. `top_kstep` (the generated `pN` / `bWE` lines, TopFdView's
   `fd_ptr` / `fd_mem`), `cl_kstep` (the closed model's `pInc` / `bWE`) (LayFirstE).
2. ONE CONFIGURATION AT AN `F_W` EXIT (LayEnt, any sequencer with `SeqOK`, `SeqE`, `DFeed`, `MFeed`, `FFeed`, `SFeed`,
   `DigOK`, the digest's run contract, `KStep`). `att_exit`: the last found exit `c` before the exit `d` (OutGen's
   `exit_fnd`), the `RD -> LD_D` step `v` of its attempt (ForsBlk's `inA_back`; it is the entry of `ent W c` with index
   `|boutS 8 W c|`, `pk_form`), the states: `LD_D` over `v + 1 ..` (112 cycles), `LD_F` (52), then only `D_S` / `D_W`
   up to `c` (the sequencer cannot re-enter `LD_D` / `LD_F` without `RD`), `LD_I` / `F_S` / `F_W` up to `d`.
   `kw_entry`: at a later cycle `u` reached without `SWP` / `RD` / `LD_D` / `LD_F` / `LD_L`, the 21 key-buffer bytes
   `bM` at `itn inc20 q pP + 32` (`q <= 20`) are the `LD_D` window's bytes `32 + q mod 20` of that attempt (`winAt F
   (v + 1)`): `pP` is back after the 20 `LD_D` / `LD_F` increments (`ptr_lt`, `itn20_20`, so also `q = 20` is `q = 0`),
   `bM` above 32 is not written after the `LD_D` entry. `seed_entryL`: at an `LD_L` entry the 32 seed bytes from `sP`
   are `swin (eoff W E u)` (SeedWin's invariant `sq` at the entry step, as `seed_entry` for `LD_F`). `cap_eoff`: the
   latched attempt cap is a fold over the offer history (`capL`, as CopyLAgree's `h_eoff` for `h`).
3. TWO CONFIGURATIONS (LayEnt `ent_first`): at their `k`-th `F_W` exits (`nexit` equal), from `EPre`, `DCmdPre` and
   `WinPre` up to the exits only, with `LD_L` entries `u` reached through `CP_R` / `CP_F` (states 12 / 13): the found
   exits `c1` / `c2` have the same rank (`bpre8_of`, `count_pos`, as CprAgree), so the digest states there are EQUAL
   (`exits8_st`); the digest is idle at a found exit and given no command until `u` (`dig_hold`), so tree / leaf at
   layer 0 agree (`treeOf_sim`, `leafOf_sim`; at `lyR = 0` the leaf does not read `bk`, the height is `h`); the
   attempts' `LD_D` entries have the same index (`|boutS 8 W c| = |ent W c| - 1`), so the offer histories there are
   EQUAL (`eoff_entry`, `eq_of_last`) and unchanged up to `u` (no `IDLE` in between): equal `h` (`h_eoff`, both reset to
   0), equal `cap` (`cap_eoff`, both reset to 0, the top's by kernel `rfl`, `top_cap0`), equal seed windows
   (`seed_entryL`); the key windows are the two `LD_D` windows' bytes 32 .. 51 of attempts with the same index, equal by
   `WinPre`. The offer histories at the two entries are part of the result.
4. THE SIX ENTRY EQUALITIES, TOP vs CLOSED MODEL (LayFirstE `first_ent_cl`): from `EPre` up to the exits, the exit rank
   and `nTIn = 17` only (`DCmdPre` / `WinPre` from `EPre`: FeedLive's `dcmdpre_c` / `winpre_c`; the timing from
   CopyLAgree's `cpf_copy_agree_x`): `hkw`, `hsw`, `htr`, `hlf`, `hhi`, `hcp` of `first_stage_cl` at
   `u = d + 21 + 4 * 3740`. (A pitfall avoided: passing `EPre .. (dE ext g) ..` where `dE (eLL ..) g` is expected
   makes the elaborator unfold the closed model; rewriting with the rfl lemmas `dE_extG`, `dE_extG1`, `dE_extC`,
   `dE_extX`, `dE_extO`, `dE_extL` first makes it take seconds.)
5. `first_stage_cle`: `first_stage_cl` with the six discharged.
6. THE FIRST SIGN (LayFirstE `no_lay_first`, `lcmds_first`, `first_stage_cl0`): before the first `F_W` exit no state
   12 .. 17 occurs (12 only from 11 with `fd`, i.e. an exit; 13 from 12; 14 from 13 / 17; 15 from 14; 16 from 15; 17
   from 16 (`into17`)), so with the layer busy only in `L_W` the layer's command list at `d + 1` is empty on both sides,
   and `first_stage_cl0` is the first stage of the first sign with `hbase` discharged as well.
7. FROM ONE `F_W` EXIT TO THE NEXT (LayBase). `lcmds_seg` (any sequencer with `SeqOK`, `LFeed`, `SFeed`, the layer
   busy only in `L_W`): between two cycles outside `LD_L` / `L_S` the command list grows by EXACTLY the blocks of the
   `LD_L` phases entered in between (`lents W a n`, the entry steps in `[a, a + n)`, in order; `lcmds_blk` per phase,
   `lcmds_quiet` elsewhere). No number of phases is assumed: a sign that fails or is aborted after its first or second
   layer contributes only the blocks it issued. `lcmds_next`: two configurations, equal lists at the starts, pairwise
   equal blocks of the same number of entries, equal lists at the ends. `first_blk_cl`: the blocks of the first `LD_L`
   phases after matched exits are equal (item 4, `mCur` = FORS's public key, `lyR = 0`; no `hbase`). `hbase_next_cl`:
   `hbase` at the `k`-th exits, the first blocks by `first_blk_cl`, and the entry data of the LATER `LD_L` phases from
   `u` up to the bound (`hlater`, with equal numbers of entries `hlen`) give equal lists at the bound. `next_stage_cl`:
   with the bound at the `k + 1`-th exits `e1` / `e2` (`u <= e`), the first stage of sign `k + 1`
   (`first_stage_cle`). By induction over the signs (base `lcmds_first`), `hbase` at every sign follows from `hlen` /
   `hlater` of the earlier signs, which are the next `LD_L` stages (not derived).

Main theorems (one line each):
- `cap_eoff`: the latched attempt cap is a fold over the external offer history.
- `seed_entryL`: at an `LD_L` entry the seed window is `swin` of the offers up to the entry.
- `att_exit`: the last found exit and the `RD -> LD_D` step of the attempt of an `F_W` exit, with the states between.
- `kw_entry`: the key window at a later cycle is the `LD_D` window's bytes 32 .. 51 of that attempt.
- `ent_first`: equal offer histories and the six entry equalities at the first `LD_L` after matched exits (generic).
- `pp6`, `top_kstep`, `top_cap0`, `cl_kstep`: `KStep` for the top and the closed model; the top's `capR` resets to 0.
- `first_ent_cl`: the six entry equalities of `first_stage_cl`, top vs closed model, from `EPre` up to the exits.
- `first_stage_cle`: `first_stage_cl` without the six entry equalities.
- `no_lay_first`, `lcmds_first`: no state 12 .. 17 and an empty layer command list up to the first `F_W` exit.
- `first_stage_cl0`: the first stage of the first sign with `hbase` and the entry data discharged.
- `lents_mem`, `lcmds_seg`, `LB_eq`, `lcmds_next`: the command list between two cycles outside `LD_L` / `L_S` block by block.
- `cl_busy`, `top_busy`: the layer busy only in `L_W` (closed model, top).
- `first_blk_cl`: equal blocks of the first `LD_L` phases after matched `F_W` exits.
- `hbase_next_cl`, `next_stage_cl`: `hbase` from one exit to a later bound; the first stage of the next sign.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: the entry-data hypotheses `hkw`, `hsw`, `htr`, `hlf`, `hhi`, `hcp` of `first_stage_cl`; `hbase`
for the first sign of a run (`nexit = 0` on both sides); the reduction of `hbase` for later signs to the entry data
of the later `LD_L` stages of the earlier signs (block by block, exactly the blocks issued).

REMAINING HYPOTHESES: `first_stage_cle`: `EPre` up to the exits, the exit rank, `nTIn = 17`, `hbase`, the closed
model's quiet stretch up to the bound (`hq1`), the sponge contracts (`hS`, `hO`). `first_stage_cl0`: the same without
`hbase` (first sign: `nexit = 0` on both sides). `hbase_next_cl` / `next_stage_cl`: in addition `hlen` (the same
number of `LD_L` entries between the first stage and the bound / the next exits) and `hlater` (equal entry data of
those later stages), and for `next_stage_cl` the order `u <= e` of the next exits.

NOT DONE (precisely): the next `LD_L` stages of a sign (`mCur` = the previous layer's root: `LSim` / `lOutR` at matched
result cycles needs `LCmdPre` up to the completions, which the stage gives only up to the closed model's next `LD_L`;
`lyR = j` from `cpl_chain`; the key / seed windows and tree / leaf / height at `lyR = 1, 2`: the windows should be
those of the first stage (an `LD_L` phase returns `pP` / `sP` and writes neither buffer: SeedWin's `ll_ret`, LFeed's
`run14`; `kw_entry` as stated excludes `LD_L` in between, so this needs a variant), the tree / leaf are the digest's
`tree1` / `leaf1` / `leaf2`, the height `bk` at layer 2); hence `hlen` / `hlater` and `hbase` for later signs are not
unconditional, and `sig_out_agree` without `LCmdPre` is not restated.

STILL OPEN (precisely):
- The next `LD_L` stages of a sign; `hbase` for later signs without `hlen` / `hlater`; `sig_out_agree` without
  `LCmdPre`.
- The closed run order (`hord0`, `hnext`) and runs 1, 2 reaching matched completions (`RunH` of runs 1, 2).
- A concrete layer request; liveness (in particular output completion needs `outReady`); `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.34 Round 28: the later `LD_L` stages of a sign block by block, `hbase` from one `F_W` exit to the next without `hlen` / `hlater`, and `sig_out_agree` without `LCmdPre`

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `LayNext.lean`,
`LayNextCl.lean`, `LaySig.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main
theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake env lean`, dependencies built): LayNext about
5 s, LayNextCl about 16 s, LaySig about 5 s.

Task (coordinator; reviewer's informal check of 15.33 accepted: "first" means the first `F_W` exit of a sign, not
necessarily of the first accepted sign; `hlen` / `hlater` were still the later-stage correspondence itself): (1)
between consecutive `LD_L` entries the key / seed windows stay those of the first entry; (2) derive each next block
from the previous layer's successful exit (`mCur` = its root at matched completions, `lyR = j`, tree / leaf / height
for layer `j`), using only results completed before its entry; (3) after a failed exit no further block until the next
`F_W`; (4) no circularity: do not assume `hlen` to get `RunH`, derive the stage count from the block-by-block
induction, discharge `hlen` / `hlater`, and if feasible restate `sig_out_agree` without `LCmdPre`. Done: all four, with
the remaining hypotheses listed below (the matched completions of each run and the closed run order).

1. `bk` (LayNext `bk_hist`, `bk_eq`). The layer reads `bk` at `lyR = 2` (`hIn = 0 ++ bk`, `leafIn` masked by
   `mB bk`). `bk` is the `b` of the last accepted keygen command, a fold over the accepted command history, which is a
   fold over the offer history (KeyHist's `hist_eoff`); equal offer histories and equal reset values (0 on both sides,
   the top's from TopHistView's `hv_run`) give equal `bk`.
2. ONE CONFIGURATION BETWEEN TWO `LD_L` ENTRIES (LayNext `ent_hold`, any sequencer with `SeqOK`, `LFeed`, `SFeed`,
   `MFeed`, `KStep`, `DigOK`, the digest's run contract and the settings' lines): from an entry `t0 + 1` through its
   72-cycle phase, `L_S`, then only `L_W` / `CP_L` up to `v`: `pP` is back (20 increments in segment 0, `pP < 20`,
   `itn20_20`), `bM` is unchanged (`LFeed.run14` in `LD_L`, `KStep.bm` elsewhere), the offer history, `h`, `bk`,
   `cap` are unchanged (no `IDLE`), the digest state is held (no digest command, `dig_hold`). The seed window at any
   `LD_L` entry is `swin` of the offer history (`seed_entryL`), so it is unchanged too. `mc_cpl`: `mCur` after a
   `CP_L` stretch is `rootOfS` of the layer at the `L_W` exit.
3. TWO CONFIGURATIONS (LayNext `PEq`, `peq_hold`, `blk_of_peq`, `dig_first`). `PEq` = the layer-independent part of
   the entry data equal: key windows, offer histories, `treeOf` / `leafOf` for EVERY layer index, `h`, `bk`, `cap`.
   `peq_hold` carries it from one entry pair to the next (item 2 on both sides); `blk_of_peq`: `PEq`, equal `mCur` and
   equal `lyR` give equal blocks. `dig_first`: at the first entries after matched `F_W` exits the digest states are
   `Sim` to the EQUAL states at the found exits of the same rank (LayEnt's argument, no longer specialized to
   `lyR = 0`), so tree / leaf agree for layers 1 and 2 as well (`tree1` / `leaf1` / `leaf2` read the same state).
4. AFTER A PHASE (LayNext `w_st16`, `no_lay_after`, `wait_back`, `lcmds_len_lt`, `quiet_of_eq`). From `L_W` the
   sequencer goes to `CP_L` on the layer's `done`, to the abort state 19 on its `fail`, else stays (`stNext`; commands,
   including `clr`, are taken only in `IDLE`, so nothing else interrupts a sign). From a state outside `CP_R` ..
   `CP_L` (12 .. 17) none of them occurs before the next `F_W` exit (12 only from an exit, 13 from 12, 14 from 13 / 17,
   15 from 14, 16 from 15, 17 from 16): after a failed run (19) or `OUT` (18) no layer command is issued until the next
   `F_W` exit. Equal command lists at `T <= T'` mean no `LD_L` / `L_S` in `[T, T')`; `L_W` at `b` and no `L_S` in
   `[a, b)` give `L_W` on `[a, b]`.
5. THE FIRST STAGE (LayNextCl `first_inv_cl`): at the `k`-th exits (`EPre` up to them, rank, `nTIn = 17`, `hbase`):
   entries at `u = d + 21 + 4 * 3740` from `CP_F`, equal lists at `u`, `PEqC` (= `PEq` for `clR` vs the top),
   equal `mCur` (FORS's public key), `lyc = 0` on both sides.
6. ONE STAGE (LayNextCl `stage_cl`). Input: the invariant at the `j`-th entries (equal lists before them, `PEqC`, equal
   `mCur`, equal `lyc`), the run's matched completions `RunM` (= CopyLNext's `RunH` WITHOUT `hext` (`LCmdPre`) and
   WITHOUT `hdone`), and the closed run order for THIS run (the closed model waits in `L_W` from just after its `L_S`
   up to its last completion `d1`, which is after the `L_S`). Output, in this order of dependence: (a) equal blocks
   (item 3) and equal lists after `L_S`; (b) `LCmdPre` up to `d1 + 1` / `d2 + 1` FROM these lists and the closed
   quiet stretch (LayFeed's `lcmdpre_after`), not assumed; (c) LayResX's `layer_result_x` (needs only (b) and
   `RunM`): `LSim` / `lOutR` at the result cycles, equal lists at the completions; (d) the top's completion is after
   its own `L_S` (else the `L_S` command would make the top's list at `d2 + 1` shorter than at `L_S + 1`,
   `lcmds_len_lt`), and the top waits in `L_W` from its `L_S` to its result cycle (`quiet_of_eq`, `wait_back`); (e) at
   the result cycle the layer shows `done` or `fail` (LayerRun's `first_idle_out`), so both sides go to 17 or both to
   19 (`layer_result_x`'s equal next state), with equal lists there; (f) after `done`: `RunH` holds, CopyLNext's
   `cpl_next_x` gives the two `CP_L` stretches and either both in `OUT` (`lyc = 2 mod 4`) or both enter `LD_L` at
   `e + 1 + 4 L`, where the invariant holds again: equal lists (quiet `L_W` / `CP_L`), `PEqC` (item 2 on both sides),
   `mCur` = the two layer roots, equal by `lOutR` (`root_out`), counts `+ 1`. The next block is a function of data at
   its own entry, which depend on results completed before it (the run's result cycle precedes the copy and the entry).
7. THE STAGES OF A SIGN (LayNextCl `sign_cl`, `hbase_next_cl2`, `next_stage_cl2`). Induction over the stages from the
   first one (the count is the stage index; at count 2 the copy end goes to `OUT`, so there are at most three); the
   number of stages is NOT assumed: at each stage the top enters `LD_L` exactly when the closed model does (item 6 (e),
   (f)), and after 19 / 18 neither side reaches 12 .. 17 before its next exit (item 4, `quiet_after`). Hypothesis on the
   runs (`Hrun`), per closed `L_S` cycle `s` in `[u + 72, E1)`: there are matched completions (`RunM`) whose closed
   completion is after `s` and for which the closed model waits in `L_W` from `s`. Result: with the next exits
   `E1` / `E2` (no exit in between, after the first entries), equal lists at `E + 1` (= `hbase` for sign `k + 1`) and
   `LCmdPre` up to the completions of EVERY layer run of the sign (any matched completions of any closed `L_S` there).
   `next_stage_cl2`: LayBase's `next_stage_cl` without `hlen` / `hlater`.
8. `sig_out_agree` WITHOUT `LCmdPre` (LaySig). `cl_sd`: a closed completion of a run is after its `L_S` (the layer is
   busy at a completion and up to the result cycle, and busy only in `L_W`). `runs_cl`: with `sig_out_agree`'s closed
   run order (`hord0`, `hnext`), `RunM` and the layer's `done` at the three closed result cycles, and `hbase`:
   `RunH` of all three runs (items 5, 6 run by run). `sig_out_agree_cl`: OutAgree's `sig_out_agree` for the closed
   model with the layer feeder (`clR` = `coR` on `extL`) with `RunH` replaced by `RunM` + `done` + `hbase`;
   `sig_out_agree_cl0`: for the first sign (`nexit = 0`), `hbase` discharged too. For a later sign `hbase` is
   `hbase_next_cl2` of the previous sign.

Main theorems (one line each):
- `bk_hist`, `bk_eq`: `bk` is a fold over the accepted command history; equal offer histories give equal `bk`.
- `ent_hold`: from an `LD_L` entry through `L_S`, `L_W`, `CP_L`: `pP`, `bM`, offers, `h`, `bk`, `cap`, digest held.
- `mc_cpl`: `mCur` after a `CP_L` stretch is the layer's root at the `L_W` exit.
- `w_st16`, `no_lay_after`, `wait_back`, `lcmds_len_lt`, `quiet_of_eq`: `L_W` step; no 12 .. 17 before the next exit.
- `peq_hold`, `blk_of_peq`, `dig_first`: the layer-independent entry data carried; equal blocks; digest for all layers.
- `root_out`, `top_bk0`: equal `lOutR` give equal roots; the top's `bk` resets to 0.
- `first_inv_cl`: the invariant at the first `LD_L` entries of a sign.
- `stage_cl`: one stage and its run: `LCmdPre` derived, same exit from `L_W`, the invariant at the next entries.
- `quiet_after`, `sign_cl`: no further stage after 18 / 19; the stages of a sign by induction.
- `hbase_next_cl2`, `next_stage_cl2`: `hbase` at the next exits and `LCmdPre` for every run of the sign; the next sign's first stage.
- `cl_sd`, `runs_cl`: a closed completion after its `L_S`; `RunH` of the three runs derived.
- `sig_out_agree_cl`, `sig_out_agree_cl0`: `sig_out_agree` for `clR` without `LCmdPre` (first sign: without `hbase`).

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`
(`bk_hist`: `[propext, Quot.sound]`). No `sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: LayBase's `hlen` / `hlater` (replaced by `Hrun`, a per-run hypothesis that does not mention
the other side's stage count); the entry data of the later `LD_L` stages (key / seed windows, tree / leaf / height for
layers 1, 2, `bk`, `cap`, `mCur` = the previous layer's root, `lyR = j`); the blocks issued after a failed run (none
until the next `F_W` exit); `LCmdPre` for the layer runs of a sign (derived stage by stage); `sig_out_agree`'s
`LCmdPre` (its `RunH` reduced to `RunM` + `done`), and for the first sign its `hbase`.

REMAINING HYPOTHESES: `hbase_next_cl2`: `EPre` up to the `k`-th exits, the exit rank, `nTIn = 17`, `hbase` at the
`k`-th exits, the next exits `E1` / `E2` (`isExit`, no exit in between, `u <= E`), `Hrun` (per closed `L_S` in the
sign: `RunM` and the closed model's wait in `L_W` up to the run's last completion, after the `L_S`).
`next_stage_cl2`: in addition `EPre` up to `E1` / `E2`, the rank at `E`, the closed quiet stretch `hq1`.
`sig_out_agree_cl`: `EPre` up to the exits, rank, `nTIn = 17`, `hbase`, `RunM` and `done` of the three runs,
`hord0` / `hnext`, `hr`; `sig_out_agree_cl0`: the same without `hbase`, with `nexit = 0`. The sponge contracts (`hS`,
`hO`).

STILL OPEN (precisely):
- The closed run order (`hord0`, `hnext`, the waiting part of `Hrun`) and the existence of matched completions for
  the runs (`RunM`: the top's completion with the same `lnd`, the closed result cycle, `EPre` up to the result
  cycles), i.e. runs 1, 2 (and 0) reaching matched completions; the `done` of the three runs in `sig_out_agree_cl`.
- `hbase` over all signs as one statement (an induction over the signs from `sig_out_agree_cl0` / `lcmds_first`
  with `hbase_next_cl2` as its step needs `Hrun` of every earlier sign; not stated).
- A concrete layer request; liveness (in particular output completion needs `outReady`); `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.35 Round 29: the matched completions of the layer runs derived from two completed runs, `Hrun`'s waiting part restricted to the first `L_W` exit, and `sig_out_agree` without `RunM`

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `LayRunPair.lean`,
`LayRunM.lean`, `LaySig2.lean`. CI: the step "Build PQC shared-sponge arbiter proofs ..." builds them; every main
theorem prints its axioms. Build cost (measured, `MEM=24G memlimit lake env lean`, dependencies built): LayRunPair
about 50 s, LayRunM about 4 s, LaySig2 about 230 s.

Task (coordinator; reviewer's informal check of 15.34 accepted: no anticipation of `hlen` / `hlater` / `LCmdPre`): weaken
the matched-completion hypotheses: (1) for two COMPLETED runs carry equal `lnd` at the run entries, derive equal `lnd`
at the exits (every run returning to idle has a port completion and a last one; `l_run_out`), hence the ranks of the
two last completions agree, and construct `RunM` instead of assuming it; (2) restrict `Hrun`'s waiting part to "up to
the corresponding first `L_W` exit" and keep the existence of that exit as a separate, explicit hypothesis (no
liveness claim); (3) restate `sig_out_agree_cl` / `sig_out_agree_cl0` with `RunM` replaced by these weaker hypotheses.
Done: all three.

1. TWO RUNS WITH THE LOCKSTEP'S TIMING (LayRunPair `l_run_half2`, `l_run_out2`). LayerRun's `l_run_half` /
   `l_run_out` with the timing exported: two runs started at `u1` / `u2` (idle, `start`) with EQUAL `lnd` there,
   busy up to their first idle cycles `e1` / `e2`, within the bounds of `LCmdPre` / `LKAgree`, have completions `d1`
   (the LAST completion of the first run: `run_dn` gives one, `lnd_last` the last) and `d2` with EQUAL `lnd`, and
   `d2 + (e1 - d1) = e2` (the leader's last completion has a counterpart inside the follower's run, `l_chain_loc`,
   then the lockstep `l_lock` up to the idle cycle). In the case where the second run leads, its counterpart in the
   first run is the first run's last completion (counting: `lnd e1 = lnd e2 = lnd d2 + 1`). Equal `lOutR` and `lnd`
   at the idle cycles.
2. THE SEQUENCER LEVEL (LayRunPair `run_pair_m`, `run_pair_x`). Two `L_W` stretches entered from `L_S` at `s1` /
   `s2` and left at their FIRST exits `c1` / `c2` (waiting over `(s, c]`, not in `L_W` at `c + 1`), `LCmdPre` and
   `EPre` up to `c1` / `c2`, EQUAL `lnd` at `s1` / `s2`: `BPre8` / `BPre17` / `BPre` / `LKAgree` up to the exits are
   derived exactly as in LayResX's `layer_result_m` (`keypaird_ext`, `winpre_ded`, `dcmdpre_top`, `bpre8_ext`,
   `bpre17_ext`, `bpre_ext`, RunHist's `lka_ext`); RunHist's `run_shape` gives the run on each side (its entry is the
   given `L_S`: the sequencer waits over `(s, c]`); `l_run_out2` gives `d1` (the closed run's last completion), `d2`
   (the top's completion of the same rank), `d2 + (c1 - d1) = c2`, the layer idle at `c1` / `c2`, busy over
   `(s1, c1)`, and equal `lnd` at the exits. `run_pair_x`: for the closed model `cxR (liveSponge F) ext g`, every
   dedicated-side condition discharged (as `layer_result_x`).
3. THE EXIT IS ONLY AN EXISTENCE (LayRunPair `first_exit`): for any sequencer with `SeqOK`, an `L_S` cycle `s` and
   SOME later cycle outside `L_W` give a first exit `c` (waits over `(s, c]`, `st (c + 1) <> L_W`; `L_S -> L_W` is
   forced). So the hypotheses below of the form "waits in `L_W` from the `L_S` cycle up to `E` and is not in `L_W` at
   `E + 1`" say exactly that an exit exists (and name it); NO liveness is claimed or derived. `epre_ext`: `EPre` up
   to `a1` / `a2` extends to `b1` / `b2` over stretches without `IDLE` on both sides (offers are recorded only in
   `IDLE`, MemWin's `eoff_const`).
4. `RunM` CONSTRUCTED FOR ONE STAGE (LayRunM `runm_cl`). At the `j`-th `LD_L` entries with LayNextCl's invariant
   (equal lists, `PEqC`, equal `mCur`, equal `lyc`) plus EQUAL `lnd` and `EPre` at the entries, and the first `L_W`
   exits `c1` / `c2` after the two `L_S` cycles: the blocks are equal and the lists after `L_S` equal (as `stage_cl`
   (a)), so `LCmdPre` up to `c1 + 1` and any top bound (`lcmdpre_after`); `EPre` extends to the exits (`LD_L`, `L_S`,
   `L_W` are not `IDLE`); the layer is idle over `LD_L` (busy only in `L_W`), so `lnd` at the `L_S` cycles is that at
   the entries; `run_pair_x` gives `RunM d1 d2 c1` (its `EPre` up to `c1` / `d2 + (c1 - d1) = c2`), `d1` after the
   closed `L_S`, the timing, equal `lnd` just after the exits and `EPre` up to the exits. Nothing after the exits is
   used.
5. THE RUNS OF A SIGN (LaySig2 `runs_cl2`). An induction over the stages carrying LayNextCl's invariant plus equal
   `lnd` and `EPre` at the `LD_L` entries: the base from `first_inv_cl` (the layer is idle from the `F_W` exit to the
   first entry: `F_W`, `CP_R`, `CP_F`; `lnd` there from `hlnd` at the `F_W` exits, `EPre` from `hep` by `epre_ext`);
   the step: `runm_cl` (the closed exit from `done` at `E1 j`, the top exit from `ht`), then `stage_cl`, whose
   successful branch gives the next entries `E + 1 + 4 L` on both sides; `lnd` and `EPre` are carried over the
   `CP_L` stretch (layer idle, no `IDLE`), the top's next `L_S` is `sXt (j + 1) = E2 j + 1 + 4 tLe (E2 j) + 72` by
   `d2 + (E1 j - d1) = E2 j`. Result: for every run `j <= 2`, matched completions `D1 j` / `D2 j` with CopyLNext's
   `RunH` and `D2 j + (E1 j - D1 j) = E2 j`.
6. `sig_out_agree` WITHOUT `RunM` (LaySig2 `sig_out_agree_cl2`, `sig_out_agree_cl02`). `sig_out_agree_cl2`: the
   hypotheses of LaySig's `sig_out_agree_cl` with `HM` (`RunM` + `done` of the three runs) replaced by `done` at
   `E1 j` only, the top's exits `E2 j` (`ht`), and `hlnd`; `hr` is stated at the top's exit `E2 2`. Conclusion: there
   are `D1` / `D2` with `RunH` and `D2 j + (E1 j - D1 j) = E2 j` for `j <= 2`, and `sig_out_agree_cl`'s conclusion
   (`SigOutC`, the same proposition) holds for them (OutAgree's `sig_out_agree` at `extL`). `sig_out_agree_cl02`: the
   first sign (`nexit = 0` on both sides): `hbase` (LayFirstE's `lcmds_first`) and `hlnd` (`lnd_first`: no state
   `CP_R` .. `CP_L`, so no `L_W`, before the first `F_W` exit; the layer is idle, no completion, `lnd = 0` on both
   sides) discharged.

Main theorems (one line each):
- `l_run_half2`, `l_run_out2`: two runs from equal `lnd`: the last completion's counterpart, `d2 + (e1 - d1) = e2`.
- `first_exit`: an `L_S` cycle with some later cycle outside `L_W` has a first `L_W` exit (existence only).
- `epre_ext`: `EPre` extends over stretches without `IDLE`.
- `run_pair_m`, `run_pair_x`: two completed layer runs (first `L_W` exits, equal `lnd` at the `L_S` cycles): matched completions derived.
- `nodn_cl`, `nodn_top`: no port completion while the layer is idle (closed model, top).
- `runm_cl`: `RunM` constructed at one stage from equal `lnd` / `EPre` at the entries and the two first `L_W` exits.
- `runs_cl2`: `RunH` of the three runs of a sign with `D2 j + (E1 j - D1 j) = E2 j`, without `RunM`.
- `lnd_first`: equal (zero) `lnd` at the first `F_W` exits.
- `sig_out_agree_cl2`, `sig_out_agree_cl02`: `sig_out_agree` for `clR` with the matched completions derived (first sign: without `hbase` / `hlnd`).

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: `RunM` (the matched completions `d1` / `d2` with equal `lnd`, the closed result cycle, the
closed run's busy / no-completion stretch, `EPre` up to the result cycles) in `runs_cl` / `sig_out_agree_cl` /
`sig_out_agree_cl0`; the waiting part of `Hrun` beyond the first `L_W` exit (it is now the definition of the named
exit, `first_exit`); `EPre` after the `F_W` exits (extended over the sign, no `IDLE`).

REMAINING HYPOTHESES: `sig_out_agree_cl2`: `EPre` up to the `F_W` exits, the exit rank, `nTIn = 17`, `hbase`,
`hlnd` (equal `lnd` at the `F_W` exits, the analogue of `hbase` for the completion count), the layer's `done` at the
three closed result cycles `E1 j` (the sign does not abort), `hord0` / `hnext` (with `done`: `E1 j` IS the closed
model's first `L_W` exit after its `L_S`; i.e. the EXISTENCE of the closed exits), `ht` (the top's first `L_W` exits
`E2 j` after its `L_S` cycles `sXt j`, i.e. the EXISTENCE of the top's exits: the top's layer runs return), `hr`
(`outReady` of the two sides after the `OUT` entries). `sig_out_agree_cl02`: the same without `hbase` / `hlnd`, with
`nexit = 0`. The sponge contracts (`hS`, `hO`).

STILL OPEN (precisely):
- The closed run order: reduced to the EXISTENCE of the closed model's `L_W` exits (`hord0` / `hnext` with `done`
  name the first exits); the existence of the closed and the top's `L_W` exits and the layer's `done` there are
  assumed per run, not derived (this is liveness of the layer runs; nothing here claims it).
- `hlnd` / `hbase` over all signs as one statement (an induction over the signs from `sig_out_agree_cl02` /
  `lcmds_first` / `lnd_first` with `hbase_next_cl2` as its step; `lnd` after a sign is the `lnd` at its last exit,
  carried like the lists; not stated).
- A concrete layer request; liveness (in particular output completion needs `outReady`); `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.36 Round 30: `hbase` and `hlnd` carried together from one `F_W` exit to the next, over all signs, and `sig_out_agree` at any sign

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `LayInd.lean`. CI: the step
"Build PQC shared-sponge arbiter proofs ..." builds it; every main theorem prints its axioms. Build cost (measured,
`MEM=24G memlimit lake env lean`, dependencies built): LayInd about 7 s (it imports LaySig2 and re-elaborates no heavy
term).

Task (coordinator; reviewer's informal check of 15.35 accepted): an induction carrying `hbase` AND `hlnd` together
between consecutive same-rank `F_W` exits, giving one statement over all signs: (1) the existence of the next `F_W`
exit is the upper bound for the waits of the current sign's layer runs, so `first_exit` gives both sides' first `L_W`
exits without a liveness assumption about past signs; (2) after a failure (19) and after `OUT` (18) up to the next
`F_W` exit both histories (layer command list and `lnd`) are kept; (3) `hbase` / `hlnd` at the `k`-th exits for every
`k`, and `sig_out_agree_cl2` restated for any sign with them discharged. Done: all three.

1. THE STAGES OF ONE SIGN WITH `lnd` (LayInd `sign_cl3`). Induction over the stages as LayNextCl's `sign_cl`, the
   invariant `SInv` (equal lists before the entries, `PEqC`, equal `mCur`, count `j`, only `CP_R` .. `CP_L` since the
   first entries) PLUS equal `lnd` at the `LD_L` entries; `EPre` up to the next exits `E1` / `E2` (no exit in
   `[u, E)`) gives `EPre` at every entry pair (monotone). At each stage: the `L_S` cycle `t + 1 + 72` is before `E`
   (every state since the first entry is in 12 .. 17, `E` is `F_W` = 11), and at `E` the sequencer is not in `L_W`,
   so LayRunPair's `first_exit` NAMES the first `L_W` exit `c` on each side; NO hypothesis on the runs (no `Hrun`, no
   closed run order, no top exits) is used. LayRunM's `runm_cl` builds `RunM d1 d2 c1` with `d2 + (c1 - d1) = c2` and
   equal `lnd` at `c1 + 1` / `c2 + 1`; LayNextCl's `stage_cl` gives the lists, the common step out of `L_W`, and on
   success the copy and the next entries. `lnd` is carried over `CP_L` (state 17, the layer idle: `nodn_cl16` /
   `nodn_top16`). On 19 (failure) and on 18 (`OUT`, count 2), `quiet_after` gives no state 12 .. 17 on `[a, E]`, so
   the lists at `E + 1` equal those at `a` and, the layer being idle outside `L_W`, `lnd` at `E` equals `lnd` at `a`
   (`lnd_quiet_cl` / `lnd_quiet_top`). Result: equal lists at `E1 + 1` / `E2 + 1` and equal `lnd` at `E1` / `E2`.
2. ONE SIGN, EXIT TO EXIT (LayInd `next_exit_inv`): at the `k`-th exits `d1` / `d2` with `hbase` and `hlnd`, and the
   next exits `E1` / `E2` (`d < E`, no exit in between, `EPre` up to `E1` / `E2`): the first entries
   `u = d + 21 + 4 * 3740` are before `E` (`CP_R` / `CP_F` fill `(d, u)`, CopyLAgree's timing; this discharges
   `hbase_next_cl2`'s `u <= E`), `lnd` is unchanged from `d` to `u` (no `L_W`), LayNextCl's `first_inv_cl` gives the
   invariant at `u`, and `sign_cl3` gives `hbase` and `hlnd` at `E1` / `E2`.
3. EVERY SIGN (LayInd `prev_true`, `hbase_all`): for every `k` and exits `d1` / `d2` with `nexit = k` on both sides
   and `EPre` up to them: `lcmds` equal at `d + 1` (`hbase`) and `lnd` equal at `d` (`hlnd`). Induction over `k`:
   base LayFirstE's `lcmds_first` and LaySig2's `lnd_first`; step: the previous exits `p1` / `p2` (the last exit
   before `d`, rank `k`, no exit in between: `prev_true` on the count), the induction hypothesis at `p` (`EPre` up to
   `p` from `EPre` up to `d`), `next_exit_inv` from `p` to `d`. The only hypotheses are `EPre` up to the exits, the
   exit rank, `nTIn = 17` and the sponge contracts.
4. `sig_out_agree` AT ANY SIGN (LayInd `sig_out_agree_cl3`): LaySig2's `sig_out_agree_cl2` (same conclusion: the
   matched completions `D1` / `D2` with `RunH`, `D2 j + (E1 j - D1 j) = E2 j`, and `SigOutC`) without `hbase` /
   `hlnd`, for the `k`-th exits for any `k` (supersedes `sig_out_agree_cl02`, which needs `nexit = 0`).

Main theorems (one line each):
- `prev_true`: a count `k + 1` at `d` has a last `true` before `d` with count `k` and none in between.
- `lnd_quiet_cl`, `lnd_quiet_top`: no completion (equal `lnd`) over a stretch outside `CP_R` .. `CP_L`.
- `sign_cl3`: the stages of a sign carry lists and `lnd` up to the next `F_W` exits, the `L_W` exits bounded by them.
- `next_exit_inv`: `hbase` and `hlnd` from the `k`-th `F_W` exits to the next ones.
- `hbase_all`: `hbase` and `hlnd` at the `k`-th `F_W` exits for every `k`, from `EPre` up to them and the rank.
- `sig_out_agree_cl3`: `sig_out_agree_cl2` at any sign with `hbase` / `hlnd` discharged.

Axioms (`#print axioms`, recorded by the build): every theorem above: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

DISCHARGED this round: `hbase` and `hlnd` at every sign (one statement over all `k`); LayNextCl's `Hrun` for the
signs BEFORE the current one (their layer runs' exits are forced by the next `F_W` exit, which exists because the
current exits do); `hbase_next_cl2`'s `u <= E`.

REMAINING HYPOTHESES: `hbase_all`: `EPre` up to the exits, the exit rank, `nTIn = 17`, the sponge contracts (`hS`,
`hO`). `sig_out_agree_cl3`: `EPre` up to the exits, rank, `nTIn = 17`, the layer's `done` at the three closed result
cycles (`hdn`), `hord0` / `hnext` (the existence of the closed model's `L_W` exits in the CURRENT sign), `ht` (the
existence of the top's `L_W` exits in the current sign), `hr` (`outReady`), `hS`, `hO`.

STILL OPEN (precisely):
- The existence of the `L_W` exits of the CURRENT sign's layer runs (layer run liveness; for the current sign no later
  `F_W` exit bounds them) and the layer's `done` there.
- A concrete layer request; liveness (in particular output completion needs `outReady`); `F`.
- `EPre` itself is the comparison hypothesis (scope: 15.25 item 8).

### 15.37 Round 31: the accepted bytes of a successful signature after any same-rank `F_W` exit (final-shaped corollary)

Files (no Mathlib, no `sorry`, no new axiom, no `debug.skipKernelTC`, no `native_decide`; circuits, generators and
Verilog unchanged; no existing Lean file or statement changed), new, in `IP/PQC/Proof/`: `SigOutAll.lean`. CI: the
step "Build PQC shared-sponge arbiter proofs ..." builds it; its theorem prints its axioms. Build cost (measured, in
the CI step's `lake build`, dependencies built): SigOutAll about 2.5 s (it imports LayInd and OutDone and
re-elaborates no heavy term).

Task (coordinator; reviewer's informal check of 15.36 accepted, keeping apart the CONDITIONAL agreement of a successful
signature after any same-rank `F_W` exit from the REACHABILITY of the current run): pass `sig_out_agree_cl3`'s `RunH`
and timing equation into `sig_out_done` and `profile_len`, and state one corollary for any sign. Done.

1. PROOF (SigOutAll `sig_out_done_cl3`). LayInd's `sig_out_agree_cl3` gives `D1` / `D2` with `RunH` for the three
   runs and `D2 j + (E1 j - D1 j) = E2 j`; hence `tL x (D1 j) (D2 j) (E1 j) = tLe x (E2 j)`. OutAgree's
   `profile_len` (with `hIn = 5`) gives 904 / 904 / 1204, so the top's `OUT` entry is `E2 2 + 4 * 1204 + 1`.
   OutDone's `sig_out_done` (on `extL`, `dE_extL` for `EPre`) gives the accepted list, its length, the buffer, the
   write list, the closed buffer and `SWP`; OutAgree's `pre_facts` (`CP_F` length 3740), `run_facts` (`CP_L` length
   `tL`) and the `CP_R` bytes of `SigOutC` (`rBytes`, 20 bytes) give the pieces' lengths. Everything is restated in
   the top's own cycles (`d2`, `E2`); `D1` / `D2` do not appear in the statement.
2. FORMAL REVIEW SCOPE: the exact statement of `sig_out_done_cl3`.
   Fixed objects: the generated signer top `x : TIn dom` (`topW x`, `topE x`, `tOv x`, `oAcc x` / `oDat x` = its
   `outAcc` / `outData`, `oBuf x` its signature buffer), the closed model `WL (liveSponge F) ext g r` with buffer
   `coR (liveSponge F) (extL (liveSponge F) ext g r) g r`, any permutation-level function `F`, any arbiter `busy`,
   any closed inputs `ext` / `g` / `r`.
   Hypotheses (all of them):
   - `hS : (tArb (tInt x) busy F).S.OK`, `hO : SvcOrdered (tArb (tInt x) busy F).S` (sponge contracts);
   - `hn17 : ∀ t, x.nTIn.val t = 17#5`, `hh5 : ∀ t, x.hIn.val t = 5#5` (the official profile);
   - `hep : EPre (WL ..) (dE ext g) (topW x) (topE x) d1 d2` (by definition: the lists of masked offers presented at
     each configuration's own `IDLE` cycles up to `d1` / `d2` are prefix-compatible; the comparison hypothesis,
     15.25 item 8);
   - `hx1`, `hx2`: `d1` / `d2` are `F_W` exits; `hn`: of the same rank (`nexit` equal; ANY rank `k`);
   - `hdn`, `hord0`, `hnext`: the closed model's three `L_W` exits `E1 0 < E1 1 < E1 2` of the CURRENT sign (waiting in
     `L_W` from just after each `L_S` up to `E1 j`, the layer's `done` at `E1 j`);
   - `ht`: the top's three `L_W` exits `E2 j` of the current sign (waiting in `L_W` from just after its `L_S` cycle
     `sXt x d2 E2 j` up to `E2 j`, not in `L_W` at `E2 j + 1`);
   - `hr`: `r` = the top's `outReady` from the `OUT` entries on (closed `E1 2 + 4 * tLe x (E2 2) + 1 + m`, top
     `E2 2 + 4 * tLe x (E2 2) + 1 + m`, for all `m`);
   - `m`, `hf`, `hd`: the top's FIRST `doneLast` after its `OUT` entry is at `E2 2 + 4 * 1204 + 1 + m`.
   Conclusion: `tLe x (E2 0) = 904`, `tLe x (E2 1) = 904`, `tLe x (E2 2) = 1204`; with
   `A = E2 2 + 4 * 1204 + 1` and `acc (oAcc x) (oDat x) A (m + 1)` the accepted byte list: its length is 6772; it is
   `(List.range 6772).map (oBuf x A ∘ BitVec.ofNat 13)`; it is `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2`, the top's
   buffer writes over `(d2 + 1, 20)`, `(d2 + 21, 4 * 3740)`, `(E2 j + 1, 4 * 904 / 904 / 1204)`, of lengths 20, 3740,
   904, 904, 1204; `CP_R = rBytes (dRS (DR (inAt (iD x)) c))` for a digest found exit `c < d2` (`st 8 -> 9`); it
   equals the closed model's buffer at its `OUT` entry `E1 2 + 4 * 1204 + 1` at addresses `0 .. 6771`; the top's
   sequencer is in `SWP` (0) at `A + m + 1`, the closed model's at `E1 2 + 4 * 1204 + 1 + m + 1`.
   NOT claimed: the existence of the current sign's `L_W` exits (layer run liveness), the first `doneLast` (`outReady`
   may stay low forever), the reachability of the current run, `F` (Keccak), the Verilog. The only fixed inputs are
   `nTIn = 17` and `hIn = 5`; `b`, `bDig` and the other settings are not fixed by the theorem, and no equivalence with
   the official reference signature is claimed (the reference match is the separate RTL simulation, Issue
   sparkle-pqc-fit-full).

Main theorem (one line): `sig_out_done_cl3`: at any sign, IF the current layer runs exit and the first `doneLast`
comes, the top accepted exactly the 6772-byte buffer `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2` (20 + 3740 + 904 + 904 +
1204), equal to the closed model's, and both go to `SWP`.

Axioms (`#print axioms`, recorded by the build): `sig_out_done_cl3`: `[propext, Classical.choice, Quot.sound]`. No
`sorryAx`, no `Lean.ofReduceBool`, no new axiom.

REMAINING HYPOTHESES: as `sig_out_agree_cl3` plus `hh5` and the first `doneLast` (`m`, `hf`, `hd`).

STILL OPEN (precisely): unchanged from 15.36 (the current sign's `L_W` exits and `done` there; a concrete layer
request; liveness, in particular output completion under `outReady`; `F`; `EPre` is the comparison hypothesis).

### 15.4 Not done

- B (the stutter variant) for keygen, FORS and the layer's four ports (for keygen and FORS superseded by the
  two-environment theorems, 15.8 / 15.9) (e/s/p/l). The method is the digest's: generate the value-level register function
  (`gen_unit_step.py`; it needs the memory data widths of those files and the layer's sub-unit calls, not yet handled), link it by
  kernel `rfl`, choose the unit's waiting predicate, prove the hold lemma (case analysis on the transcription, as `d_hold`) and the
  latch invariant of each memory read latch, then instantiate `Stutter.stutter`. Estimate: FORS and keygen about half a day each
  (34 and 33 registers, several memories); the layer more (its four ports are driven by three sub-units, each with its own
  `spClient`, memories and wait states, plus the layer's own sequencer).
- For the digest: that the top's sequencer presents the same idle commands in both configurations; `SvcOrdered` (and `Svc.OK`)
  for the narrow sponge. (The chaining and the start-of-window facts are done: 15.6.)
- B and the two-environment request theorem for the layer (FORS and keygen: the two-environment request, run and
  result theorems are done, 15.8 / 15.9; for FORS and keygen the split of the step function, `gen_unit_split.py`, replaced the
  whole-transcription case analyses): per unit, the generated register function (extend
  `gen_unit_step.py` to the memory data widths of those files and, for the layer, to its sub-unit calls), the event lemmas
  (`*_acc_det`, `*_out_det`, `*_outdone_det`, `*_wait_step`, `*_end_step`, the hold lemma) with that unit's waiting predicate and
  the read-latch invariant of each memory, then the `d_request` argument (FORS needs `afterLast`). Estimate: FORS and keygen about
  one day each (34 / 33 registers, 4 / 5 memories, no sub-units besides `spClient`); the layer two to three days (three WOTS
  sub-units, each a client with its own adapter and memories, plus the layer's own port and sequencer). For the layer the hold
  argument cannot assume that the layer's whole state is held while one of its ports waits: the other sub-units and the
  sequencer keep running and may write the shared memories; the per-port window argument has to carry the local state of
  the waiting sub-unit and the interference through the shared memories (reviewer, round 4). `arb_clientOK` and
  `svc_clientOK` are generic and are reused as they are.
- The HT layer: model, port exclusivity, keygen read port, the per-port windows, idle holds, capture history (15.10,
  15.10.1), `LSim`, the whole-layer windows, the chain over the four ports, `top_layer_chain` and `top_layer_result`
  (15.10.2), the per-capture keygen read form and the derived result cycle (15.10.4) are done; of the connection
  obligations (15.10.3), the top side of the per-capture keygen reads (isRD non-conflict, keygen idle, `kdR` wiring,
  the key of a capture from the keygen history of its sign start) and the top sides of 15.8's copy and 15.9's reads
  are done (15.11); the other configuration's side (`OtherKeys`, under `SeqOK` + `KeyPair`), the localized commands
  of keygen / FORS / digest and the copy addresses (`CP_L` with the layer held, `CP_F` up to FORS's hold) are done
  (15.12); `KeyPair` from a common accepted command history (up to `SignPair`), a concrete dedicated model satisfying
  the dedicated-side wiring, FORS's hold over `CP_F` and the copy length / whole copied sequence for the top are done
  (15.13); a responding sponge with `SpongeOK` and a concrete run of the model completing a keygen request, `SignPair`
  / `HistPre` / `LCmdPre` from one extended event history (`XHistPre`), and the profile's copy lengths (`nTR = 17` at
  FORS's `done`, layer length <= 1204 < 2048) are done (15.14); the sequencer's history (accepted commands,
  sign starts, phases, branches) derived from external inputs (`EPre`) and branch outcomes (`BPre`), `HistPre` and
  `SignPair` (with `RunPair`) from them, both configurations driven by their external inputs, and the per-run layer
  outcome (result before transition) are done (15.15); `RunPair` (paired captures in layer runs with the same index)
  is derived by an induction over the captures carrying `LRel` (`LSim`, equal observations, so equal `lnd` and
  layer commands, equal capture count) and `nrun`, and the chain / result / outcome theorems hold without it
  (15.16); the result / outcome forms need `LCmdPre` only up to the completions `d1 + 1` / `d2 + 1` (15.17);
  the exact equality of the sequencer histories at every layer-run boundary and the layer's done / fail part of
  `BPre` (`BPre16`, all runs up to the bounds) are done, so `BPre` reduces to `BPre8` + `BPre17` (15.18);
  the outcome form with `LCmdPre` only up to the completions, a kernel-`rfl` view of the top's `lyR` line, the
  top-side count invariant (`lyR` = copy ends at `CP_L` since the sign command, mod 4), the condition `LyOK` on a
  dedicated flag (proved for the closed model `extC`) and `BPre17` from it are done, so `BPre` reduces to `BPre8`
  (+ `LyOK`) (15.19);
  a kernel-`rfl` view of the digest the sequencer reads at `D_W` (start `st == 7`, client-1 port), the condition
  `DigOK` (the sequencer's `df` / `dfl` are a digest's `found` / `fail`, started at `D_S`; proved for the top and for
  the closed model `extD`, which runs its own dedicated digest unit on its own sponge), `BPre8` from `DigOK` and
  `DCmdPre` up to the current exit, and the chain / outcome / live / closed forms with `BPre` fully removed are done
  (15.20);
  the top's digest feeder (`DFeed`: `LD_D` counters, pointer sequence, registered reads of `bMem` / `mMem`), the
  sign settings from the external offers alone, and `DCmdPre` from `EPre` + the memory windows (`WinPre`) + a
  dedicated feeder of the same shape are done (15.21);
  a ninth kernel-`rfl` view (`kphR`, `swR`), the memory-wiring condition `MFeed` (proved for the top), the `RD` phase
  in closed form, and the windows `WinPre` derived at each `LD_D` entry from the history up to the entry (message bytes
  from the external offers since the last sweep, key / PRF bytes from keygen's state at the last keygen completion
  before the sign start; `KeyEq` / `KeyPairD` across configurations) are done (15.22);
  the key pairing at the load phases (`KeyPairD`) derived from the external offers alone (the accepted command
  history as a fold over the offers, equal at the load-phase entries and at the sign starts; no `KeyPair`, `BPre` or
  `LCmdPre`), and the winpre / dcmdpre / chain / outcome forms without it are done (15.23);
  a closed dedicated model with its own feeder (message memory, key buffer, pointers, counters, `RD` phase, sweep,
  driven from its sequencer state; the generated register lines) satisfying `DFeed` / `MFeed` by construction, and the
  live chain / outcome forms against it with only `EPre`, `LCmdPre` and the matched completions left are done (15.24);
  FORS read by the sequencer in both configurations (`fd` connected to a real FORS unit: the top's, and in the closed
  model its own FORS on its own sponge, with `h` / `nT` latched at the sign acceptance), FORS's feeder condition
  (`FFeed`, proved for the top and the closed model), and FORS's idle commands (`FCmdPre`) derived from `EPre` and the
  seed windows at the `LD_F` entries (`SWinPreK`; the key bytes from the digest's load windows, the index / tree /
  leaf from the digest states at matched exits, `nT` from the offers) are done (15.25);
  the seed windows `SWinPreK` derived from the external seed loads (the seed-buffer wiring condition `SFeed` in all
  states, proved for the top and for the closed model by construction; the `LD_F` / `LD_L` phases returning `sP` after
  32 increments; the clear's wiping sweep vs the normal sweep; the seed window as a fold over the offers, per side;
  `swinpre_of` from `EPre`), and `FCmdPre` / FORS's chain for the top vs the closed model from `EPre` alone are done
  (15.26);
  FORS's result at the `F_W` exits in order (FORS completions aligned by rank through an event walk over port dones
  and `FE` cycles; at the `k`-th exits, from `EPre` before them, `FSim`, the public key outputs, `okR`, `Msig`, `nTR`,
  the completion counts and `nT`), a closed copy feeder (`aR`, `lenR`, the sig read latch, `CP_F`'s generated copy end)
  driving the closed model's FORS `rdAddr` by construction, the closed `CP_F` copy (`CopySeq`), and the equality of the
  `CP_F` byte lists of the top and the closed model are done (15.27);
  `F_W` exit -> `CP_R` (20 cycles) -> `CP_F` -> `LD_L` (72 cycles) -> `L_S` on both sides (`RFeed` for the top and
  the closed model; the `CP_F` entry and `nTR = 17` at the profile derived), a closed model whose layer reads at the
  real copy address `aR[10:0]` from the start with the `CP_L` copy end and `L_W` length by construction, the layer
  result form for it, and the equality of the `CP_L` byte lists of the top and the closed model at matched layer
  completions (same run index, history, `lLenV lyR h`) are done (15.28);
  the `CP_L` exit kept: both sides leave `CP_L` to the same state (`OUT` iff the count since the sign command is
  2 mod 4, else `LD_L`), with equal `lyR` / `lyc` at the stretch, from the history up to the exit only, are done
  (15.29);
  the `CP_L` exit to the next layer run (the count + 1 after the copy end on both sides, the 72-cycle `LD_L` and `L_S`
  at the same offsets), the chain over the three layer runs of one sign (count `j`, `lyR = j`, equal `CP_L` bytes, each
  run from its own bounds), the top's output phase (the stream is the signature buffer at the `OUT` entry at
  addresses `0 ..` in order, `outLast` / exit at `totR`, kernel-`rfl` view) and the closed model's output phase aligned
  in state with the top's under `OPre` (`dlIn` = the top's `doneLast`) are done (15.30);
  the `CP_R` bytes (the digest's `R` at its found exit, equal at matched `F_W` exits from `EPre` before them), a closed
  output feeder over `cxR` (`rR`, `dR`, the signature buffer, `oaR`, `totR`, `outValidR`, `kph`'s `OUT` branch,
  `outReady` external, `dl` = its own `doneLast`), the top between the layer runs (`L_S` -> `L_W` up to its own next
  result cycle, from the histories), and the output byte stream of one signature (the buffer at the `OUT` entry is
  `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++ CP_L2` on both sides, `totR = N <= 7372`, 6772 at the profile; equal streams and
  `SWP` together under equal `outReady`; `OPre` discharged) are done (15.31);
  the layer's feeder condition `LFeed` (kernel-`rfl` view of the top's layer command lets and `mCur`; proved for the
  top and for a closed model `clR` over `coR` whose layer data inputs are driven from its own state), the layer's
  command list one `LD_L` stage at a time (commands exactly at `LD_L` / `L_S`, a 73-command block per phase, the block a
  function of the entry data, `LCmdPre` from equal lists before an entry and equal entry data), the first `LD_L` of a
  sign with `mCur` (FORS's public key) and `lyR` derived, and the accepted bytes of a completed output (the `N`-byte
  buffer at the `OUT` entry, if `doneLast` comes) are done (15.32);
  the entry data of the first `LD_L` of a sign (key / seed windows, tree / leaf / height at layer 0, attempt cap, equal
  offer histories, from `EPre` up to the `F_W` exits), `first_stage_cl` without them, the empty layer command list up to
  the first `F_W` exit (`hbase` for the first sign), and the command list from one `F_W` exit to the next block by
  block (exactly the blocks issued; `hbase` for the next sign from the later stages' entry data) are done (15.33);
  the later `LD_L` stages of a sign block by block (the key / seed windows and the other layer-independent entry data
  carried from the first entry, `mCur` = the previous layer's root at matched completions, `lyR = j`, `bk` from the
  offers), `LCmdPre` for the layer runs of a sign derived stage by stage from `RunM` (`RunH` without `LCmdPre` and
  `done`), no block after a failed run until the next `F_W` exit, `hbase` from one exit to the next without
  `hlen` / `hlater`, and `sig_out_agree` for the closed model with the layer feeder without `LCmdPre` (for the first
  sign also without `hbase`) are done (15.34);
  the matched completions of the layer runs (`RunM`) constructed from two completed runs (equal `lnd` at the run
  entries, equal `lnd` at the exits and the ranks of the last completions agree, `d2 + (e1 - d1) = e2`), the waiting
  part of `Hrun` restricted to the first `L_W` exit (whose existence is a separate hypothesis), and `sig_out_agree`
  for the closed model without `RunM` (for the first sign also without `hbase` / `hlnd`) are done (15.35);
  `hbase` and `hlnd` carried together from one `F_W` exit to the next (the layer runs of a sign bounded by the next
  `F_W` exit, so their `L_W` exits exist by `first_exit`; lists and `lnd` kept after a failure / `OUT`), `hbase` /
  `hlnd` at the `k`-th exits for every `k` as one statement, and `sig_out_agree` for the closed model at any sign
  without `hbase` / `hlnd` are done (15.36);
  the accepted bytes of a successful signature after any same-rank `F_W` exit (`sig_out_agree_cl3`'s `RunH` and
  timing equation passed into `sig_out_done` and `profile_len`: the 6772-byte buffer `CP_R ++ CP_F ++ CP_L0 ++ CP_L1 ++
  CP_L2`, 20 + 3740 + 904 + 904 + 1204, equal to the closed model's, `SWP` after; conditional on the current sign's
  `L_W` exits and the first `doneLast`, no liveness) are done (15.37);
  `LyOK` / `DigOK` for a dedicated sequencer other than `extC` / `extD` / `extF`, the existence of the `L_W`
  exits of the CURRENT sign's layer runs (closed run order and the top's exits; liveness) and a concrete layer
  request are not.
- Liveness; Keccak/SHAKE (`F`); the signature; the Verilog.

