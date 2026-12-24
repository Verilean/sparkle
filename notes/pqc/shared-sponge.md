# Shared sponge: port protocol, arbiter, and what was measured (stage C)

Status: candidate, not approved. The default files (`SignerTopHW`, `DigestHW`, `ForsSignHW`, ...) are unchanged and
byte-identical to the generators' default output. Everything here is behind generator options.
"Measured" means a run in this job; "estimate" means arithmetic.

## 1. Why a port

The seven sponges of the signer top (keygen 1, digest 1, FORS 1, layer 4) are never busy together: the top runs
the units one after another (signer-plan.md section 12), and every unit already waits for its own sponge's
`inReady` / `outValid` / `done`. Each sponge carries a 1,600-bit state and a Keccak-f core, which is the dominant
area (sign-demo.md: 77,556 LUT4 unshared). One sponge, time-multiplexed, keeps the units as they are and replaces
only the sponge instance by a port.

## 2. The port

One client at a time. Client signals (`IP.PQC.SpPort.SpReq`) and arbiter answers (`SpPort.SpResp`):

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

## 4. Scope of this revision

Clients converted: DigestHW and ForsSignHW (the two units the inventory names first). The other five sponges (keygen
and the four of the layer) are still private baseline sponges. So this revision is a **partial** sharing: one narrow
shared sponge for two units plus five private baseline sponges. The full sharing is NOT done (section 9 has the plan).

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

One number I did not explain: the committed (private) `DigestHW` unit test gives 225,632 cycles for the official vector
(877 tries, 257 per try) and the port-form digest on the NARROW sponge gives exactly the same 225,632, while a scratch run
of the port-form digest on the BASELINE sponge (not committed) gave 158,904 (181 per try; 181 is what the baseline core
predicts for 120 input bytes, 62 + 119). The expected narrow penalty of 76 cycles per try is visible in the port-form pair
(181 vs 257), but not between the committed private unit and the narrow port form. I did not find out why the private
unit measures 257. The checks of the digest unit test that I read are on bytes and try counts, and all pass in both forms,
so the function result is not in doubt; the cycle figure is. Treat the digest cycle numbers as unexplained.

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

## 9. Plan for the remaining five sponges (not done)

1. `--port` for `gen_wots_encode_hw.py`, `gen_wots_sign_hw.py`, `gen_wots_hw.py`, `gen_keygen_hw.py`: the sponge line has
   the same shape in all four (`let sp := ...spongeHW ARGS (Signal.pure true ...)`), so `sp_port_xform.port_transform`
   applies unchanged (it asserts the line is found once). `gen_ht_layer_hw.py --port`: the layer instantiates the three
   units above plus its own sponge; it takes four response sets and returns four request sets (flat signals, names
   prefixed per client).
2. `gen_signer_top_hw.py --shared`: `arb_regs`/`arb_head`/`arb_tail` already take any number of clients (owner register
   width `ceil(log2 n)`); the top passes seven names instead of two. The sponge call stays where it is (before the units).
3. Re-run the six unit tests as generated port-form tests (`gen_port_unit_test.py` needs the top-function pattern of each
   test), the arbiter test (extend the scenarios to seven clients), the whole top test (7 to 9 min), the Icarus runs.
4. Assumption to check per unit before converting: that the unit does not abandon a request between its `start` and the
   sponge's `done` (the arbiter would keep the grant forever), and whether it keeps `inValid` high after `inLast` (handled).
5. Then the synthesis of section 7 for the full top, and the placement/routing question.
