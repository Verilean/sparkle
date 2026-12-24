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
and the four of the layer) are still private. The precise plan for them is in section 8.
