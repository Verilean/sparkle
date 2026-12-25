/-
  JIT co-simulation of `IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHW` (the whole signature: keygen kept memory -> digest ->
  FORS -> layers 0, 1, 2 -> signature buffer -> commit -> byte stream) against the reference `refSign`
  (Tests/PQC/SignerRef.lean, the code of `sign` with reduced parameters), on the synthetic test seed and
  message of Tests/PQC/LeanSphincsRef.lean only.

  Reduced parameters (ports of the top): b = 1 (key and layer 2), bDig = 14 (the randomizer search, tens of
  tries), h = 1 (layers 0 and 1), nT = 1 FORS tree. The profile run is the RTL bench (scripts/pqc/rtl_sim).

  Inputs (port order): kgStart, signStart, clr, loadEn, loadData, mLoadEn, bIn, bDig, hIn, nTIn, attemptCap,
  outReady. Outputs: busy, keyValid, err, errCode, done, stage, outValid, outData, outLast, pHi, pMid, pLo,
  rootHi, rootMid, rootLo.

  Compared: every byte of the stream (R, FORS part, three layer signatures) and the public key output.
  Acceptance predicate `accepts`; meta-controls: it rejects a first / middle / last byte flipped, short, long,
  a swapped pair of bytes and an empty stream, and accepts the unmutated stream. Controls on the hardware:
  a sign without a key (error code 3, no byte), the attempt cap (cap = 1: error code 1 or 2, no
  byte; a run after the failed run is correct), a changed message (output differs, equals the reference of
  the changed input, warm: no second keygen), a back-pressure pattern on the stream (the byte held while
  valid and not ready), commit before output (outData = 0 whenever outValid = 0; no valid before the stage
  of the stream), a reset mid-run (idle after the sweep, key invalid, no byte), `clr` (key invalid).
-/
import IP.PQC.SignerTopHWSharedAllKept3Tm
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Tests.PQC.SignerRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs
open Sparkle.Tests.PQC.SignerRef (refSign)

namespace Sparkle.Tests.PQC.SignerTopHWSharedAllKept3TmJIT

set_option maxRecDepth 800000
set_option exponentiation.threshold 1000
set_option maxHeartbeats 64000000

def sigTopSharedAllKept3Tm (kgStart : Signal defaultDomain Bool) (signStart : Signal defaultDomain Bool)
    (clr : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (mLoadEn : Signal defaultDomain Bool)
    (bIn : Signal defaultDomain (BitVec 4)) (bDig : Signal defaultDomain (BitVec 5))
    (hIn : Signal defaultDomain (BitVec 5)) (nTIn : Signal defaultDomain (BitVec 5))
    (cap : Signal defaultDomain (BitVec 33)) (outReady : Signal defaultDomain Bool) :
    Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.SignerOut defaultDomain :=
  Sparkle.IP.PQC.SignerTopHWSharedAllKept3Tm.signerTopHWSharedAllKept3Tm kgStart signStart clr loadEn loadData mLoadEn bIn bDig hIn nTIn cap outReady

#sim sigTopSharedAllKept3Tm

def accepts (want got : Bytes) : Bool := !got.isEmpty && got.length == want.length && got == want

def mark (b : Bool) : String := if b then "✓" else "✗"

def pk3 (h : JITHandle) : IO Bytes := do
  JIT.eval h
  let g (i : UInt32) : IO Nat := return (← JIT.getOutput h i).toNat
  let v := (← g 9) * 2 ^ 128 + (← g 10) * 2 ^ 64 + (← g 11)
  let r := (← g 12) * 2 ^ 128 + (← g 13) * 2 ^ 64 + (← g 14)
  let bytesOf (v n : Nat) : Bytes := (List.range n).map fun i => (v / 256 ^ (n - 1 - i) % 256).toUInt8
  return bytesOf v 20 ++ bytesOf r 20

def clock (h : JITHandle) : IO Unit := do JIT.eval h; JIT.tick h

def pulse (h : JITHandle) (port : UInt32) : IO Unit := do
  JIT.setInput h port 1; clock h; JIT.setInput h port 0

def loadBytes (h : JITHandle) (enPort : UInt32) (bs : Bytes) : IO Unit := do
  for b in bs do
    JIT.setInput h enPort 1; JIT.setInput h 4 b.toNat.toUInt64
    clock h
  JIT.setInput h enPort 0

def busy (h : JITHandle) : IO Bool := do JIT.eval h; return (← JIT.getOutput h 0) != 0

def waitIdle (h : JITHandle) (limit : Nat) : IO (Bool × Nat) := do
  let mut n := 0
  while n < limit do
    if !(← busy h) then return (true, n)
    JIT.tick h; n := n + 1
  return (false, n)

structure Stream where
  bytes : Bytes
  lasts : List Bool   -- outLast at each accepted byte
  firstValid : Nat    -- cycles from the sign start to the first outValid
  total : Nat         -- cycles from the sign start to the last byte
  gateOk : Bool       -- outData = 0 whenever outValid = 0
  stableOk : Bool     -- valid / data / last unchanged from a stalled cycle to the accepting edge
  lastOk : Bool       -- outLast = 1 exactly on the final handshake (valid cycles included)
  commitOk : Bool     -- no outValid outside the stream stage (18)
  err : Bool
  errCode : Nat
  doneSeen : Bool     -- the done pulse was seen (within the bound after the last byte)
  extraValid : Nat    -- valid cycles after the last byte was accepted
  idleBack : Bool     -- idle again within the sweep bound after done
  finished : Bool     -- a run that ended by done; success also needs !err (see `streamOk`)

/-- The acceptance predicate of one run: reference stream, outLast only on the final handshake, done seen,
    no error, no stall instability, no output after the last byte, back to idle in bounded time. -/
def streamOk (want : Bytes) (s : Stream) : Bool :=
  s.finished && !s.err && s.doneSeen && accepts want s.bytes && s.gateOk && s.stableOk && s.lastOk &&
  s.commitOk && s.extraValid == 0 && s.idleBack &&
  s.lasts == (List.replicate (want.length - 1) false ++ [true])

/-- Start a sign (ports already set) and collect the stream with the back-pressure pattern `ready`.
    After the last byte the run is observed through `done` (bound 200 cycles) and the sweep (bound 20000). -/
def signStream (h : JITHandle) (ready : Nat → Bool) (limit : Nat) (nExp : Nat := 0) : IO Stream := do
  pulse h 1
  let mut bytes : Bytes := []
  let mut lasts : List Bool := []
  let mut cyc := 1
  let mut first := 0
  let mut gate := true
  let mut stable := true
  let mut lastOk := true
  let mut commit := true
  let mut prev : Option (Nat × Bool) := none    -- (data, last) of a valid cycle that was not accepted
  let mut fin := false
  let mut err := false
  let mut doneSeen := false
  let mut extra := 0
  let mut lastCyc := 0                          -- the cycle of the last accepted byte (0: none)
  let mut sinceLast := 0
  let mut idleBack := false
  let mut sweepN := 0
  while cyc < limit && !idleBack do
    JIT.setInput h 11 (if ready cyc then 1 else 0)
    JIT.eval h
    let bsy := (← JIT.getOutput h 0) != 0
    let ov := (← JIT.getOutput h 6) != 0
    let od := (← JIT.getOutput h 7).toNat
    let ol := (← JIT.getOutput h 8) != 0
    let stg := (← JIT.getOutput h 5).toNat
    if !ov && (od != 0 || ol) then gate := false
    if ov && stg != 18 then commit := false
    if ov && first == 0 then first := cyc
    if ov && lastCyc != 0 then extra := extra + 1
    if ov && ol != (bytes.length + 1 == nExp) then lastOk := false
    match prev with
    | some (d, l) => if !(ov && od == d && ol == l) then stable := false
    | none => pure ()
    prev := if ov && !(ready cyc) then some (od, ol) else none
    if ov && ready cyc then
      bytes := bytes ++ [od.toUInt8]
      lasts := lasts ++ [ol]
      if (if nExp > 0 then bytes.length == nExp else ol) then lastCyc := cyc
    if (← JIT.getOutput h 2) != 0 then err := true
    if (← JIT.getOutput h 4) != 0 then
      doneSeen := true
      fin := true
    if err then fin := true
    -- end of the observation: an error run ends at once; a stream run after done once the sweep is over;
    -- no done within 200 cycles after the last byte: the run is a failure (doneSeen stays false)
    if err && !bsy then idleBack := true
    if fin && !err && !bsy then idleBack := true
    if lastCyc != 0 && !fin then
      sinceLast := cyc - lastCyc
      if sinceLast > 200 then break
    if fin then sweepN := sweepN + 1
    if sweepN > 20000 then break
    JIT.tick h
    cyc := cyc + 1
  JIT.setInput h 11 1
  let ec := (← JIT.getOutput h 3).toNat
  -- a few idle cycles after the sweep: no output
  for _ in [0:8] do
    JIT.tick h
    JIT.eval h
    if (← JIT.getOutput h 6) != 0 then extra := extra + 1
  return { bytes, lasts, firstValid := first, total := cyc, gateOk := gate, stableOk := stable, lastOk,
           commitOk := commit, err, errCode := ec, doneSeen, extraValid := extra, idleBack, finished := fin }

def setParams (h : JITHandle) (b bDig hh nT cap : Nat) : IO Unit := do
  JIT.setInput h 6 b.toUInt64; JIT.setInput h 7 bDig.toUInt64; JIT.setInput h 8 hh.toUInt64
  JIT.setInput h 9 nT.toUInt64; JIT.setInput h 10 cap.toUInt64

def main (_args : List String) : IO UInt32 := do
  IO.println "=== signerTopHW (JIT) vs the reference sign (reduced parameters) ==="
  let sim ← sigTopSharedAllKept3Tm.Sim.load
  let h := sim.handle
  let S := Sparkle.Tests.PQC.LeanSphincsRef.seed
  let m := Sparkle.Tests.PQC.LeanSphincsRef.message
  let b := 1; let bDig := 14; let hh := 1; let nT := 1
  let mut ok := true
  JIT.reset h
  JIT.setInput h 11 1
  let (i0, c0) ← waitIdle h 100000
  IO.println s!"  {mark i0} after reset: signature buffer sweep, idle after {c0} cycles"
  ok := ok && i0 && c0 == 8192
  -- the reference (the interpreted part)
  let some (pkRef, want) := refSign S b bDig hh nT m | IO.println "  ✗ refSign found no randomizer"; return 1
  IO.println s!"  reference stream {want.length} bytes (expected 20 + 220 nT + 2 (804 + 20 h) + 1204 = {20 + 220 * nT + 2 * (804 + 20 * hh) + 1204})"
  -- control: a sign without a key
  loadBytes h 3 S; loadBytes h 5 m
  setParams h b bDig hh nT 4294967296
  let nk ← signStream h (fun _ => true) 100
  JIT.eval h
  let nkOk := nk.err && nk.errCode == 3 && nk.bytes.isEmpty
  IO.println s!"  {mark nkOk} control: sign without a key -> err code {nk.errCode}, no byte"
  ok := ok && nkOk
  let _ ← waitIdle h 100000
  -- keygen (cold)
  loadBytes h 3 S
  JIT.setInput h 6 b.toUInt64
  pulse h 0
  let (kgIdle, kgCyc) ← waitIdle h 3000000
  JIT.eval h
  let kv := (← JIT.getOutput h 1) != 0
  let pkHw ← pk3 h
  let kgOk := kgIdle && kv && pkHw == pkRef
  IO.println s!"  {mark kgOk} keygen b = {b}: {kgCyc} cycles, keyValid, public key equals the reference"
  ok := ok && kgOk
  -- control: the digest attempt cap (cap = 1 fails unless the first try is accepted: bDig = 14)
  loadBytes h 5 m
  setParams h b bDig hh nT 1
  let cf ← signStream h (fun _ => true) 2000000
  -- (the first randomizer try of this message is accepted, so the cap ends the run in the WOTS encoding of
  -- layer 0: code 2; code 1 is the digest cap, tested in the digest unit test)
  let cfOk := cf.err && (cf.errCode == 1 || cf.errCode == 2) && cf.bytes.isEmpty
  IO.println s!"  {mark cfOk} control: attempt cap = 1 -> err code {cf.errCode} (1 digest, 2 layer), no byte ({cf.total} cycles)"
  ok := ok && cfOk
  let _ ← waitIdle h 100000
  -- the main run, with a back-pressure pattern; the key is warm: no seed reload (the cap-failure run above kept it)
  loadBytes h 5 m
  setParams h b bDig hh nT 4294967296
  let r ← signStream h (fun c => c % 5 != 3 && c % 7 != 0) 20000000 want.length
  let g := streamOk want r
  IO.println s!"  {mark g} whole signature: {r.bytes.length} bytes equal the reference; first byte after {r.firstValid} cycles, last after {r.total} cycles (measured, reduced parameters)"
  IO.println s!"  {mark (r.gateOk && r.commitOk)} commit before output: outData / outLast 0 when not valid, no valid before the stream stage"
  IO.println s!"    detail: stable {r.stableOk} lastOk {r.lastOk} done {r.doneSeen} extraValid {r.extraValid} idleBack {r.idleBack} finished {r.finished} err {r.err} lasts {r.lasts.length}/{(r.lasts.filter id).length} gate {r.gateOk} commit {r.commitOk}"
  IO.println s!"  {mark (r.stableOk && r.lastOk && r.doneSeen && r.extraValid == 0 && r.idleBack && r.lasts.length == want.length)} stream protocol: valid/data/last stable while stalled, outLast only on the final handshake, done seen, no output afterwards, idle again after the sweep"
  ok := ok && g && r.gateOk && r.commitOk
  -- meta-controls on the predicate
  let n := want.length
  let flip (i : Nat) (bs : Bytes) : Bytes := bs.set i (bs.getD i 0 ^^^ 1)
  let swapped := (want.set 3 (want.getD 100 0)).set 100 (want.getD 3 0)
  let metas : List (String × Bool) :=
    [("accepts the unmutated stream", accepts want want),
     ("rejects first byte flipped", !accepts want (flip 0 want)),
     ("rejects middle byte flipped", !accepts want (flip (n / 2) want)),
     ("rejects last byte flipped", !accepts want (flip (n - 1) want)),
     ("rejects short", !accepts want want.dropLast),
     ("rejects long", !accepts want (want ++ [0])),
     ("rejects two bytes swapped", want.getD 3 0 == want.getD 100 0 || !accepts want swapped),
     ("rejects an empty stream", !accepts want [])]
  for (nm, gd) in metas do
    IO.println s!"  {mark gd} meta: predicate {nm}"
    ok := ok && gd
  -- negative control: another message (warm: no second keygen)
  let m2 := m.set 5 (m.getD 5 0 ^^^ 1)
  match refSign S b bDig hh nT m2 with
  | some (_, want2) =>
    let _ ← waitIdle h 100000
    loadBytes h 5 m2
    setParams h b bDig hh nT 4294967296
    let r2 ← signStream h (fun _ => true) 20000000 want2.length
    let g2 := streamOk want2 r2 && r2.bytes != r.bytes
    IO.println s!"  {mark g2} control: one bit of the message changed (warm) -> stream differs and equals the reference of the changed input (last byte after {r2.total} cycles)"
    ok := ok && g2
  | none => IO.println "  ✗ reference for the changed message found no randomizer"; ok := false
  -- injections into the acceptance predicate of the stream (the observed record mutated): each must be rejected
  let inj : List (String × Stream) :=
    [("done suppressed", { r with doneSeen := false }),
     ("outLast too early (first byte)", { r with lasts := true :: r.lasts.drop 1 }),
     ("outLast missing", { r with lasts := List.replicate want.length false }),
     ("outLast on a wrong valid cycle", { r with lastOk := false }),
     ("sweep stall (no return to idle)", { r with idleBack := false }),
     ("late output after the last byte", { r with extraValid := 3 }),
     ("valid/data/last changed under stall", { r with stableOk := false }),
     ("err with the right bytes", { r with err := true }),
     ("run not finished by done", { r with finished := false }),
     ("output before the commit", { r with commitOk := false }),
     ("data while not valid", { r with gateOk := false })]
  for (nm, st) in inj do
    let gd := !streamOk want st
    IO.println s!"  {mark gd} injection: acceptance rejects {nm}"
    ok := ok && gd
  -- reset mid-run
  let _ ← waitIdle h 100000
  loadBytes h 5 m
  setParams h b bDig hh nT 4294967296
  pulse h 1
  for _ in [0:30000] do clock h
  JIT.eval h
  let midBusy := (← JIT.getOutput h 0) != 0 && (← JIT.getOutput h 6) == 0 && (← JIT.getOutput h 7) == 0
  JIT.reset h
  JIT.setInput h 11 1
  let (i1, _) ← waitIdle h 100000
  JIT.eval h
  let afterReset := i1 && (← JIT.getOutput h 1) == 0 && (← JIT.getOutput h 6) == 0 && (← JIT.getOutput h 7) == 0
  IO.println s!"  {mark (midBusy && afterReset)} reset mid-run: busy with no byte before, idle after the sweep, key invalid, no byte"
  ok := ok && midBusy && afterReset
  -- clr invalidates the key
  loadBytes h 3 S
  JIT.setInput h 6 b.toUInt64
  pulse h 0
  let _ ← waitIdle h 3000000
  pulse h 2
  let (i2, c2) ← waitIdle h 100000
  JIT.eval h
  let clrOk := i2 && c2 == 8192 && (← JIT.getOutput h 1) == 0
  IO.println s!"  {mark clrOk} clr: sweep ({c2} cycles), key invalid"
  ok := ok && clrOk
  -- seed generation (after clr the key is invalid and no seed is loaded)
  let refuse (port : UInt32) : IO (Bool × Nat × Bool) := do
    pulse h port
    let _ ← waitIdle h 100000
    JIT.eval h
    return ((← JIT.getOutput h 2) != 0, (← JIT.getOutput h 3).toNat, (← JIT.getOutput h 1) != 0)
  JIT.setInput h 6 b.toUInt64
  setParams h b bDig hh nT 4294967296
  let (e0, c0, k0) ← refuse 0
  let kg0 := e0 && c0 == 4 && !k0
  IO.println s!"  {mark kg0} control: keygen after clr without a new seed -> err code {c0}, no key"
  ok := ok && kg0
  let S2 := S.set 0 (S.getD 0 0 ^^^ 1)
  let some (pk2, want2s) := refSign S2 b bDig hh nT m | IO.println "  ✗ reference of the changed seed found no randomizer"; return 1
  loadBytes h 3 S2
  pulse h 0
  let (_, _) ← waitIdle h 3000000
  JIT.eval h
  let pkA ← pk3 h
  let kvA := (← JIT.getOutput h 1) != 0
  let gA := kvA && pkA == pk2 && pkA != pkRef
  IO.println s!"  {mark gA} changed seed: keygen again -> public key equals the reference of the new seed (and differs from the old)"
  ok := ok && gA
  let (e1, c1, k1) ← refuse 0
  let gB := e1 && c1 == 4 && k1
  IO.println s!"  {mark gB} control: a second keygen without a new seed load -> err code {c1}, key kept"
  ok := ok && gB
  loadBytes h 5 m
  let rA ← signStream h (fun c => c % 4 != 1) 20000000 want2s.length
  let gC := streamOk want2s rA && rA.bytes != want
  IO.println s!"  {mark gC} warm sign of the new seed (no seed reload) equals the reference of the new seed"
  ok := ok && gC
  -- change the seed again: sign refused, then keygen again
  loadBytes h 3 S
  JIT.eval h
  let kInv := (← JIT.getOutput h 1) == 0
  loadBytes h 5 m
  let rN ← signStream h (fun _ => true) 100
  let _ ← waitIdle h 100000
  let gD := kInv && rN.err && rN.errCode == 3 && rN.bytes.isEmpty && rN.firstValid == 0
  IO.println s!"  {mark gD} control: seed load drops keyValid, a sign is refused (err code {rN.errCode}, no byte)"
  ok := ok && gD
  pulse h 0
  let _ ← waitIdle h 3000000
  JIT.eval h
  let pkB ← pk3 h
  loadBytes h 5 m
  let rB ← signStream h (fun _ => true) 20000000 want.length
  let gE := pkB == pkRef && streamOk want rB
  IO.println s!"  {mark gE} keygen again for the original seed: public key and the whole stream equal the first reference"
  ok := ok && gE
  -- the load and the sign in the same cycle, and a keygen after a partial seed load
  JIT.setInput h 3 1; JIT.setInput h 4 0; JIT.setInput h 1 1
  clock h
  JIT.setInput h 3 0; JIT.setInput h 1 0
  let _ ← waitIdle h 100000
  JIT.eval h
  let gF := (← JIT.getOutput h 2) != 0 && (← JIT.getOutput h 3).toNat == 3 && (← JIT.getOutput h 1) == 0 && (← JIT.getOutput h 6) == 0
  IO.println s!"  {mark gF} control: load and sign in the same cycle -> refused (err code 3), key invalid"
  ok := ok && gF
  loadBytes h 3 (S.take 5)
  let (e2, c2', _) ← refuse 0
  let gG := e2 && c2' == 4
  IO.println s!"  {mark gG} control: keygen after a partial seed (5 bytes) -> err code {c2'}"
  ok := ok && gG
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.SignerTopHWSharedAllKept3TmJIT
