/-
  JIT co-simulation of `IP.PQC.SignerTopHW.signerTopHW` (the whole signature: keygen kept memory -> digest ->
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
import IP.PQC.SignerTopHW
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef
import Tests.PQC.SignerRef
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.PQC.LeanSphincs
open Sparkle.Tests.PQC.SignerRef (refSign)

namespace Sparkle.Tests.PQC.SignerTopHWJIT

set_option maxRecDepth 800000
set_option exponentiation.threshold 1000

def sigTop (kgStart : Signal defaultDomain Bool) (signStart : Signal defaultDomain Bool)
    (clr : Signal defaultDomain Bool) (loadEn : Signal defaultDomain Bool)
    (loadData : Signal defaultDomain (BitVec 8)) (mLoadEn : Signal defaultDomain Bool)
    (bIn : Signal defaultDomain (BitVec 4)) (bDig : Signal defaultDomain (BitVec 5))
    (hIn : Signal defaultDomain (BitVec 5)) (nTIn : Signal defaultDomain (BitVec 5))
    (cap : Signal defaultDomain (BitVec 33)) (outReady : Signal defaultDomain Bool) :
    Sparkle.IP.PQC.SignerTopHW.SignerOut defaultDomain :=
  Sparkle.IP.PQC.SignerTopHW.signerTopHW kgStart signStart clr loadEn loadData mLoadEn bIn bDig hIn nTIn cap outReady

#sim sigTop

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
  firstValid : Nat    -- cycles from the sign start to the first outValid
  total : Nat         -- cycles from the sign start to the last byte
  gateOk : Bool       -- outData = 0 whenever outValid = 0; the byte held while valid and not ready
  commitOk : Bool     -- no outValid before the stream stage (18), stage 18 only after every unit stage
  err : Bool
  errCode : Nat
  finished : Bool

/-- Start a sign (ports already set) and collect the stream with the back-pressure pattern `ready`. -/
def signStream (h : JITHandle) (ready : Nat → Bool) (limit : Nat) : IO Stream := do
  pulse h 1
  let mut bytes : Bytes := []
  let mut cyc := 1
  let mut first := 0
  let mut gate := true
  let mut commit := true
  let mut heldB : Option Nat := none
  let mut fin := false
  let mut err := false
  while cyc < limit && !fin do
    JIT.setInput h 11 (if ready cyc then 1 else 0)
    JIT.eval h
    let ov := (← JIT.getOutput h 6) != 0
    let od := (← JIT.getOutput h 7).toNat
    let stg := (← JIT.getOutput h 5).toNat
    if !ov && od != 0 then gate := false
    if ov && stg != 18 then commit := false
    if ov && first == 0 then first := cyc
    if ov && !(ready cyc) then
      match heldB with
      | some x => if x != od then gate := false
      | none => heldB := some od
    if ov && ready cyc then
      bytes := bytes ++ [od.toUInt8]
      heldB := none
    if (← JIT.getOutput h 2) != 0 then err := true
    if (← JIT.getOutput h 4) != 0 || err then fin := true
    JIT.tick h
    cyc := cyc + 1
  JIT.setInput h 11 1
  let ec := (← JIT.getOutput h 3).toNat
  return { bytes, firstValid := first, total := cyc, gateOk := gate, commitOk := commit, err, errCode := ec,
           finished := fin }

def setParams (h : JITHandle) (b bDig hh nT cap : Nat) : IO Unit := do
  JIT.setInput h 6 b.toUInt64; JIT.setInput h 7 bDig.toUInt64; JIT.setInput h 8 hh.toUInt64
  JIT.setInput h 9 nT.toUInt64; JIT.setInput h 10 cap.toUInt64

def main (_args : List String) : IO UInt32 := do
  IO.println "=== signerTopHW (JIT) vs the reference sign (reduced parameters) ==="
  let sim ← sigTop.Sim.load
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
  -- the main run, with a back-pressure pattern
  loadBytes h 3 S; loadBytes h 5 m
  setParams h b bDig hh nT 4294967296
  let r ← signStream h (fun c => c % 5 != 3 && c % 7 != 0) 20000000
  let g := r.finished && accepts want r.bytes
  IO.println s!"  {mark g} whole signature: {r.bytes.length} bytes equal the reference; first byte after {r.firstValid} cycles, last after {r.total} cycles (measured, reduced parameters)"
  IO.println s!"  {mark (r.gateOk && r.commitOk)} commit before output: outData 0 when not valid, no valid before the stream stage, byte held under back-pressure"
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
    loadBytes h 3 S; loadBytes h 5 m2
    setParams h b bDig hh nT 4294967296
    let r2 ← signStream h (fun _ => true) 20000000
    let g2 := r2.finished && accepts want2 r2.bytes && r2.bytes != r.bytes
    IO.println s!"  {mark g2} control: one bit of the message changed (warm) -> stream differs and equals the reference of the changed input (last byte after {r2.total} cycles)"
    ok := ok && g2
  | none => IO.println "  ✗ reference for the changed message found no randomizer"; ok := false
  -- reset mid-run
  let _ ← waitIdle h 100000
  loadBytes h 3 S; loadBytes h 5 m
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
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.SignerTopHWJIT
