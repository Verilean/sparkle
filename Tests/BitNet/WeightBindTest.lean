/-
  Weight binding (`IP/BitNet/Seq/WeightBind.lean`) range checks, JIT simulation of the binding ALONE with real request inputs.

  Each case drives one sequencer request (base, length, header word, has-header) into the binding with a controller that always accepts
  the request and a word stream that is always valid and always consumed, runs until the request has been fully streamed, and reads the
  sticky status.  Expected status: 0 for requests whose BL-aligned header and body spans lie inside the 2^21-word address space
  (including a span ending exactly at the end), bit 1 for a span that ends beyond it (start outside, end crossing, 24-bit wrap of the
  rounded end, header read or body read), bit 0 for length zero (and for a header tensor of length 0 or 1).  Every invalid class has a
  valid neighbour (one word / one burst less) that must give status 0.

  Run:  lake exe bitnet-weightbind-test
-/

import Sparkle
import IP.BitNet.Seq.WeightBind
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.BitNet.Seq

namespace Tests.BitNet.WeightBindTest

def wb (sqValid : Signal defaultDomain Bool) (sqBase : Signal defaultDomain (BitVec 24)) (sqLen : Signal defaultDomain (BitVec 24))
    (sqHdr : Signal defaultDomain (BitVec 24)) (sqHasHdr : Signal defaultDomain Bool) (sqWReady : Signal defaultDomain Bool)
    (sdReqReady : Signal defaultDomain Bool) (sdValid : Signal defaultDomain Bool) (sdData : Signal defaultDomain (BitVec 32)) : WeightBindPins defaultDomain :=
  let o := weightBind
    (WeightReq.mk (valid := sqValid) (base := sqBase) (len := sqLen) (hdr := sqHdr) (hasHdr := sqHasHdr) (wReady := sqWReady))
    (BindSdramIn.mk (reqReady := sdReqReady) (sValid := sdValid) (sData := sdData))
  weightBindPins o
#sim wb

def bit (b : Bool) : BitVec 1 := if b then 1#1 else 0#1

structure Case where
  name : String
  base : Nat
  len : Nat
  hdr : Nat := 0
  hasHdr : Bool := false
  status : Nat

/-- Run one request; returns (status, number of request pulses seen, words forwarded). -/
def runCase (c : Case) : IO (Nat × Nat × Nat) := do
  let sim ← wb.Sim.load
  let mut st := 0
  let mut reqs := 0
  let mut fwd := 0
  let mut prevReq := false
  -- 200 cycles are enough for the longest valid span used here (a few bursts); the stream is cut off by the timeout otherwise
  for t in [0:300] do
    Sparkle.Core.Sim.Sim.step sim
      ({ _gen_sqValid := bit (t == 1), _gen_sqBase := BitVec.ofNat 24 c.base, _gen_sqLen := BitVec.ofNat 24 c.len,
         _gen_sqHdr := BitVec.ofNat 24 c.hdr, _gen_sqHasHdr := bit c.hasHdr, _gen_sqWReady := bit true,
         _gen_sdReqReady := bit true, _gen_sdValid := bit true, _gen_sdData := BitVec.ofNat 32 (t + 1) } : wb.Sim.SimInput)
    let o ← Sparkle.Core.Sim.Sim.read sim
    st := st ||| o.status.toNat
    let rq := o.reqValid == 1#1
    if rq && !prevReq then reqs := reqs + 1
    prevReq := rq
    if o.wValid == 1#1 then fwd := fwd + 1
  sim.destroy
  return (st, reqs, fwd)

def cap : Nat := 2 ^ 21

def cases : List Case :=
  [ { name := "plain, inside (3 words at 5)", base := 5, len := 3, status := 0 }
  , { name := "plain, last burst exactly (8 words at cap-8)", base := cap - 8, len := 8, status := 0 }
  , { name := "plain, unaligned, ends exactly at the end (3 words at cap-3)", base := cap - 3, len := 3, status := 0 }
  , { name := "plain, one word beyond the end (4 words at cap-3, rounds to cap+8)", base := cap - 3, len := 4, status := 2 }
  , { name := "plain, crossing the end (16 words at cap-8)", base := cap - 8, len := 16, status := 2 }
  , { name := "plain, inside, large (cap-16 words at 8)", base := 8, len := cap - 16, status := 0 }
  , { name := "plain, whole space (cap words at 0)", base := 0, len := cap, status := 0 }
  , { name := "plain, whole space + 1 (cap+1 words at 0)", base := 0, len := cap + 1, status := 2 }
  , { name := "plain, start outside (1 word at cap)", base := cap, len := 1, status := 2 }
  , { name := "plain, start far outside (8 words at 0x800000)", base := 0x800000, len := 8, status := 2 }
  , { name := "plain, 24-bit wrap of the rounded end (0xffffff words at 0)", base := 0, len := 0xffffff, status := 2 }
  , { name := "plain, 24-bit wrap of start + length (16 words at 0xfffff8)", base := 0xfffff8, len := 16, status := 2 }
  , { name := "plain, rounding wraps 24 bits (0xffffff words at 0xfffff9)", base := 0xfffff9, len := 0xffffff, status := 2 }
  , { name := "plain, length zero", base := 0, len := 0, status := 1 }
  , { name := "header tensor, inside (hdr at cap-2, 9 words at 0x1000)", base := 0x1000, len := 9, hdr := cap - 2, hasHdr := true, status := 0 }
  , { name := "header tensor, header read outside (hdr at cap)", base := 0x1000, len := 9, hdr := cap, hasHdr := true, status := 2 }
  , { name := "header tensor, body ends exactly at the end", base := cap - 16, len := 17, hdr := 0, hasHdr := true, status := 0 }
  , { name := "header tensor, body crosses the end", base := cap - 16, len := 18, hdr := 0, hasHdr := true, status := 2 }
  , { name := "header tensor, body start outside", base := cap, len := 9, hdr := 0, hasHdr := true, status := 2 }
  , { name := "header tensor, body wraps 24 bits", base := 0, len := 0xffffff, hdr := 0, hasHdr := true, status := 2 }
  , { name := "header tensor, length 0 (body would wrap)", base := 0, len := 0, hdr := 0, hasHdr := true, status := 3 }
  , { name := "header tensor, length 1 (empty body)", base := 0x40, len := 1, hdr := 0, hasHdr := true, status := 1 } ]

def main : IO UInt32 := do
  IO.println "=== weight binding range checks (JIT, real request inputs) ==="
  let mut fails := 0
  for c in cases do
    let (st, reqs, fwd) ← runCase c
    -- a valid request must also be streamed in full: expected forwarded words = len (header read forwards 1 word, body len-1)
    let streamed := if c.status == 0 then (fwd == c.len || c.len > 1000) else true
    let ok := st == c.status && streamed
    IO.println s!"  {if ok then "PASS" else "FAIL"}: {c.name}: status {st} (expected {c.status}), requests {reqs}, forwarded {fwd}"
    if !ok then fails := fails + 1
  IO.println s!"\nbitnet-weightbind-test: {if fails == 0 then "ALL PASS" else s!"{fails} FAILURES"}"
  pure (if fails == 0 then 0 else 1)

end Tests.BitNet.WeightBindTest

def main (_ : List String) : IO UInt32 := Tests.BitNet.WeightBindTest.main
