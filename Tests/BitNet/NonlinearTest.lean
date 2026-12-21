/-
  BitNet nonlinear units — JIT simulation test (`IP/BitNet/Nonlinear/*.lean`).

  Units: recip, rsqrt, exp, squared ReLU, RoPE, RMSNorm (3 kinds: attn_norm/ffn_norm/final_norm = 19/46 bit, subln = 16/40,
  ffn_subln = 19/48 with D=1280), softmax+PV.  Every output is compared bit for bit with `fxref.py` (`rec_cfg()`),
  golden files from `notes/bitnet-tang20k/nonlinear/gen_golden.py` (seeded synthetic inputs, no model weights).

  * One pure acceptance predicate `accepts`: exact output count, outputs in order with exact values, run completed, not
    timed out.  Meta-controls (wrong value, missing / extra / reordered output, timeout, not completed) must be rejected.
  * Every input is validated against the documented domain BEFORE it is converted to a BitVec; out-of-domain
    configurations must be rejected.
  * Negative controls: variants with a table index off by one / a wrong shift must be detected by the predicate.
  * The test exits non-zero on any mismatch, accepted meta-control, accepted out-of-domain configuration or undetected fault.

  Run:  lake exe bitnet-nonlinear-test [GOLDEN_DIR]      (default Tests/BitNet/golden/nonlinear)
-/

import Sparkle
import IP.BitNet.Nonlinear.Units
import IP.BitNet.Nonlinear.RmsNorm
import IP.BitNet.Nonlinear.Softmax
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.BitNet.Nonlinear

namespace Sparkle.Tests.BitNet.NonlinearTest

abbrev D := defaultDomain

/-- One simulation step: inputs as Nat (BitVec-encoded, in parameter order), returns the packed output. -/
abbrev StepFn := Array Nat → IO Nat

@[reducible] def dummy : Nat := 0

-- ---------------------------------------------------------------------------------------------
-- DUT wrappers (generated: unit variants; `I` = table index off by one, `S` = wrong shift)
-- ---------------------------------------------------------------------------------------------
def recip0 (v : Signal D Bool) (a : Signal D (BitVec 22)) := recipUnit v a
#synthesizeVerilog recip0
#sim recip0
def mk_recip0 : IO StepFn := do
  let sim ← recip0.Sim.load
  pure fun ins => do
    let inp : recip0.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 22 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def recipI (v : Signal D Bool) (a : Signal D (BitVec 22)) := recipUnit v a 1 0
#sim recipI
def mk_recipI : IO StepFn := do
  let sim ← recipI.Sim.load
  pure fun ins => do
    let inp : recipI.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 22 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def recipS (v : Signal D Bool) (a : Signal D (BitVec 22)) := recipUnit v a 0 1
#sim recipS
def mk_recipS : IO StepFn := do
  let sim ← recipS.Sim.load
  pure fun ins => do
    let inp : recipS.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 22 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def rsqrt0 (v : Signal D Bool) (a : Signal D (BitVec 48)) := rsqrtUnit v a
#synthesizeVerilog rsqrt0
#sim rsqrt0
def mk_rsqrt0 : IO StepFn := do
  let sim ← rsqrt0.Sim.load
  pure fun ins => do
    let inp : rsqrt0.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 48 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def rsqrtI (v : Signal D Bool) (a : Signal D (BitVec 48)) := rsqrtUnit v a 1 0
#sim rsqrtI
def mk_rsqrtI : IO StepFn := do
  let sim ← rsqrtI.Sim.load
  pure fun ins => do
    let inp : rsqrtI.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 48 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def rsqrtS (v : Signal D Bool) (a : Signal D (BitVec 48)) := rsqrtUnit v a 0 1
#sim rsqrtS
def mk_rsqrtS : IO StepFn := do
  let sim ← rsqrtS.Sim.load
  pure fun ins => do
    let inp : rsqrtS.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 48 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def exp0 (v : Signal D Bool) (a : Signal D (BitVec 15)) := expUnit v a
#synthesizeVerilog exp0
#sim exp0
def mk_exp0 : IO StepFn := do
  let sim ← exp0.Sim.load
  pure fun ins => do
    let inp : exp0.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 15 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def expI (v : Signal D Bool) (a : Signal D (BitVec 15)) := expUnit v a 1 0
#sim expI
def mk_expI : IO StepFn := do
  let sim ← expI.Sim.load
  pure fun ins => do
    let inp : expI.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 15 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def expS (v : Signal D Bool) (a : Signal D (BitVec 15)) := expUnit v a 0 1
#sim expS
def mk_expS : IO StepFn := do
  let sim ← expS.Sim.load
  pure fun ins => do
    let inp : expS.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 15 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def relu0 (v : Signal D Bool) (a : Signal D (BitVec 17)) := reluSqUnit v a
#synthesizeVerilog relu0
#sim relu0
def mk_relu0 : IO StepFn := do
  let sim ← relu0.Sim.load
  pure fun ins => do
    let inp : relu0.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 17 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def reluS (v : Signal D Bool) (a : Signal D (BitVec 17)) := reluSqUnit v a 1
#sim reluS
def mk_reluS : IO StepFn := do
  let sim ← reluS.Sim.load
  pure fun ins => do
    let inp : reluS.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_a := BitVec.ofNat 17 ins[1]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def rope0 (v : Signal D Bool) (t : Signal D (BitVec 8)) (j : Signal D (BitVec 5)) (a : Signal D (BitVec 15)) (b : Signal D (BitVec 15)) := ropeUnit v t j a b
#synthesizeVerilog rope0
#sim rope0
def mk_rope0 : IO StepFn := do
  let sim ← rope0.Sim.load
  pure fun ins => do
    let inp : rope0.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_t := BitVec.ofNat 8 ins[1]!, _gen_j := BitVec.ofNat 5 ins[2]!, _gen_a := BitVec.ofNat 15 ins[3]!, _gen_b := BitVec.ofNat 15 ins[4]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def ropeI (v : Signal D Bool) (t : Signal D (BitVec 8)) (j : Signal D (BitVec 5)) (a : Signal D (BitVec 15)) (b : Signal D (BitVec 15)) := ropeUnit v t j a b 1 0
#sim ropeI
def mk_ropeI : IO StepFn := do
  let sim ← ropeI.Sim.load
  pure fun ins => do
    let inp : ropeI.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_t := BitVec.ofNat 8 ins[1]!, _gen_j := BitVec.ofNat 5 ins[2]!, _gen_a := BitVec.ofNat 15 ins[3]!, _gen_b := BitVec.ofNat 15 ins[4]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def ropeS (v : Signal D Bool) (t : Signal D (BitVec 8)) (j : Signal D (BitVec 5)) (a : Signal D (BitVec 15)) (b : Signal D (BitVec 15)) := ropeUnit v t j a b 0 1
#sim ropeS
def mk_ropeS : IO StepFn := do
  let sim ← ropeS.Sim.load
  pure fun ins => do
    let inp : ropeS.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_t := BitVec.ofNat 8 ins[1]!, _gen_j := BitVec.ofNat 5 ins[2]!, _gen_a := BitVec.ofNat 15 ins[3]!, _gen_b := BitVec.ofNat 15 ins[4]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def rmsA0 (v : Signal D Bool) (x : Signal D (BitVec 19)) (l : Signal D Bool) (e : Signal D (BitVec 24)) (w : Signal D (BitVec 19)) := rmsNormUnit 19 46 v x l e w
#synthesizeVerilog rmsA0
#sim rmsA0
def mk_rmsA0 : IO StepFn := do
  let sim ← rmsA0.Sim.load
  pure fun ins => do
    let inp : rmsA0.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_x := BitVec.ofNat 19 ins[1]!, _gen_l := BitVec.ofNat 1 ins[2]!, _gen_e := BitVec.ofNat 24 ins[3]!, _gen_w := BitVec.ofNat 19 ins[4]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def rmsB0 (v : Signal D Bool) (x : Signal D (BitVec 16)) (l : Signal D Bool) (e : Signal D (BitVec 24)) (w : Signal D (BitVec 19)) := rmsNormUnit 16 40 v x l e w
#synthesizeVerilog rmsB0
#sim rmsB0
def mk_rmsB0 : IO StepFn := do
  let sim ← rmsB0.Sim.load
  pure fun ins => do
    let inp : rmsB0.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_x := BitVec.ofNat 16 ins[1]!, _gen_l := BitVec.ofNat 1 ins[2]!, _gen_e := BitVec.ofNat 24 ins[3]!, _gen_w := BitVec.ofNat 19 ins[4]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def rmsC0 (v : Signal D Bool) (x : Signal D (BitVec 19)) (l : Signal D Bool) (e : Signal D (BitVec 24)) (w : Signal D (BitVec 19)) := rmsNormUnit 19 48 v x l e w
#synthesizeVerilog rmsC0
#sim rmsC0
def mk_rmsC0 : IO StepFn := do
  let sim ← rmsC0.Sim.load
  pure fun ins => do
    let inp : rmsC0.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_x := BitVec.ofNat 19 ins[1]!, _gen_l := BitVec.ofNat 1 ins[2]!, _gen_e := BitVec.ofNat 24 ins[3]!, _gen_w := BitVec.ofNat 19 ins[4]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def rmsAI (v : Signal D Bool) (x : Signal D (BitVec 19)) (l : Signal D Bool) (e : Signal D (BitVec 24)) (w : Signal D (BitVec 19)) := rmsNormUnit 19 46 v x l e w 1 0
#sim rmsAI
def mk_rmsAI : IO StepFn := do
  let sim ← rmsAI.Sim.load
  pure fun ins => do
    let inp : rmsAI.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_x := BitVec.ofNat 19 ins[1]!, _gen_l := BitVec.ofNat 1 ins[2]!, _gen_e := BitVec.ofNat 24 ins[3]!, _gen_w := BitVec.ofNat 19 ins[4]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def rmsAS (v : Signal D Bool) (x : Signal D (BitVec 19)) (l : Signal D Bool) (e : Signal D (BitVec 24)) (w : Signal D (BitVec 19)) := rmsNormUnit 19 46 v x l e w 0 1
#sim rmsAS
def mk_rmsAS : IO StepFn := do
  let sim ← rmsAS.Sim.load
  pure fun ins => do
    let inp : rmsAS.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_x := BitVec.ofNat 19 ins[1]!, _gen_l := BitVec.ofNat 1 ins[2]!, _gen_e := BitVec.ofNat 24 ins[3]!, _gen_w := BitVec.ofNat 19 ins[4]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def sm0 (v : Signal D Bool) (s : Signal D (BitVec 15)) (l : Signal D Bool) (n : Signal D (BitVec 6)) (q : Signal D (BitVec 8)) (a : Signal D (BitVec 15)) := softmaxPVUnit v s l n q a
#synthesizeVerilog sm0
#sim sm0
def mk_sm0 : IO StepFn := do
  let sim ← sm0.Sim.load
  pure fun ins => do
    let inp : sm0.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_s := BitVec.ofNat 15 ins[1]!, _gen_l := BitVec.ofNat 1 ins[2]!, _gen_n := BitVec.ofNat 6 ins[3]!, _gen_q := BitVec.ofNat 8 ins[4]!, _gen_a := BitVec.ofNat 15 ins[5]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def smI (v : Signal D Bool) (s : Signal D (BitVec 15)) (l : Signal D Bool) (n : Signal D (BitVec 6)) (q : Signal D (BitVec 8)) (a : Signal D (BitVec 15)) := softmaxPVUnit v s l n q a 1 0
#sim smI
def mk_smI : IO StepFn := do
  let sim ← smI.Sim.load
  pure fun ins => do
    let inp : smI.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_s := BitVec.ofNat 15 ins[1]!, _gen_l := BitVec.ofNat 1 ins[2]!, _gen_n := BitVec.ofNat 6 ins[3]!, _gen_q := BitVec.ofNat 8 ins[4]!, _gen_a := BitVec.ofNat 15 ins[5]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat

def smS (v : Signal D Bool) (s : Signal D (BitVec 15)) (l : Signal D Bool) (n : Signal D (BitVec 6)) (q : Signal D (BitVec 8)) (a : Signal D (BitVec 15)) := softmaxPVUnit v s l n q a 0 1
#sim smS
def mk_smS : IO StepFn := do
  let sim ← smS.Sim.load
  pure fun ins => do
    let inp : smS.Sim.SimInput := { _gen_v := BitVec.ofNat 1 ins[0]!, _gen_s := BitVec.ofNat 15 ins[1]!, _gen_l := BitVec.ofNat 1 ins[2]!, _gen_n := BitVec.ofNat 6 ins[3]!, _gen_q := BitVec.ofNat 8 ins[4]!, _gen_a := BitVec.ofNat 15 ins[5]! }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure o.out.toNat



-- ---------------------------------------------------------------------------------------------
-- helpers
-- ---------------------------------------------------------------------------------------------
def bitsN (x lo len : Nat) : Nat := (x / 2 ^ lo) % 2 ^ len
def sgn (w v : Nat) : Int := if v ≥ 2 ^ (w - 1) then (v : Int) - 2 ^ w else (v : Int)
def enc (w : Nat) (v : Int) : Nat := (BitVec.ofInt w v).toNat

def readLines (path : String) : IO (Array String) := do
  let s ← IO.FS.readFile path
  pure ((s.splitOn "\n").filter (fun l => l.trimAscii.toString ≠ "")).toArray

def parseInts (s : String) : Array Int :=
  ((s.splitOn " ").filter (fun w => w ≠ "")).toArray.map (fun w => w.toInt!)

/-- Result of one run (a plain record so the predicate can be exercised on made-up records). -/
structure Run where
  outs : Array Int       -- flattened output fields, in output order
  completed : Bool       -- the unit was seen to finish (last marker / drained)
  timedOut : Bool        -- step budget exhausted

/-- THE acceptance predicate: not timed out, completed, exact output count, exact values in order. -/
def accepts (expected : Array Int) (r : Run) : Bool :=
  !r.timedOut && r.completed && r.outs.size == expected.size && r.outs == expected

-- domain validation (before any BitVec conversion) -------------------------------------------
def rng (name : String) (v lo hi : Int) : List String :=
  if lo ≤ v ∧ v ≤ hi then [] else [s!"{name}={v} outside [{lo}, {hi}]"]
def dRecip (a : Int) := rng "recip a" a 1 (2 ^ 22 - 1)
def dRsqrt (s : Int) := rng "rsqrt ss" s 1 (2 ^ 48 - 1)
def dExp (d : Int) := rng "exp d" d 0 (2 ^ 15 - 1)
def dRelu (u : Int) := rng "relu u" u (-(2 ^ 16)) (2 ^ 16 - 1)
def dRope (t j a b : Int) :=
  rng "rope t" t 0 255 ++ rng "rope j" j 0 19 ++ rng "rope a1" a (-(2 ^ 14)) (2 ^ 14 - 1) ++ rng "rope a2" b (-(2 ^ 14)) (2 ^ 14 - 1)
/-- RMSNorm: D in 1..2048, x in inW-bit signed, wq 19-bit signed, eps < 2^24, 1 <= D*4^(inW-1)+eps < 2^(ssW-1) is the
    worst case of ss + eps (so the ssW-bit accumulator cannot wrap), ssW <= 48 (rsqrt input). -/
def dRms (inW ssW D : Nat) (eps : Int) (xs wq : Array Int) : List String :=
  rng "rms D" D 1 2048 ++ rng "rms eps" eps 0 (2 ^ 24 - 1)
  ++ (if ssW ≤ 48 then [] else [s!"ssW={ssW} > 48"])
  ++ (if (D : Int) * 4 ^ (inW - 1) + eps < 2 ^ (ssW - 1) then [] else [s!"worst-case ss+eps {(D : Int) * 4 ^ (inW - 1) + eps} >= 2^{ssW - 1}"])
  ++ (if xs.size == D then [] else [s!"x length {xs.size} /= D {D}"])
  ++ xs.toList.flatMap (fun x => rng "rms x" x (-(2 ^ (inW - 1))) (2 ^ (inW - 1) - 1))
  ++ (if wq.size ≥ D then [] else ["wq shorter than D"])
  ++ wq.toList.flatMap (fun w => rng "rms wq" w (-(2 ^ 18)) (2 ^ 18 - 1))
def dSoftmax (T HD : Nat) (sc va vq : Array Int) : List String :=
  rng "softmax T" T 1 256 ++ rng "softmax HD" HD 1 64
  ++ (if sc.size == T ∧ va.size == T ∧ vq.size == T * HD then [] else ["array sizes do not match T / HD"])
  ++ sc.toList.flatMap (fun s => rng "score" s (-(2 ^ 14)) (2 ^ 14 - 1))
  ++ va.toList.flatMap (fun a => rng "a_v" a 0 (2 ^ 14))
  ++ vq.toList.flatMap (fun q => rng "vq" q (-128) 127)

def orThrow (what : String) (errs : List String) : IO Unit :=
  if errs.isEmpty then pure () else throw (IO.userError s!"{what}: outside the supported domain: {errs.take 3}")

-- ---------------------------------------------------------------------------------------------
-- drivers
-- ---------------------------------------------------------------------------------------------
/-- Streaming unit: items (first element = valid flag 1) are issued with a bubble after every third one, the rest of
    the time the inputs are idle (valid 0).  `vOut`/`dec` decode the packed output.  Returns the run and the measured
    latency (cycles from the first input to the first valid output). -/
def runStream (step : StepFn) (nIn : Nat) (items : Array (Array Nat)) (vOut : Nat → Bool) (dec : Nat → Array Int)
    (lat : Nat) : IO (Run × Nat) := do
  let idle : Array Nat := Array.replicate nIn 0
  let slot (i : Nat) : Nat := i + i / 3
  let total := (if items.isEmpty then 0 else slot (items.size - 1) + 1) + lat + 6
  let mut outs : Array Int := #[]
  let mut firstOut : Option Nat := none
  let mut nxt := 0
  for t in [0:total] do
    let ins := if nxt < items.size ∧ slot nxt == t then items[nxt]! else idle
    if nxt < items.size ∧ slot nxt == t then nxt := nxt + 1
    let o ← step ins
    if vOut o then
      outs := outs ++ dec o
      if firstOut.isNone then firstOut := some t
  pure ({ outs := outs, completed := nxt == items.size, timedOut := false }, firstOut.getD 0)

structure RmsCase where
  name : String
  x : Array Int
  eps : Int
  y : Array Int
  deriving Inhabited

/-- RMSNorm driver: cases back to back on ONE simulator; the next vector starts as soon as `ready` rises again (the output
    pipeline of the previous vector may still be draining).  wq_i is supplied one cycle after the address (BSRAM model). -/
def runRms (step : StepFn) (inW : Nat) (wq : Array Int) (cases : Array RmsCase) : IO (Run × Array (String × Nat)) := do
  let mut outs : Array Int := #[]
  let mut ci := 0
  let mut ei := 0
  let mut mode := 0           -- 0 feeding, 1 wait for ready to drop, 2 wait for ready
  let mut prevAddr := 0
  let mut olCount := 0
  let mut cur := 0
  let mut starts : Array Nat := #[]
  let mut cyc : Array (String × Nat) := #[]
  let budget := cases.foldl (fun a c => a + 4 * c.x.size + 60) 100
  let mut t := 0
  let mut timedOut := false
  while olCount < cases.size do
    if t ≥ budget then
      timedOut := true
      break
    let feeding := mode == 0 ∧ ci < cases.size
    if feeding ∧ ei == 0 then
      starts := starts.push t
      cur := ci
    let c := cases[cur]!
    let xv := if feeding then enc inW (c.x[ei]!) else 0
    let ins : Array Nat := #[if feeding then 1 else 0, xv, if feeding ∧ ei + 1 == c.x.size then 1 else 0,
                             enc 24 c.eps, enc 19 (wq[prevAddr]!)]
    let o ← step ins
    if feeding then
      ei := ei + 1
      if ei == c.x.size then
        ei := 0
        ci := ci + 1
        mode := 1
    else if mode == 1 ∧ bitsN o 31 1 == 0 then
      mode := 2
    else if mode == 2 ∧ bitsN o 31 1 == 1 then
      mode := 0
    prevAddr := bitsN o 20 11
    if bitsN o 19 1 == 1 then outs := outs.push (sgn 18 (bitsN o 1 18))
    if bitsN o 0 1 == 1 then
      cyc := cyc.push (cases[olCount]!.name, t - starts[olCount]!)
      olCount := olCount + 1
    t := t + 1
  pure ({ outs := outs, completed := olCount == cases.size, timedOut := timedOut }, cyc)

structure SmCase where
  name : String
  T : Nat
  HD : Nat
  s : Array Int
  a : Array Int
  v : Array Int
  y : Array Int
  deriving Inhabited

/-- Softmax+PV driver: heads back to back on one simulator.  a_v[t] and vq[t][d] are supplied one cycle after (kvT, kvD). -/
def runSoftmax (step : StepFn) (cases : Array SmCase) : IO (Run × Array (String × Nat)) := do
  let mut outs : Array Int := #[]
  let mut ci := 0
  let mut ei := 0
  let mut mode := 0
  let mut pT := 0
  let mut pD := 0
  let mut olCount := 0
  let mut cur := 0
  let mut starts : Array Nat := #[]
  let mut cyc : Array (String × Nat) := #[]
  let budget := cases.foldl (fun a c => a + 3 * c.T + c.T * c.HD * 2 + 80) 100
  let mut t := 0
  let mut timedOut := false
  while olCount < cases.size do
    if t ≥ budget then
      timedOut := true
      break
    let feeding := mode == 0 ∧ ci < cases.size
    if feeding ∧ ei == 0 then
      starts := starts.push t
      cur := ci
    let c := cases[cur]!
    let sv := if feeding then enc 15 (c.s[ei]!) else 0
    let ins : Array Nat := #[if feeding then 1 else 0, sv, if feeding ∧ ei + 1 == c.T then 1 else 0,
                             enc 6 ((c.HD : Int) - 1), enc 8 (c.v.getD (pT * c.HD + pD) 0), enc 15 (c.a.getD pT 0)]
    let o ← step ins
    if feeding then
      ei := ei + 1
      if ei == c.T then
        ei := 0
        ci := ci + 1
        mode := 1
    else if mode == 1 ∧ bitsN o 32 1 == 0 then
      mode := 2
    else if mode == 2 ∧ bitsN o 32 1 == 1 then
      mode := 0
    pT := bitsN o 24 8
    pD := bitsN o 18 6
    if bitsN o 17 1 == 1 then outs := outs.push (sgn 16 (bitsN o 1 16))
    if bitsN o 0 1 == 1 then
      cyc := cyc.push (cases[olCount]!.name, t - starts[olCount]!)
      olCount := olCount + 1
    t := t + 1
  pure ({ outs := outs, completed := olCount == cases.size, timedOut := timedOut }, cyc)

-- ---------------------------------------------------------------------------------------------
-- per-unit runs (return the run and the expected flattened outputs)
-- ---------------------------------------------------------------------------------------------
abbrev UnitRun := IO StepFn → IO (Run × Array Int)

def runRecipLike (file : String) (w : Nat) (dom : Int → List String) (swap : Bool) (dir : String) (mk : IO StepFn) :
    IO (Run × Array Int) := do
  let ls ← readLines s!"{dir}/{file}"
  let recs := ls.map parseInts
  let mut items : Array (Array Nat) := #[]
  let mut exp : Array Int := #[]
  for r in recs do
    orThrow s!"{file} input" (dom r[0]!)
    items := items.push #[1, enc w r[0]!]
    exp := exp.push r[2]!      -- n (recip) / e (rsqrt)
    exp := exp.push r[1]!      -- r
  let step ← mk
  let (run, lat) ← runStream step 2 items (fun o => bitsN o 19 1 == 1) (fun o => #[(bitsN o 13 6 : Int), (bitsN o 0 13 : Int)]) 2
  if !swap then IO.println s!"    {file}: {recs.size} vectors, latency {lat} cycles"
  pure (run, exp)

def runExp (dir : String) (mk : IO StepFn) : IO (Run × Array Int) := do
  let recs := (← readLines s!"{dir}/exp.txt").map parseInts
  let mut items : Array (Array Nat) := #[]
  let mut exp : Array Int := #[]
  for r in recs do
    orThrow "exp input" (dExp r[0]!)
    items := items.push #[1, enc 15 r[0]!]
    exp := exp.push r[1]!
  let step ← mk
  let (run, lat) ← runStream step 2 items (fun o => bitsN o 14 1 == 1) (fun o => #[(bitsN o 0 14 : Int)]) 2
  IO.println s!"    exp.txt: {recs.size} vectors, latency {lat} cycles"
  pure (run, exp)

def runRelu (dir : String) (mk : IO StepFn) : IO (Run × Array Int) := do
  let recs := (← readLines s!"{dir}/relu.txt").map parseInts
  let mut items : Array (Array Nat) := #[]
  let mut exp : Array Int := #[]
  for r in recs do
    orThrow "relu input" (dRelu r[0]!)
    items := items.push #[1, enc 17 r[0]!]
    exp := exp.push r[1]!
  let step ← mk
  let (run, lat) ← runStream step 2 items (fun o => bitsN o 19 1 == 1) (fun o => #[sgn 19 (bitsN o 0 19)]) 1
  IO.println s!"    relu.txt: {recs.size} vectors, latency {lat} cycles"
  pure (run, exp)

def runRope (dir : String) (mk : IO StepFn) : IO (Run × Array Int) := do
  let recs := (← readLines s!"{dir}/rope.txt").map parseInts
  let mut items : Array (Array Nat) := #[]
  let mut exp : Array Int := #[]
  for r in recs do
    orThrow "rope input" (dRope r[0]! r[1]! r[2]! r[3]!)
    items := items.push #[1, enc 8 r[0]!, enc 5 r[1]!, enc 15 r[2]!, enc 15 r[3]!]
    exp := exp.push r[4]!
    exp := exp.push r[5]!
  let step ← mk
  let (run, lat) ← runStream step 5 items (fun o => bitsN o 30 1 == 1) (fun o => #[sgn 15 (bitsN o 15 15), sgn 15 (bitsN o 0 15)]) 2
  IO.println s!"    rope.txt: {recs.size} pairs, latency {lat} cycles"
  pure (run, exp)

/-- Parse rms.txt: per kind a header, the weights and the cases. -/
def loadRms (dir : String) : IO (Array (String × Nat × Nat × Nat × Array Int × Array RmsCase)) := do
  let ls ← readLines s!"{dir}/rms.txt"
  let mut res : Array (String × Nat × Nat × Nat × Array Int × Array RmsCase) := #[]
  let mut i := 0
  while i < ls.size do
    let hd := ls[i]!.splitOn " "
    if hd[0]! == "kind" then
      let wq := parseInts ((ls[i + 1]!).drop 2).toString
      let mut cs : Array RmsCase := #[]
      i := i + 2
      while i < ls.size ∧ (ls[i]!).startsWith "case" do
        let h := ls[i]!.splitOn " "
        cs := cs.push { name := h[1]!, eps := h[2]!.toInt!, x := parseInts ((ls[i + 1]!).drop 2).toString,
                        y := parseInts ((ls[i + 2]!).drop 2).toString }
        i := i + 3
      res := res.push (hd[1]!, hd[2]!.toNat!, hd[3]!.toNat!, hd[4]!.toNat!, wq, cs)
    else
      i := i + 1
  pure res

def runRmsKind (dir kind : String) (ssW : Nat) (maxCases : Nat) (mk : IO StepFn) : IO (Run × Array Int) := do
  let ks ← loadRms dir
  let some (_, Dm, inW, _, wq, cs) := ks.find? (fun k => k.1 == kind) | throw (IO.userError s!"kind {kind} missing")
  let cs := cs.extract 0 maxCases
  for c in cs do orThrow s!"rms {kind}/{c.name}" (dRms inW ssW Dm c.eps c.x wq)
  let step ← mk
  let (run, cyc) ← runRms step inW wq cs
  IO.println s!"    rms {kind} (D={Dm}, in {inW} bit, ss {ssW} bit): {cs.size} vectors, cycles first-input..last-output {cyc.toList}"
  pure (run, cs.foldl (fun a c => a ++ c.y) #[])

def loadSoftmax (dir : String) : IO (Array SmCase) := do
  let ls ← readLines s!"{dir}/softmax.txt"
  let mut cs : Array SmCase := #[]
  let mut i := 0
  while i + 4 < ls.size + 0 do
    let h := ls[i]!.splitOn " "
    cs := cs.push { name := h[1]!, T := h[2]!.toNat!, HD := h[3]!.toNat!, s := parseInts ((ls[i + 1]!).drop 2).toString,
                    a := parseInts ((ls[i + 2]!).drop 2).toString, v := parseInts ((ls[i + 3]!).drop 2).toString,
                    y := parseInts ((ls[i + 4]!).drop 2).toString }
    i := i + 5
  pure cs

def runSm (dir : String) (maxCases : Nat) (mk : IO StepFn) : IO (Run × Array Int) := do
  let cs := (← loadSoftmax dir).extract 0 maxCases
  for c in cs do orThrow s!"softmax {c.name}" (dSoftmax c.T c.HD c.s c.a c.v)
  let step ← mk
  let (run, cyc) ← runSoftmax step cs
  IO.println s!"    softmax+PV: {cs.size} heads, cycles first-score..last-output {cyc.toList}"
  pure (run, cs.foldl (fun a c => a ++ c.y) #[])

-- ---------------------------------------------------------------------------------------------
-- main
-- ---------------------------------------------------------------------------------------------
def main (args : List String) : IO UInt32 := do
  let dir := args.headD "Tests/BitNet/golden/nonlinear"
  IO.println s!"=== BitNet nonlinear units: JIT simulation vs fxref (golden dir: {dir}) ==="
  unless (← System.FilePath.pathExists s!"{dir}/tables.txt") do
    IO.eprintln s!"golden directory {dir} not found"
    return 1
  let mut fails := 0
  let check := fun (msg : String) (ok : Bool) => do
    IO.println s!"  [{if ok then "ok" else "FAIL"}] {msg}"
    pure (if ok then 0 else 1)

  -- 0. acceptance predicate meta-controls
  IO.println "\n-- acceptance meta-controls (bad run records must be rejected) --"
  let e : Array Int := #[3, -1, 4, 1, 5, -9]
  let good : Run := { outs := e, completed := true, timedOut := false }
  let metas : List (String × Run × Bool) :=
    [ ("good record", good, true)
    , ("wrong value", { good with outs := good.outs.set! 2 5 }, false)
    , ("missing output", { good with outs := good.outs.pop }, false)
    , ("extra output", { good with outs := good.outs.push 0 }, false)
    , ("reordered outputs", { good with outs := (good.outs.set! 0 (-1)).set! 1 3 }, false)
    , ("timeout flag", { good with timedOut := true }, false)
    , ("not completed", { good with completed := false }, false)
    , ("timeout and not completed", { good with completed := false, timedOut := true }, false)
    , ("empty record", { good with outs := #[] }, false) ]
  for (nm, r, want) in metas do
    fails := fails + (← check s!"meta-control {nm}: {if want then "accepted" else "rejected"}" (accepts e r == want))

  -- 1. tables equal fxref's
  IO.println "\n-- constant tables (generated Lean literals vs fxref arrays) --"
  let tl ← readLines s!"{dir}/tables.txt"
  let tab := fun (k : String) => (tl.find? (fun l => l.startsWith (k ++ " "))).map (fun l => parseInts (l.drop (k.length + 1)).toString)
  fails := fails + (← check "rsqrt table (49 x 13 bit)" (tab "rsqrt" == some (Tables.rsqrtL.map (fun (v : Nat) => (v : Int)))))
  fails := fails + (← check "recip table (17 x 13 bit)" (tab "recip" == some (Tables.recipL.map (fun (v : Nat) => (v : Int)))))
  fails := fails + (← check "exp table 2^-f (17 x 13 bit)" (tab "exp" == some (Tables.expL.map (fun (v : Nat) => (v : Int)))))
  fails := fails + (← check "log2(e) constant" (tab "l2e" == some #[(Tables.l2e : Int)]))
  fails := fails + (← check "1/127 constant CV" (tab "cv" == some #[(Tables.cvConst : Int)]))
  let cks : Array Nat → Nat := fun (t : Array Nat) =>
    (t.foldl (fun (acc : Nat × Nat) (v : Nat) =>
      let s : Int := if v ≥ 2 ^ 13 then (v : Int) - 2 ^ 14 else (v : Int)
      (acc.1 + 1, acc.2 + acc.1 * ((s % 65536).toNat))) (1, 0)).2 % 2 ^ 61
  fails := fails + (← check "RoPE cos table (5120 x 14 bit): size + checksum" (tab "cos" == some #[(5120 : Int), (cks Tables.cosTab : Nat)]))
  fails := fails + (← check "RoPE sin table (5120 x 14 bit): size + checksum" (tab "sin" == some #[(5120 : Int), (cks Tables.sinTab : Nat)]))

  -- 2. domain validation
  IO.println "\n-- domain validation (out-of-domain configurations must be rejected before any BitVec conversion) --"
  let oneWq : Array Int := Array.replicate 1280 70000
  let bad : List (String × List String) :=
    [ ("recip a = 0", dRecip 0), ("recip a = 2^22", dRecip (2 ^ 22)), ("rsqrt ss = 0", dRsqrt 0), ("rsqrt ss = 2^48", dRsqrt (2 ^ 48))
    , ("exp d = 2^15", dExp (2 ^ 15)), ("exp d = -1", dExp (-1)), ("relu u = 2^16", dRelu (2 ^ 16))
    , ("rope t = 256", dRope 256 0 0 0), ("rope j = 20", dRope 0 20 0 0), ("rope a1 = 2^14", dRope 0 0 (2 ^ 14) 0)
    , ("rms D=1280 on the 46-bit ss register (needs 48)", dRms 19 46 1280 21475 (Array.replicate 1280 0) oneWq)
    , ("rms D=2049", dRms 19 48 2049 0 (Array.replicate 2049 0) (Array.replicate 2049 0))
    , ("rms x = 2^18 on a 19-bit input", dRms 19 46 3 5368 #[0, 2 ^ 18, 0] oneWq)
    , ("rms wq = 2^18", dRms 19 46 2 5368 #[0, 0] #[0, 2 ^ 18])
    , ("rms eps = 2^24", dRms 19 48 2 (2 ^ 24) #[0, 0] oneWq)
    , ("softmax T = 257", dSoftmax 257 1 (Array.replicate 257 0) (Array.replicate 257 1) (Array.replicate 257 0))
    , ("softmax a_v = 2^14 + 1", dSoftmax 1 1 #[0] #[2 ^ 14 + 1] #[0])
    , ("softmax score = 2^14", dSoftmax 1 1 #[2 ^ 14] #[1] #[0])
    , ("softmax vq = 128", dSoftmax 1 1 #[0] #[1] #[128]) ]
  for (nm, errs) in bad do
    fails := fails + (← check s!"out-of-domain rejected: {nm}" (!errs.isEmpty))
  let good : List (String × List String) :=
    [ ("recip a = 2^22 - 1", dRecip (2 ^ 22 - 1)), ("rsqrt ss = 2^48 - 1", dRsqrt (2 ^ 48 - 1)), ("exp d = 2^15 - 1", dExp (2 ^ 15 - 1))
    , ("relu u = -2^16", dRelu (-(2 ^ 16))), ("rope t = 255 j = 19", dRope 255 19 (-(2 ^ 14)) (2 ^ 14 - 1))
    , ("rms D=1280 ffn_subln on 48 bit", dRms 19 48 1280 21475 (Array.replicate 1280 (-(2 ^ 18))) oneWq) ]
  for (nm, errs) in good do
    fails := fails + (← check s!"in-domain accepted: {nm}" errs.isEmpty)

  -- 3. units vs fxref
  let accept := fun (nm : String) (r : Run × Array Int) => do
    let ok := accepts r.2 r.1
    check s!"{nm}: {r.2.size} output values bit-exact, in order, complete" ok
  let reject := fun (nm : String) (r : Run × Array Int) => do
    let bitsDiff := (List.range r.2.size).filter (fun i => r.1.outs[i]? != some r.2[i]!) |>.length
    check s!"negative control {nm}: detected ({bitsDiff} of {r.2.size} values differ)" (!accepts r.2 r.1)
  IO.println "\n-- units against the fxref golden --"
  fails := fails + (← accept "recip" (← runRecipLike "recip.txt" 22 dRecip false dir mk_recip0))
  fails := fails + (← accept "rsqrt" (← runRecipLike "rsqrt.txt" 48 dRsqrt false dir mk_rsqrt0))
  fails := fails + (← accept "exp" (← runExp dir mk_exp0))
  fails := fails + (← accept "squared ReLU" (← runRelu dir mk_relu0))
  fails := fails + (← accept "RoPE" (← runRope dir mk_rope0))
  fails := fails + (← accept "RMSNorm attn_norm kind (D=320, 19 bit in, 46 bit ss)" (← runRmsKind dir "attn" 46 100 mk_rmsA0))
  fails := fails + (← accept "RMSNorm subln kind (D=320, 16 bit in, 40 bit ss)" (← runRmsKind dir "subln" 40 100 mk_rmsB0))
  fails := fails + (← accept "RMSNorm ffn_subln kind (D=1280, 19 bit in, 48 bit ss)" (← runRmsKind dir "ffn_subln" 48 100 mk_rmsC0))
  fails := fails + (← accept "softmax + PV" (← runSm dir 100 mk_sm0))

  IO.println "\n-- negative controls (faulty variants must be detected) --"
  fails := fails + (← reject "recip table index +1" (← runRecipLike "recip.txt" 22 dRecip true dir mk_recipI))
  fails := fails + (← reject "recip interpolation shift +1" (← runRecipLike "recip.txt" 22 dRecip true dir mk_recipS))
  fails := fails + (← reject "rsqrt table index +1" (← runRecipLike "rsqrt.txt" 48 dRsqrt true dir mk_rsqrtI))
  fails := fails + (← reject "rsqrt interpolation shift +1" (← runRecipLike "rsqrt.txt" 48 dRsqrt true dir mk_rsqrtS))
  fails := fails + (← reject "exp table index +1" (← runExp dir mk_expI))
  fails := fails + (← reject "exp interpolation shift +1" (← runExp dir mk_expS))
  fails := fails + (← reject "squared ReLU shift 13 instead of 12" (← runRelu dir mk_reluS))
  fails := fails + (← reject "RoPE table address +1" (← runRope dir mk_ropeI))
  fails := fails + (← reject "RoPE shift 13 instead of 12" (← runRope dir mk_ropeS))
  fails := fails + (← reject "RMSNorm rsqrt table index +1" (← runRmsKind dir "attn" 46 2 mk_rmsAI))
  fails := fails + (← reject "RMSNorm output shift +1" (← runRmsKind dir "attn" 46 2 mk_rmsAS))
  fails := fails + (← reject "softmax exp table index +1" (← runSm dir 3 mk_smI))
  fails := fails + (← reject "softmax w shift 13 instead of 12" (← runSm dir 3 mk_smS))

  IO.println "\n-- table / buffer sizes (rough BSRAM / LUT estimate; 1 BSRAM = 18 Kbit) --"
  IO.println "    rsqrt 49 x 13 bit = 637 bit; recip 17 x 13 = 221 bit; exp 17 x 13 = 221 bit  (each as logic ROM, tens of LUT4)"
  IO.println "    RoPE cos+sin 2 x 5120 x 14 bit = 143,360 bit = 17.5 KiB (about 8 BSRAM; 256 positions x 20 pairs)"
  IO.println "    RMSNorm buffer 320 x 19 = 6,080 bit (1 BSRAM) / 1280 x 19 = 24,320 bit (2 BSRAM); softmax buffers 256 x 15 + 256 x 14 = 7,424 bit (1-2 BSRAM)"

  IO.println s!"\n=== {if fails == 0 then "ALL PASSED" else s!"{fails} CHECK(S) FAILED"} ==="
  return (if fails == 0 then 0 else 1)

end Sparkle.Tests.BitNet.NonlinearTest

def main (args : List String) : IO UInt32 := Sparkle.Tests.BitNet.NonlinearTest.main args
