/-
  Tiled ternary linear engine — JIT simulation test (`IP/BitNet/BitLinear/TiledLinear.lean`).

  * Layers with the shapes of block 0 (q 320->320, up 320->1280, down 1280->320).  The committed golden uses
    seeded synthetic ternary weights (`gen_golden.py ... synth`; no model weights in the repository) through
    the same fxref forward; the expected outputs were produced by `fxref.py` (`gen_golden.py`).  A directory
    generated from the real weights can be passed as argument (local evidence).  Every output
    word must match bit for bit.  The committed golden holds all of q and the first 256 (up) / 64 (down)
    rows (size limit); pass a directory with the full files as argument to run complete layers.
  * Lane counts L = 16 / 8 / 4 / 1, memory at one word per cycle and with waits.
  * Cycle count, lane utilisation, bandwidth-bound case, projection to the per-token body.
  * Negative controls: weight stream shifted by one word, wrong shift amount.
  * Saturation: independent Lean integer model (also cross-checked against the golden).

  Run:  lake exe tiled-linear-test [GOLDEN_DIR]
-/

import Sparkle
import IP.BitNet.BitLinear.TiledLinear
import Sparkle.Core.JIT
import Sparkle.Core.SimTyped

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.Core.JIT
open Sparkle.IP.BitNet.BitLinear

namespace Sparkle.Tests.BitNet.TiledLinearTest

abbrev D := defaultDomain

def eng16 (start : Signal D Bool) (wValid : Signal D Bool) (wData : Signal D (BitVec 32))
    (actData : Signal D (BitVec 128)) (aIn : Signal D (BitVec 20)) (mIn : Signal D (BitVec 16))
    (kIn : Signal D (BitVec 6)) (nM1 : Signal D (BitVec 16)) (kwM1 : Signal D (BitVec 16))
    (totalW : Signal D (BitVec 24)) (hiB : Signal D (BitVec 32)) :=
  linPins (tiledLinear 16 (LinCmd.mk (start := start) (m := mIn) (k := kIn)) (WordIn.mk (valid := wValid) (data := wData))
    (TiledAct.mk (data := actData) (absmax := aIn)) (LinShape.mk (nM1 := nM1) (kwM1 := kwM1) (totalW := totalW) (hiB := hiB)))
def eng8 (start : Signal D Bool) (wValid : Signal D Bool) (wData : Signal D (BitVec 32))
    (actData : Signal D (BitVec 64)) (aIn : Signal D (BitVec 20)) (mIn : Signal D (BitVec 16))
    (kIn : Signal D (BitVec 6)) (nM1 : Signal D (BitVec 16)) (kwM1 : Signal D (BitVec 16))
    (totalW : Signal D (BitVec 24)) (hiB : Signal D (BitVec 32)) :=
  linPins (tiledLinear 8 (LinCmd.mk (start := start) (m := mIn) (k := kIn)) (WordIn.mk (valid := wValid) (data := wData))
    (TiledAct.mk (data := actData) (absmax := aIn)) (LinShape.mk (nM1 := nM1) (kwM1 := kwM1) (totalW := totalW) (hiB := hiB)))
def eng4 (start : Signal D Bool) (wValid : Signal D Bool) (wData : Signal D (BitVec 32))
    (actData : Signal D (BitVec 32)) (aIn : Signal D (BitVec 20)) (mIn : Signal D (BitVec 16))
    (kIn : Signal D (BitVec 6)) (nM1 : Signal D (BitVec 16)) (kwM1 : Signal D (BitVec 16))
    (totalW : Signal D (BitVec 24)) (hiB : Signal D (BitVec 32)) :=
  linPins (tiledLinear 4 (LinCmd.mk (start := start) (m := mIn) (k := kIn)) (WordIn.mk (valid := wValid) (data := wData))
    (TiledAct.mk (data := actData) (absmax := aIn)) (LinShape.mk (nM1 := nM1) (kwM1 := kwM1) (totalW := totalW) (hiB := hiB)))
def eng1 (start : Signal D Bool) (wValid : Signal D Bool) (wData : Signal D (BitVec 32))
    (actData : Signal D (BitVec 8)) (aIn : Signal D (BitVec 20)) (mIn : Signal D (BitVec 16))
    (kIn : Signal D (BitVec 6)) (nM1 : Signal D (BitVec 16)) (kwM1 : Signal D (BitVec 16))
    (totalW : Signal D (BitVec 24)) (hiB : Signal D (BitVec 32)) :=
  linPins (tiledLinear 1 (LinCmd.mk (start := start) (m := mIn) (k := kIn)) (WordIn.mk (valid := wValid) (data := wData))
    (TiledAct.mk (data := actData) (absmax := aIn)) (LinShape.mk (nM1 := nM1) (kwM1 := kwM1) (totalW := totalW) (hiB := hiB)))

-- Verilog synthesis check (fails the build if the engine stops being synthesizable)
#synthesizeVerilog eng16

#sim eng16
#sim eng8
#sim eng4
#sim eng1

/-- The engine's output ports of one cycle, by name (a macro: every simulated engine has its own `SimOutput` type with the same port names). -/
structure LinObs where
  wReady : Bool
  actAddr : Nat
  outValid : Bool
  outData : Nat
  outRow : Nat
  busy : Bool
  cycles : Nat

macro "linObs! " o:term:max : term =>
  `(({ wReady := ($o).wReady == 1#1, actAddr := ($o).actAddr.toNat, outValid := ($o).outValid == 1#1, outData := ($o).outData.toNat,
       outRow := ($o).outRow.toNat, busy := ($o).busy == 1#1, cycles := ($o).cycles.toNat } : LinObs))

/-- One engine step (inputs as Nat), returns the output ports by name. -/
structure Cfg where
  a : Nat
  m : Nat
  k : Nat
  nM1 : Nat
  kwM1 : Nat
  total : Nat
  hi : Nat

abbrev StepFn := Bool → Bool → Nat → Nat → Cfg → IO LinObs

def mkStep16 : IO StepFn := do
  let sim ← eng16.Sim.load
  pure fun st wv wd act c => do
    let inp : eng16.Sim.SimInput :=
      { _gen_start := if st then 1#1 else 0#1, _gen_wValid := if wv then 1#1 else 0#1
        _gen_wData := BitVec.ofNat 32 wd, _gen_actData := BitVec.ofNat 128 act
        _gen_aIn := BitVec.ofNat 20 c.a, _gen_mIn := BitVec.ofNat 16 c.m, _gen_kIn := BitVec.ofNat 6 c.k
        _gen_nM1 := BitVec.ofNat 16 c.nM1, _gen_kwM1 := BitVec.ofNat 16 c.kwM1
        _gen_totalW := BitVec.ofNat 24 c.total, _gen_hiB := BitVec.ofNat 32 c.hi }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure (linObs! o)
def mkStep8 : IO StepFn := do
  let sim ← eng8.Sim.load
  pure fun st wv wd act c => do
    let inp : eng8.Sim.SimInput :=
      { _gen_start := if st then 1#1 else 0#1, _gen_wValid := if wv then 1#1 else 0#1
        _gen_wData := BitVec.ofNat 32 wd, _gen_actData := BitVec.ofNat 64 act
        _gen_aIn := BitVec.ofNat 20 c.a, _gen_mIn := BitVec.ofNat 16 c.m, _gen_kIn := BitVec.ofNat 6 c.k
        _gen_nM1 := BitVec.ofNat 16 c.nM1, _gen_kwM1 := BitVec.ofNat 16 c.kwM1
        _gen_totalW := BitVec.ofNat 24 c.total, _gen_hiB := BitVec.ofNat 32 c.hi }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure (linObs! o)
def mkStep4 : IO StepFn := do
  let sim ← eng4.Sim.load
  pure fun st wv wd act c => do
    let inp : eng4.Sim.SimInput :=
      { _gen_start := if st then 1#1 else 0#1, _gen_wValid := if wv then 1#1 else 0#1
        _gen_wData := BitVec.ofNat 32 wd, _gen_actData := BitVec.ofNat 32 act
        _gen_aIn := BitVec.ofNat 20 c.a, _gen_mIn := BitVec.ofNat 16 c.m, _gen_kIn := BitVec.ofNat 6 c.k
        _gen_nM1 := BitVec.ofNat 16 c.nM1, _gen_kwM1 := BitVec.ofNat 16 c.kwM1
        _gen_totalW := BitVec.ofNat 24 c.total, _gen_hiB := BitVec.ofNat 32 c.hi }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure (linObs! o)
def mkStep1 : IO StepFn := do
  let sim ← eng1.Sim.load
  pure fun st wv wd act c => do
    let inp : eng1.Sim.SimInput :=
      { _gen_start := if st then 1#1 else 0#1, _gen_wValid := if wv then 1#1 else 0#1
        _gen_wData := BitVec.ofNat 32 wd, _gen_actData := BitVec.ofNat 8 act
        _gen_aIn := BitVec.ofNat 20 c.a, _gen_mIn := BitVec.ofNat 16 c.m, _gen_kIn := BitVec.ofNat 6 c.k
        _gen_nM1 := BitVec.ofNat 16 c.nM1, _gen_kwM1 := BitVec.ofNat 16 c.kwM1
        _gen_totalW := BitVec.ofNat 24 c.total, _gen_hiB := BitVec.ofNat 32 c.hi }
    Sparkle.Core.Sim.Sim.step sim inp
    let o ← Sparkle.Core.Sim.Sim.read sim
    pure (linObs! o)

def mkStep (L : Nat) : IO StepFn :=
  match L with
  | 16 => mkStep16 | 8 => mkStep8 | 4 => mkStep4 | _ => mkStep1

-- ---------------------------------------------------------------------------------------------
-- golden files
-- ---------------------------------------------------------------------------------------------

structure Layer where
  name : String
  N : Nat
  K : Nat
  a : Nat
  M : Nat
  k : Nat
  outW : Nat
  words : Array Nat      -- packed weight words (u32), row-major
  x : Array Int          -- K int8
  y : Array Int          -- N expected outputs

def u32at (b : ByteArray) (i : Nat) : Nat :=
  (b.get! (4*i)).toNat + 256 * (b.get! (4*i+1)).toNat + 65536 * (b.get! (4*i+2)).toNat + 16777216 * (b.get! (4*i+3)).toNat

def s32 (v : Nat) : Int := if v ≥ 2^31 then (v : Int) - 2^32 else v

def loadLayer (dir name : String) : IO Layer := do
  let mt ← IO.FS.readFile s!"{dir}/{name}.meta"
  let f := (mt.trimAscii.toString.splitOn " ").map String.toNat!
  let w ← IO.FS.readBinFile s!"{dir}/{name}.w"
  let x ← IO.FS.readBinFile s!"{dir}/{name}.x"
  let y ← IO.FS.readBinFile s!"{dir}/{name}.y"
  let N := f[0]!; let K := f[1]!
  pure { name, N, K, a := f[2]!, M := f[3]!, k := f[4]!, outW := f[5]!
         words := (Array.range (w.size / 4)).map (u32at w)
         x := (Array.range x.size).map fun i => let v := (x.get! i).toNat; if v ≥ 128 then (v : Int) - 256 else v
         y := (Array.range N).map fun i => s32 (u32at y i) }

/-- Independent integer model of one layer (decodes the packed words itself). -/
def specLayer (l : Layer) (outW k : Nat) : Array Int := Id.run do
  let KW := l.K / 16
  let hi : Int := (2:Int)^(outW-1) - 1
  let mut out := #[]
  for n in [0:l.N] do
    let mut acc : Int := 0
    for j in [0:KW] do
      let w := l.words[n*KW + j]!
      for i in [0:16] do
        let code := (w >>> (2*i)) % 4
        let xv := l.x[16*j+i]!
        if code == 2 then acc := acc + xv else if code == 0 then acc := acc - xv
    let p := acc * (l.a : Int) * (l.M : Int) + (2:Int)^(k-1)
    let r := p >>> k
    out := out.push (if r > hi then hi else if r < -hi - 1 then -hi - 1 else r)
  pure out

-- ---------------------------------------------------------------------------------------------
-- driver
-- ---------------------------------------------------------------------------------------------

/-- Numerical domain of the engine (see the module doc of `TiledLinear.lean`).  Returns the list of violated
    conditions (empty = in domain).  Checked on plain `Nat`/`Int` values BEFORE anything is converted to a `BitVec`
    (a conversion would silently truncate). -/
def domainErrors (L : Nat) (l : Layer) (nWords kUsed outW : Nat) : List String :=
  let errs : List (Bool × String) :=
    [ (L ∈ [16, 8, 4, 1], s!"lane count L={L} not in [16,8,4,1]")
    , (l.K ∈ [320, 1280], s!"K={l.K} not in [320,1280]")
    , (1 ≤ l.N && l.N ≤ 65536, s!"N={l.N} not in 1..65536")
    , (nWords == l.N * l.K / 16 && l.N * l.K % 16 == 0, s!"stream words {nWords} != N*K/16 = {l.N * l.K / 16}")
    , (l.N * l.K / 16 < 2^24, s!"totalW={l.N * l.K / 16} does not fit 24 bits")
    , (l.a < 2^20, s!"a={l.a} does not fit 20 bits unsigned")
    , (l.M < 2^16, s!"M={l.M} does not fit 16 bits unsigned")
    , (1 ≤ kUsed && kUsed ≤ 62, s!"shift k={kUsed} not in 1..62")
    , (2 ≤ outW && outW ≤ 32, s!"outW={outW} not in 2..32")
    , (l.x.size == l.K, s!"activation count {l.x.size} != K={l.K}")
    , (l.x.all fun v => -128 ≤ v && v ≤ 127, "activation outside int8") ]
  errs.filterMap fun (ok, msg) => if ok then none else some msg

/-- Result of one engine run (a plain record, so the acceptance predicate can be exercised on made-up records). -/
structure Run where
  outs : Array (Nat × Int)      -- (row, value) in output order
  cycles : Nat                  -- busy-cycle counter of the engine
  steps : Nat                   -- steps from the start pulse to the last output
  wordsTaken : Nat
  done : Bool                   -- engine was seen busy and then idle again
  timedOut : Bool               -- step budget exhausted (never an ordinary result)

/-- The single acceptance predicate: run completed, not timed out, exactly N outputs, output i is row i with
    value y[i], and exactly N*K/16 weight words consumed. -/
def accepts (r : Run) (N K : Nat) (y : Array Int) : Bool :=
  !r.timedOut && r.done && y.size == N && r.outs.size == N
    && (List.range N).all (fun i => r.outs[i]! == (i, y[i]!))
    && r.wordsTaken == N * K / 16

/-- Drive one layer.  `mem t` says whether the memory presents a word in cycle t (waits when false).
    `words` is the stream the memory serves (possibly shifted for the negative control). -/
def runLayer (step : StepFn) (L : Nat) (l : Layer) (words : Array Nat) (kUsed outW : Nat)
    (mem : Nat → Bool) : IO Run := do
  let errs := domainErrors L l words.size kUsed outW
  if !errs.isEmpty then
    throw (IO.userError s!"layer {l.name}: configuration outside the supported domain: {errs}")
  let cfg : Cfg := { a := l.a, m := l.M, k := kUsed, nM1 := l.N - 1, kwM1 := l.K/16 - 1
                     total := l.N * (l.K/16), hi := 2^(outW-1) - 1 }
  let startT := 2
  let mut wptr := 0
  let mut r1 : LinObs := { wReady := false, actAddr := 0, outValid := false, outData := 0, outRow := 0, busy := false, cycles := 0 }      -- read after step j-1  (outputs of cycle j-1)
  let mut outs : Array (Nat × Int) := #[]
  let mut cyc := 0
  let mut lastT := 0
  let maxT := 40000000
  let mut t := 0
  let mut everBusy := false
  let mut done := false
  while t < maxT do
    let wv := mem t && wptr < words.size
    let wd := if wptr < words.size then words[wptr]! else 0
    -- BSRAM model: data of the address presented one cycle earlier
    let addr := r1.actAddr
    let act := Id.run do
      let mut v := 0
      for i in [0:L] do
        let xv := l.x.getD (addr*L + i) 0   -- out-of-range reads give 0
        v := v + (BitVec.ofInt 8 xv).toNat * 2^(8*i)
      pure v
    let o ← step (t == startT) wv wd act cfg
    -- `read` after a step shows the outputs of that very cycle (registers before the edge);
    -- wReady depends on registers only, so the handshake is evaluated on it
    if wv && o.wReady then wptr := wptr + 1
    if o.outValid then
      outs := outs.push (o.outRow, s32 o.outData)
      lastT := t
    let busy := o.busy
    if busy then everBusy := true
    cyc := o.cycles
    r1 := o
    t := t + 1
    if everBusy && !busy then
      done := true
      break
  pure { outs, cycles := cyc, steps := lastT + 1 - startT, wordsTaken := wptr, done, timedOut := !done }

def mismatches (r : Run) (y : Array Int) : Nat := Id.run do
  let mut bad := 0
  if r.outs.size != y.size then bad := bad + (max r.outs.size y.size)
  for (row, v) in r.outs do
    if row < y.size && y[row]! != v then bad := bad + 1
  pure bad

def fmt2 (n d : Nat) : String := -- n/d with 3 decimals
  let v := (n * 1000 + d / 2) / d
  s!"{v / 1000}.{String.ofList (Nat.toDigits 10 (1000 + v % 1000)).tail}"

def memEvery (p : Nat) : Nat → Bool := fun t => t % p == 0
/-- 50% duty pseudo-random waits (fixed LCG, deterministic). -/
def memRand : Nat → Bool := fun t => ((t * 1103515245 + 12345) / 65536) % 2 == 0

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "Tests/BitNet/golden/tiled_linear"
  IO.println s!"=== Tiled ternary linear engine: JIT simulation (golden dir: {dir}) ==="
  let q ← loadLayer dir "q"
  let up ← loadLayer dir "up"
  let dn ← loadLayer dir "down"
  let mut fails := 0
  let check := fun (name : String) (ok : Bool) => do
    IO.println s!"  {if ok then "PASS" else "FAIL"}: {name}"
  let mut summary : Array (String × Nat × Nat) := #[]   -- (layer, words, cycles)
  -- sanity: the Lean spec equals the fxref golden
  for l in [q, up, dn] do
    let ok := specLayer l l.outW l.k == l.y
    check s!"spec model == fxref golden ({l.name}, {l.N} rows)" ok
    if !ok then fails := fails + 1
  -- 0. numerical domain: every configuration used below is validated before any BitVec conversion
  IO.println "\n-- domain validation (every layer configuration) --"
  let cfgs : List (String × Nat × Layer × Nat × Nat) :=
    [(s!"q", 16, q, q.k, q.outW), ("up", 16, up, up.k, up.outW), ("down", 16, dn, dn.k, dn.outW),
     ("q saturation", 16, q, q.k, 10), ("q wrong shift", 16, q, q.k + 1, q.outW)]
    ++ [8, 4, 1].map fun L => (s!"q[0:24] L={L}", L,
          { q with N := 24, words := q.words.extract 0 (24 * 20), y := q.y.extract 0 24 }, q.k, q.outW)
  for (nm, L, l, kU, ow) in cfgs do
    let errs := domainErrors L l l.words.size kU ow
    check s!"in domain: {nm}" errs.isEmpty
    if !errs.isEmpty then
      IO.println s!"    out of domain: {errs}"
      fails := fails + 1
  if fails != 0 then
    IO.println s!"\n{fails} FAILURE(S) (configuration outside the supported domain; nothing was simulated)"
    return 1
  let bigK : Layer := { q with K := 8192, x := Array.replicate 8192 0 }
  let bads : List (String × Bool) :=
    [ ("K=8192", !(domainErrors 16 bigK (bigK.N * 8192 / 16) q.k q.outW).isEmpty)
    , ("K=640", !(domainErrors 16 { q with K := 640 } (q.N * 640 / 16) q.k q.outW).isEmpty)
    , ("L=2", !(domainErrors 2 q q.words.size q.k q.outW).isEmpty)
    , ("activation 200", !(domainErrors 16 { q with x := q.x.set! 0 200 } q.words.size q.k q.outW).isEmpty)
    , ("activation -129", !(domainErrors 16 { q with x := q.x.set! 0 (-129) } q.words.size q.k q.outW).isEmpty)
    , ("shift 0", !(domainErrors 16 q q.words.size 0 q.outW).isEmpty)
    , ("outW 33", !(domainErrors 16 q q.words.size q.k 33).isEmpty)
    , ("a = 2^20", !(domainErrors 16 { q with a := 2^20 } q.words.size q.k q.outW).isEmpty)
    , ("word count != N*K/16", !(domainErrors 16 q (q.words.size - 1) q.k q.outW).isEmpty) ]
  for (nm, rejected) in bads do
    check s!"out-of-domain config rejected: {nm}" rejected
    if !rejected then fails := fails + 1
  -- acceptance-predicate meta-controls: made-up bad run records must be rejected, a good one accepted
  IO.println "\n-- acceptance meta-controls (bad run records must be rejected) --"
  let yN : Array Int := #[5, -3, 7, 0]
  let good : Run := { outs := #[(0, 5), (1, -3), (2, 7), (3, 0)], cycles := 9, steps := 9,
                      wordsTaken := 4 * 320 / 16, done := true, timedOut := false }
  let metas : List (String × Run × Bool) :=
    [ ("good record", good, true)
    , ("row out of range", { good with outs := good.outs.set! 3 (4, 0) }, false)
    , ("duplicate row", { good with outs := good.outs.set! 3 (2, 0) }, false)
    , ("missing row", { good with outs := good.outs.pop }, false)
    , ("extra output", { good with outs := good.outs.push (4, 1) }, false)
    , ("reordered rows", { good with outs := #[(1, -3), (0, 5), (2, 7), (3, 0)] }, false)
    , ("wrong value", { good with outs := good.outs.set! 1 (1, -2) }, false)
    , ("timeout flag", { good with timedOut := true }, false)
    , ("stuck busy (never idle)", { good with done := false }, false)
    , ("stuck busy + timeout", { good with done := false, timedOut := true }, false)
    , ("too few words taken", { good with wordsTaken := 4 * 320 / 16 - 1 }, false)
    , ("too many words taken", { good with wordsTaken := 4 * 320 / 16 + 1 }, false) ]
  for (nm, rec, expect) in metas do
    let got := accepts rec 4 320 yN
    check s!"meta-control {nm}: {if expect then "accepted" else "rejected"}" (got == expect)
    if got != expect then fails := fails + 1
  let step16 ← mkStep 16
  -- 1. real layers, L=16, one word per cycle
  IO.println "\n-- real layers, L=16, memory = 1 word/cycle --"
  for l in [q, up, dn] do
    let r ← runLayer step16 16 l l.words l.k l.outW (fun _ => true)
    let bad := mismatches r l.y
    let words := l.N * (l.K/16)
    IO.println s!"  {l.name}: N={l.N} K={l.K} words={words} cycles={r.cycles} steps={r.steps} \
      ideal(N*K/L)={l.N*l.K/16} overhead={r.cycles - words} util={fmt2 words r.cycles} mismatches={bad}"
    let ok := bad == 0 && accepts r l.N l.K l.y
    check s!"{l.name} L=16 bit-exact, complete, in order, all words taken ({l.N} rows)" ok
    if !ok then fails := fails + 1
    summary := summary.push (l.name, words, r.cycles)
  -- 2. memory with waits (bandwidth bound), q layer
  IO.println "\n-- bandwidth-bound: q layer, L=16, memory with waits --"
  for (nm, m) in [("1 word / 2 cycles", memEvery 2), ("1 word / 4 cycles", memEvery 4),
                  ("1 word / 8 cycles", memEvery 8), ("50% random waits", memRand)] do
    let r ← runLayer step16 16 q q.words q.k q.outW m
    let bad := mismatches r q.y
    let words := q.N * (q.K/16)
    IO.println s!"  {nm}: cycles={r.cycles} cycles/word={fmt2 r.cycles words} lane-util={fmt2 (words) r.cycles}\
      (ideal 1 word/cycle={words}) mismatches={bad}"
    let ok := bad == 0 && accepts r q.N q.K q.y
    check s!"q L=16 {nm} bit-exact, complete, in order, all words taken" ok
    if !ok then fails := fails + 1
  -- 3. other lane counts (first 24 rows of q: prefix of the word stream)
  IO.println "\n-- lane counts (q, first 24 rows) --"
  let sub : Layer := { q with N := 24, words := q.words.extract 0 (24 * 20), y := q.y.extract 0 24 }
  for L in [16, 8, 4, 1] do
    let st ← mkStep L
    let r ← runLayer st L sub sub.words sub.k sub.outW (fun _ => true)
    let bad := mismatches r sub.y
    let ideal := sub.N * sub.K / L
    IO.println s!"  L={L}: cycles={r.cycles} ideal(N*K/L)={ideal} overhead={r.cycles - ideal} util={fmt2 ideal r.cycles} mismatches={bad}"
    let ok := bad == 0 && accepts r sub.N sub.K sub.y
    check s!"q[0:24] L={L} bit-exact, complete, in order, all words taken" ok
    if !ok then fails := fails + 1
  -- 4. saturation: outW = 10 so that many outputs clamp; compare with the independent Lean model
  IO.println "\n-- saturation (outW=10, q) --"
  let satY := specLayer q 10 q.k
  let clamped := (satY.filter fun v => v == 511 || v == -512).size
  let r ← runLayer step16 16 q q.words q.k 10 (fun _ => true)
  let bad := mismatches r satY
  IO.println s!"  clamped outputs in golden-spec: {clamped}/{q.N}, mismatches={bad}"
  let okSat := bad == 0 && clamped > 0 && accepts r q.N q.K satY
  check "saturation bit-exact vs Lean integer model" okSat
  if !okSat then fails := fails + 1
  -- 5. negative controls
  IO.println "\n-- negative controls (must be detected as mismatches) --"
  let shifted := (q.words.extract 1 q.words.size).push 0
  let r1 ← runLayer step16 16 q shifted q.k q.outW (fun _ => true)
  let b1 := mismatches r1 q.y
  IO.println s!"  weight stream shifted by one word: mismatching rows={b1}/{q.N}"
  check "shifted weight stream detected" (b1 > 0)
  if b1 == 0 then fails := fails + 1
  let r2 ← runLayer step16 16 q q.words (q.k + 1) q.outW (fun _ => true)
  let b2 := mismatches r2 q.y
  IO.println s!"  wrong shift amount (k+1): mismatching rows={b2}/{q.N}"
  check "wrong shift detected" (b2 > 0)
  if b2 == 0 then fails := fails + 1
  -- 6. projection to the body of one token (8 blocks x [q,k,v,o 320x320 + up 320->1280 + down 1280->320])
  IO.println "\n-- projection (body, per token) --"
  let ovh := summary.foldl (fun m (_, w, c) => max m (c - w)) 0
  let bodyWords := 8 * (4 * (320*20) + 1280*20 + 320*80)
  IO.println s!"  body words/token = {bodyWords}  (= 9,830,400 ternary terms / 16 lanes); measured per-start overhead <= {ovh} cycles"
  IO.println s!"  1 word/cycle: {bodyWords + 48 * ovh} cycles/token ({fmt2 (bodyWords + 48 * ovh) 100000} ms at 100 MHz, 48 layer starts)"
  IO.println s!"  1 word/2 cycles: ~{2 * bodyWords} cycles/token; 1 word/4 cycles: ~{4 * bodyWords}"
  if fails == 0 then
    IO.println "\nALL PASS"
    return 0
  else
    IO.println s!"\n{fails} FAILURE(S)"
    return 1

end Sparkle.Tests.BitNet.TiledLinearTest

def main (args : List String) : IO UInt32 := Sparkle.Tests.BitNet.TiledLinearTest.main args
