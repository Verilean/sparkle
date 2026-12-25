/-
  Verilog of every BitNet datapath unit as its own module, for a per-unit synthesis (notes/bitnet-tang20k/fit.md).
  Run:  lake build BitNetUnitVerilog   (writes fpga/tangNano20k/build/unit_*.v, which is not tracked)
-/
import Sparkle
import Sparkle.Compiler.Elab
import IP.BitNet.BitLinear.TiledLinear
import IP.BitNet.BitLinear.HeadLinear
import IP.BitNet.Nonlinear.Units
import IP.BitNet.Nonlinear.RmsNorm
import IP.BitNet.Nonlinear.Softmax

set_option maxRecDepth 200000

open Sparkle.Core.Domain
open Sparkle.Core.Signal
open Sparkle.IP.BitNet.BitLinear
open Sparkle.IP.BitNet.Nonlinear

abbrev UD := defaultDomain

def unit_tiled16 (start : Signal UD Bool) (wValid : Signal UD Bool) (wData : Signal UD (BitVec 32))
    (actData : Signal UD (BitVec 128)) (aIn : Signal UD (BitVec 20)) (mIn : Signal UD (BitVec 16))
    (kIn : Signal UD (BitVec 6)) (nM1 : Signal UD (BitVec 16)) (kwM1 : Signal UD (BitVec 16))
    (totalW : Signal UD (BitVec 24)) (hiB : Signal UD (BitVec 32)) :=
  linPins (tiledLinear 16 (LinCmd.mk (start := start) (m := mIn) (k := kIn)) (WordIn.mk (valid := wValid) (data := wData))
    (TiledAct.mk (data := actData) (absmax := aIn)) (LinShape.mk (nM1 := nM1) (kwM1 := kwM1) (totalW := totalW) (hiB := hiB)))
def unit_head16 (start : Signal UD Bool) (wValid : Signal UD Bool) (wData : Signal UD (BitVec 32))
    (actData : Signal UD (BitVec (18 * 16))) (mIn : Signal UD (BitVec 16))
    (kIn : Signal UD (BitVec 6)) (nM1 : Signal UD (BitVec 16)) (kwM1 : Signal UD (BitVec 16))
    (totalW : Signal UD (BitVec 24)) (hiB : Signal UD (BitVec 32)) :=
  linPins (headLinear 16 18 (LinCmd.mk (start := start) (m := mIn) (k := kIn)) (WordIn.mk (valid := wValid) (data := wData))
    actData (LinShape.mk (nM1 := nM1) (kwM1 := kwM1) (totalW := totalW) (hiB := hiB)))
def unit_rms (v : Signal UD Bool) (x : Signal UD (BitVec 19)) (l : Signal UD Bool) (e : Signal UD (BitVec 24)) (w : Signal UD (BitVec 19)) :=
  rmsPins (rmsNormUnit 19 48 (RmsIn.mk (valid := v) (x := x) (last := l)) (RmsAux.mk (eps := e) (wq := w)))
def unit_softmax (v : Signal UD Bool) (s : Signal UD (BitVec 15)) (l : Signal UD Bool) (n : Signal UD (BitVec 6)) (q : Signal UD (BitVec 8)) (a : Signal UD (BitVec 15)) :=
  smPins (softmaxPVUnit (SmIn.mk (valid := v) (score := s) (last := l) (nD1 := n)) (SmV.mk (vq := q) (va := a)))
def unit_rope (v : Signal UD Bool) (t : Signal UD (BitVec 8)) (j : Signal UD (BitVec 5)) (a : Signal UD (BitVec 15)) (b : Signal UD (BitVec 15)) :=
  ropePins (ropeUnit v t j a b)
def unit_ropecore (v : Signal UD Bool) (a : Signal UD (BitVec 15)) (b : Signal UD (BitVec 15)) (c : Signal UD (BitVec 14)) (s : Signal UD (BitVec 14)) :=
  ropePins (ropeCore v a b c s)
def unit_recip (v : Signal UD Bool) (a : Signal UD (BitVec 22)) := normInterpPins (recipUnit v a)
def unit_rsqrt (v : Signal UD Bool) (a : Signal UD (BitVec 48)) := normInterpPins (rsqrtUnit v a)
def unit_exp (v : Signal UD Bool) (a : Signal UD (BitVec 15)) := expPins (expUnit v a)
def unit_relu (v : Signal UD Bool) (a : Signal UD (BitVec 17)) := reluPins (reluSqUnit v a)

#writeVerilogDesign unit_tiled16 "fpga/tangNano20k/build/unit_tiled16.v"
#writeVerilogDesign unit_head16 "fpga/tangNano20k/build/unit_head16.v"
#writeVerilogDesign unit_rms "fpga/tangNano20k/build/unit_rms.v"
#writeVerilogDesign unit_softmax "fpga/tangNano20k/build/unit_softmax.v"
#writeVerilogDesign unit_rope "fpga/tangNano20k/build/unit_rope.v"
#writeVerilogDesign unit_ropecore "fpga/tangNano20k/build/unit_ropecore.v"
#writeVerilogDesign unit_recip "fpga/tangNano20k/build/unit_recip.v"
#writeVerilogDesign unit_rsqrt "fpga/tangNano20k/build/unit_rsqrt.v"
#writeVerilogDesign unit_exp "fpga/tangNano20k/build/unit_exp.v"
#writeVerilogDesign unit_relu "fpga/tangNano20k/build/unit_relu.v"
