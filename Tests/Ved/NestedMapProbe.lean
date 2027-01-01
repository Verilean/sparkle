import Tests.Ved.U1EqLutCheck

open Sparkle.Core.Domain Sparkle.Core.Signal

def sliceNot {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 4) :=
  Signal.map (fun x => BitVec.extractLsb' 0 4 (~~~x)) a

def extendNot {dom : DomainConfig} (a : Signal dom (BitVec 8)) : Signal dom (BitVec 16) :=
  Signal.map (fun x => BitVec.zeroExtend 16 (~~~x)) a

example : (sliceNot (dom := defaultDomain) (Signal.pure 0#8)).val 0 = 15#4 := by rfl
example : (extendNot (dom := defaultDomain) (Signal.pure 0#8)).val 0 = 255#16 := by rfl
#writeVerilogDesign sliceNot "sliceNot.v"
#writeVerilogDesign extendNot "extendNot.v"
#eval do IO.println (← IO.FS.readFile "sliceNot.v")
#eval do IO.println (← IO.FS.readFile "extendNot.v")
