"""Generate discriminating examples for handleApplicative's left-fold shortcut."""
print("""import Tests.Ved.U1EqLutCheck
open Sparkle.Core.Domain Sparkle.Core.Signal
""")

variants = {
    "leftSub": "(x - y) - z",
    "rightSub": "x - (y - z)",
    "swapSub": "(y - x) - z",
    "repeatSub": "(x - y) - y",
    "mixedSub": "(x + y) - z",
}

for name, expr in variants.items():
    print(f"""
def {name} {{dom : DomainConfig}} (a b c : Signal dom (BitVec 4)) : Signal dom (BitVec 4) :=
  Signal.ap (Signal.ap (Signal.map (fun x y z => {expr}) a) b) c

#eval IO.println s!"EXPECT {name} {{(({name} (dom := defaultDomain) (Signal.pure 9#4) (Signal.pure 3#4) (Signal.pure 1#4)).val 0).toNat}}"
#writeVerilogDesign {name} "{name}.v"
#eval do IO.println (← IO.FS.readFile "{name}.v")""")
