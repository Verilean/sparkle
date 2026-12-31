import Tests.Ved.U1OpSurveyCases

/-!
# The divider's generated Verilog against Lean (inputs of `scripts/ved-div-rtl.sh`)

Writes, under `build/ved-div-rtl/`:
* `c_div.v`, `c_mod.v`: the Verilog the compiler generates for `c_div` / `c_mod`
  (`Tests/Ved/U1OpSurveyCases.lean`: `(· / ·)` / `(· % ·)` on two `BitVec 8` signals);
* `expected.txt`: for every pair `x y` of 8-bit values (65536 lines), Lean's `(x / y).toNat` and
  `(x % y).toNat` (`x / 0 = 0`, `x % 0 = x`).

The script simulates the two modules over all pairs with Verilator and compares with the file.
Run by `scripts/ved-div-rtl.sh`; not a library target (it writes files).
-/

open Tests.Ved.U1OpSurveyCases

#writeVerilogDesign c_div "build/ved-div-rtl/c_div.v"
#writeVerilogDesign c_mod "build/ved-div-rtl/c_mod.v"

#eval show IO Unit from do
  let mut out := ""
  for x in List.range 256 do
    for y in List.range 256 do
      let a := BitVec.ofNat 8 x
      let b := BitVec.ofNat 8 y
      out := out ++ s!"{x} {y} {(a / b).toNat} {(a % b).toNat}\n"
  IO.FS.writeFile "build/ved-div-rtl/expected.txt" out
  IO.println "expected.txt: 65536 pairs"
