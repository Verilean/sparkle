/-
  Prints test vectors of the Lean reference `matvecList` for the Python host
  reference (host/tang20k/matvec.py selftest):

    lake exe tang20k-matvec-vectors > v.txt && python3 -I host/tang20k/matvec.py selftest v.txt

  Format per case: `case NAME`, `w HEX` (the 1024 packed weight bytes),
  `x INTS`, `y INTS`.
-/
import IP.Tang20K.MatVecSpec

open Sparkle.IP.Tang20K.MatVec

namespace Sparkle.Tests.Tang20K.MatVecVectors

def packW (W : List (List Nat)) : List Nat :=
  W.flatMap fun row =>
    (List.range 16).map fun q =>
      (List.range 4).foldl (fun b r => b ||| ((row.getD (4 * q + r) 0 % 4) <<< (2 * r))) 0

def lcg (seed n : Nat) : List Nat :=
  (List.range n).foldl (fun (acc : List Nat × Nat) _ =>
    let s := (acc.2 * 1103515245 + 12345) % 2147483648
    (acc.1 ++ [s / 65536], s)) ([], seed) |>.1

def matOf (f : Nat → Nat → Nat) : List (List Nat) :=
  (List.range 64).map fun i => (List.range 64).map fun j => f i j

def hex2 (b : Nat) : String :=
  let d := fun (n : Nat) => "0123456789abcdef".get ⟨n⟩
  String.mk [d (b / 16 % 16), d (b % 16)]

def cases : List (String × List (List Nat) × List Int) :=
  [ ("all -1, x = -128", matOf (fun _ _ => 0), List.replicate 64 (-128)),
    ("all +1, x = 127", matOf (fun _ _ => 2), List.replicate 64 127),
    ("code 3 and identity", matOf (fun i j => if i == j then 2 else 3),
      (List.range 64).map fun (j : Nat) => (j : Int) - 32) ] ++
  (List.range 3).map fun s =>
    let codes := lcg (s + 1) 4096
    (s!"seeded {s + 1}", matOf (fun i j => codes.getD (64 * i + j) 0 % 4),
      (lcg (s + 101) 64).map fun v => ((v % 256 : Nat) : Int) - 128)

def main : IO Unit := do
  for (name, W, x) in cases do
    IO.println s!"case {name}"
    IO.println s!"w {String.join ((packW W).map hex2)}"
    IO.println s!"x {String.intercalate " " (x.map toString)}"
    IO.println s!"y {String.intercalate " " ((matvecList W x).map toString)}"

end Sparkle.Tests.Tang20K.MatVecVectors
