/-
  Reference side of the whole-signature tests (`IP.PQC.SignerTopHW`): the reduced-parameter reference
  `refSign`, and a dump / verify tool for the RTL bench. All data are the synthetic test seed and message of
  Tests/PQC/LeanSphincsRef.lean (the official Standard vector); nothing is written under the source tree
  unless the caller gives such a directory.

  `refSign S b bDig h nT m` composes the same reference functions as `sign` (IP/PQC/LeanSphincs.lean):
  the randomizer search at bDig, the FORS signature on the first nT indices, `layerRef` (the code of
  `signLayer`, tree height h) for layers 0 and 1 with the leaf taken modulo 2^h, `signLayer` on the key at b
  for layer 2 with the leaf modulo 2^b. At the profile (b = bDig = 10, h = 5, nT = 17) the moduli are the
  identity (the search accepts only leaf2 < 2^10) and `refSign` is `sign`.

  Command line (exe `pqc-signer-ref`):
    dump DIR b bDig h nT [msgflip]   writes seed.hex, msg.hex, exp.hex, pk.hex (one byte per line), and for
                                     b = 10 kept.hex (the 65,536-byte kept image of keygen at b = 10);
                                     msgflip K flips one bit of message byte K. At the profile it also
                                     checks the expectation against the committed official signature.
    official DIR                     writes seed.hex, msg.hex, exp.hex, pk.hex from the committed official
                                     vector (no recomputation; the kept image is made by kept_image.py)
    verify DIR                       reads got.hex, pk.hex, msg.hex, exp.hex of DIR; prints whether the
                                     captured stream equals the expectation and whether `verify pk m sig`
                                     (the verifier reference) accepts it.
-/
import IP.PQC.LeanSphincs
import Tests.PQC.LeanSphincsRef

namespace Sparkle.Tests.PQC.SignerRef

open Sparkle.IP.PQC.LeanSphincs
open Sparkle.Tests.PQC.HashKat (hex)

def layerRef (P S : Bytes) (layer tree leaf h : Nat) (M : Bytes) : Option (Bytes × Bytes) := do
  let wots ← wotsSign P S layer tree leaf M
  let leaves := (List.range (2 ^ h)).map fun j => wotsPk P S layer tree j
  let levels := merkle (treeNode P layer tree) h leaves
  let path := (List.range h).map fun z => (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
  some (wots ++ path.flatten, (levels.getD h []).getD 0 [])

/-- The expected stream: public key (P || root) and signature bytes, with the key at `b`. -/
def refSign (S : Bytes) (b bDig h nT : Nat) (m : Bytes) : Option (Bytes × Bytes) := do
  let (pk, key) := keygen S b
  let o := keccak256 (key.prf ++ key.P ++ FRAME ++ m)
  let (R, index, indices) ← randomizer { key with b := bDig } m ATTEMPTS (toNat (o.take N))
  let (tree0, leaf0) := position index 0
  let (tree1, leaf1) := position index 1
  let leaf2 := (position index 2).2 % 2 ^ b
  let (M, fors) := forsSign key.P S tree0 leaf0 (indices.take nT)
  let (sig0, M) ← layerRef key.P S 0 tree0 (leaf0 % 2 ^ h) h M
  let (sig1, M) ← layerRef key.P S 1 tree1 (leaf1 % 2 ^ h) h M
  let (sig2, _) ← signLayer key (leaf2 * 1024) 2 M
  some (pk, R ++ fors ++ sig0 ++ sig1 ++ sig2)

def hex2 (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d.getD (b.toNat / 16) '0', d.getD (b.toNat % 16) '0']

def lines (bs : Bytes) : String := String.intercalate "\n" (bs.map hex2) ++ "\n"

def readHex (path : String) : IO Bytes := do
  let s ← IO.FS.readFile path
  return hex (String.ofList (s.toList.filter fun c => c.isDigit || (c ≥ 'a' && c ≤ 'f')))

/-- The keygen `kept` array image (level-major, node (z, i) at byte 20 (off z + i); surrogates at 40,940 +
    20 j, P at 41,320, prf at 41,340, root at 41,372; b = 10 only). -/
def keptImage (key : SecretKey) : Bytes :=
  let b := key.b
  let off (z : Nat) := (List.range z).foldl (fun a k => a + 2 ^ (b - k)) 0
  let nodes := (List.range (b + 1)).foldl (fun (img : Array UInt8) z =>
    (List.range (2 ^ (b - z))).foldl (fun img i =>
      let n := (key.kept.getD z []).getD i []
      (List.range 20).foldl (fun img k => img.set! (20 * (off z + i) + k) (n.getD k 0)) img) img)
    (Array.replicate 65536 0)
  let img := key.surrogates.zipIdx.foldl (fun (img : Array UInt8) (s, j) =>
    (List.range 20).foldl (fun img k => img.set! (40940 + 20 * j + k) (s.getD k 0)) img) nodes
  let img := (List.range 20).foldl (fun img k => img.set! (41320 + k) (key.P.getD k 0)) img
  let img := (List.range 32).foldl (fun img k => img.set! (41340 + k) (key.prf.getD k 0)) img
  let img := (List.range 20).foldl (fun img k => img.set! (41372 + k) (key.root.getD k 0)) img
  img.toList

def main (args : List String) : IO UInt32 := do
  match args with
  | "dump" :: dir :: b :: bDig :: h :: nT :: rest =>
    let b := b.toNat!; let bDig := bDig.toNat!; let h := h.toNat!; let nT := nT.toNat!
    let m0 := Sparkle.Tests.PQC.LeanSphincsRef.message
    let m := match rest with
      | "msgflip" :: k :: _ => m0.set k.toNat! (m0.getD k.toNat! 0 ^^^ 1)
      | _ => m0
    let S := Sparkle.Tests.PQC.LeanSphincsRef.seed
    IO.FS.createDirAll dir
    match refSign S b bDig h nT m with
    | none => IO.println "refSign: no randomizer found"; return 1
    | some (pk, sig) =>
      IO.FS.writeFile s!"{dir}/seed.hex" (lines S)
      IO.FS.writeFile s!"{dir}/msg.hex" (lines m)
      IO.FS.writeFile s!"{dir}/exp.hex" (lines sig)
      IO.FS.writeFile s!"{dir}/pk.hex" (lines pk)
      if b == 10 then IO.FS.writeFile s!"{dir}/kept.hex" (lines (keptImage (keygen S 10).2))
      IO.println s!"dumped: signature {sig.length} bytes, pk {pk.length} bytes"
      let profile := b == 10 && bDig == 10 && h == 5 && nT == 17 && rest.isEmpty
      if profile then
        let same := sig == Sparkle.Tests.PQC.LeanSphincsRef.signature && pk == Sparkle.Tests.PQC.LeanSphincsRef.publicKey
        IO.println s!"profile: expected stream equals the committed official signature and public key: {same}"
        return (if same then 0 else 1)
      return 0
  | ["official", dir] =>
    -- the committed official Standard vector (no recomputation): seed, message, signature, public key
    IO.FS.createDirAll dir
    IO.FS.writeFile s!"{dir}/seed.hex" (lines Sparkle.Tests.PQC.LeanSphincsRef.seed)
    IO.FS.writeFile s!"{dir}/msg.hex" (lines Sparkle.Tests.PQC.LeanSphincsRef.message)
    IO.FS.writeFile s!"{dir}/exp.hex" (lines Sparkle.Tests.PQC.LeanSphincsRef.signature)
    IO.FS.writeFile s!"{dir}/pk.hex" (lines Sparkle.Tests.PQC.LeanSphincsRef.publicKey)
    IO.println s!"official vector: signature {Sparkle.Tests.PQC.LeanSphincsRef.signature.length} bytes, pk {Sparkle.Tests.PQC.LeanSphincsRef.publicKey.length} bytes"
    return 0
  | ["verify", dir] =>
    let got ← readHex s!"{dir}/got.hex"
    let pk ← readHex s!"{dir}/pk.hex"
    let m ← readHex s!"{dir}/msg.hex"
    let exp ← readHex s!"{dir}/exp.hex"
    let eq := got == exp
    let ver := verify pk m got
    let verS := if got.length == SIG then toString ver else "n/a (the stream is not a 6,772-byte profile signature)"
    IO.println s!"captured {got.length} bytes; equals the reference stream: {eq}; verifier reference `verify pk m sig`: {verS}"
    return (if eq && (ver || got.length != SIG) then 0 else 1)
  | _ =>
    IO.println "usage: pqc-signer-ref dump DIR b bDig h nT [msgflip K] | official DIR | verify DIR"
    return 2

end Sparkle.Tests.PQC.SignerRef
