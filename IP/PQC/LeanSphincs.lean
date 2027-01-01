/-
  leanSPHINCS reference transcription (notes/pqc/contract.md §6).

  A line-by-line transcription of `formal/Scheme/Spec.lean` of
  ethereum/lean-sphincs at 8cc0d76056d9a102bb08fd245d96bb08e77b3e0a (dual-licensed MIT OR
  Apache-2.0), with the permutation oracle replaced by the concrete `keccakF` of
  `IP.Crypto.Proof.Keccak256` through `IP.PQC.Shake256`. Each definition names the Spec.lean
  lines it follows. Only the `Standard` profile's code paths are used by the hardware, but the
  transcription keeps `b` as a parameter like the spec.

  This file is checked against the official vectors (Tests/PQC/LeanSphincsRef.lean); it is
  not itself a proof of equivalence with Spec.lean.
-/
import IP.PQC.Shake256

namespace Sparkle.IP.PQC.LeanSphincs

abbrev Bytes := List UInt8

/-! ### Parameters (Spec.lean L30-L62) -/

def N : Nat := 20
def LAYERS : List Nat := [5, 5, 20]
def K : Nat := 17
def A : Nat := 10
def V : Nat := 40
def W : Nat := 16
def T : Nat := 375
def MSG_LEN : Nat := 40
def SIG : Nat := N + K * (A + 1) * N + (LAYERS.map fun h => 4 + V * N + h * N).sum
def ATTEMPTS : Nat := 2 ^ 32

inductive Profile where
  | standard
  | automated
  deriving DecidableEq

def Profile.b : Profile → Nat
  | .standard => 10
  | .automated => 20

def Profile.limit : Profile → Nat
  | .standard => 130_687
  | .automated => 33_981_680

def TAG : Bytes := "leanSPHINCS".toUTF8.toList
def CONTEXT : Bytes := "leanSPHINCS:160-v1".toUTF8.toList
def FRAME : Bytes := [0x00, 0x12] ++ CONTEXT

def CHAIN : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def FORS_TREE : Nat := 3
def FORS_ROOTS : Nat := 4
def WOTS_PRF : Nat := 5
def FORS_PRF : Nat := 6
def ENCODING : Nat := 7
def SURROGATE : Nat := 8
def KEYS : Nat := 9

/-! ### Hashes and encodings (Spec.lean L85-L109) -/

def keccak256 (data : Bytes) : Bytes := (Shake256.keccak256 data.toArray).toList
def shake256 (data : Bytes) (length : Nat) : Bytes := (Shake256.shake256 data.toArray length).toList

/-- `width` bytes of `x`, big-endian (Spec.lean `be`). -/
def be (width x : Nat) : Bytes :=
  (List.range width).map fun i => (x / 256 ^ (width - 1 - i) % 256).toUInt8

def toNat (x : Bytes) : Nat := x.foldl (fun n byte => 256 * n + byte.toNat) 0

/-- Consecutive pieces of `size` bytes, the last one shorter (Mathlib's `List.toChunks`,
    which Spec.lean uses, for `size > 0`; every use here has `size > 0`). -/
def chunks (x : Bytes) (size : Nat) : List Bytes :=
  if size = 0 then [x] else go x x.length
where
  go (x : Bytes) : Nat → List Bytes
    | 0 => []
    | fuel + 1 => if x.isEmpty then [] else x.take size :: go (x.drop size) fuel

def adrs (layer tree typ : Nat) (keypair word2 word3 : Nat := 0) : Bytes :=
  be 1 layer ++ be 8 tree ++ be 1 typ ++ be 4 keypair ++ be 4 word2 ++ be 4 word3

def th (P address x : Bytes) : Bytes := (keccak256 (P ++ address ++ x)).take N

def secrets (P S : Bytes) (count : Nat) (address : Bytes) : List Bytes :=
  chunks (shake256 (P ++ address ++ S) (count * N)) N

/-! ### Trees (Spec.lean L116-L134) -/

def merkle (node : Nat → Nat → Bytes → Bytes) : (height : Nat) → List Bytes → List (List Bytes)
  | 0, leaves => [leaves]
  | height + 1, leaves =>
      let levels := merkle node height leaves
      let low := levels.getLastD []
      let high := (List.range (low.length / 2)).map fun i =>
        node (height + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) [])
      levels ++ [high]

def climb (node : Nat → Nat → Bytes → Bytes) (value : Bytes) (index : Nat) (path : List Bytes) :
    Bytes :=
  path.zipIdx.foldl (fun value (sibling, z) =>
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-! ### WOTS+C (Spec.lean L138-L188) -/

def chain (P : Bytes) (layer tree leaf i : Nat) (value : Bytes) (start stop : Nat) : Bytes :=
  (List.range' start (stop - start)).foldl
    (fun value j => th P (adrs layer tree CHAIN leaf i j) value) value

def digits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : List Nat :=
  let h := toNat (keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter))
  (List.range V).map fun i => h / 2 ^ (256 - 4 * (i + 1)) % 16

def wotsSecrets (P S : Bytes) (layer tree leaf : Nat) : List Bytes :=
  secrets P S V (adrs layer tree WOTS_PRF leaf)

def wotsPk (P S : Bytes) (layer tree leaf : Nat) : Bytes :=
  let starts := wotsSecrets P S layer tree leaf
  let ends := starts.zipIdx.map fun (x, i) => chain P layer tree leaf i x 0 (W - 1)
  th P (adrs layer tree WOTS_PK leaf) ends.flatten

def wotsCounter (P : Bytes) (layer tree leaf : Nat) (M : Bytes) :
    (attempts c : Nat) → Option (Nat × List Nat)
  | 0, _ => none
  | attempts + 1, c =>
      let x := digits P layer tree leaf M (be 4 c)
      if x.sum = T then some (c, x) else wotsCounter P layer tree leaf M attempts (c + 1)

def wotsSign (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) : Option Bytes := do
  let (c, x) ← wotsCounter P layer tree leaf M ATTEMPTS 0
  let starts := wotsSecrets P S layer tree leaf
  let values := starts.zipIdx.map fun (start, i) => chain P layer tree leaf i start 0 (x.getD i 0)
  some (be 4 c ++ values.flatten)

def wotsPkFromSig (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) : Option Bytes :=
  let x := digits P layer tree leaf M (sig.take 4)
  if x.sum ≠ T then none else
    let ends := (chunks (sig.drop 4) N).zipIdx.map fun (value, i) =>
      chain P layer tree leaf i value (x.getD i 0) (W - 1)
    some (th P (adrs layer tree WOTS_PK leaf) ends.flatten)

def treeNode (P : Bytes) (layer tree : Nat) : Nat → Nat → Bytes → Bytes :=
  fun z i x => th P (adrs layer tree TREE 0 z i) x

/-! ### FORS (Spec.lean L192-L215) -/

def forsNode (P : Bytes) (tree leaf c : Nat) : Nat → Nat → Bytes → Bytes :=
  fun z i x => th P (adrs 0 tree FORS_TREE leaf z (c * 2 ^ (A - z) + i)) x

def forsSign (P S : Bytes) (tree leaf : Nat) (indices : List Nat) : Bytes × Bytes :=
  let (roots, sig) := indices.zipIdx.foldl (fun (roots, sig) (s, c) =>
    let node := forsNode P tree leaf c
    let sk := secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A))
    let leaves := sk.zipIdx.map fun (x, j) => node 0 j x
    let levels := merkle node A leaves
    let path := (List.range A).map fun z => (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
    (roots ++ (levels.getD A []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten))
    (([] : Bytes), ([] : Bytes))
  (th P (adrs 0 tree FORS_ROOTS leaf) roots, sig)

def forsPkFromSig (P : Bytes) (tree leaf : Nat) (indices : List Nat) (sig : Bytes) : Bytes :=
  let roots := (indices.zip (chunks sig ((A + 1) * N))).zipIdx.map fun ((s, opening), c) =>
    let node := forsNode P tree leaf c
    let leafHash := node 0 s (opening.take N)
    climb node leafHash s (chunks (opening.drop N) N)
  th P (adrs 0 tree FORS_ROOTS leaf) roots.flatten

/-! ### Digest and position (Spec.lean L219-L232) -/

def digest (R P root m : Bytes) : Nat × List Nat :=
  let d := keccak256 (R ++ P ++ root ++ FRAME ++ m)
  let bits := toNat (d.take 22)
  let index := toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5
  (index, (List.range K).map fun c => bits / 2 ^ (176 - A * (c + 1)) % 2 ^ A)

def position (index layer : Nat) : Nat × Nat :=
  let e := index / 2 ^ (LAYERS.take layer).sum
  (e / 2 ^ LAYERS.getD layer 0, e % 2 ^ LAYERS.getD layer 0)

/-! ### Keys, signing, verification (Spec.lean L236-L293) -/

structure SecretKey where
  S : Bytes
  P : Bytes
  prf : Bytes
  root : Bytes
  b : Nat
  kept : List (List Bytes)
  surrogates : List Bytes

def keygen (S : Bytes) (b : Nat) : Bytes × SecretKey :=
  let o := shake256 (TAG ++ List.replicate 8 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32)
  let P := o.take N
  let prf := o.drop N
  let node := treeNode P 2 0
  let leaves := (List.range (2 ^ b)).map fun j => wotsPk P S 2 0 j
  let kept := merkle node b leaves
  let surrogates := if b < 20 then secrets P S (20 - b) (adrs 2 0 SURROGATE) else []
  let root := surrogates.zipIdx.foldl (fun root (surrogate, j) => node (b + j + 1) 0 (root ++ surrogate))
    ((kept.getD b []).getD 0 [])
  (P ++ root, ⟨S, P, prf, root, b, kept, surrogates⟩)

def randomizer (sk : SecretKey) (m : Bytes) : (attempts R : Nat) → Option (Bytes × Nat × List Nat)
  | 0, _ => none
  | attempts + 1, R =>
      let (index, indices) := digest (be N R) sk.P sk.root m
      if (position index 2).2 < 2 ^ sk.b then some (be N R, index, indices)
      else randomizer sk m attempts ((R + 1) % 2 ^ (8 * N))

def signLayer (sk : SecretKey) (index layer : Nat) (M : Bytes) : Option (Bytes × Bytes) := do
  let (tree, leaf) := position index layer
  let wots ← wotsSign sk.P sk.S layer tree leaf M
  if layer < 2 then
    let height := LAYERS.getD layer 0
    let leaves := (List.range (2 ^ height)).map fun j => wotsPk sk.P sk.S layer tree j
    let levels := merkle (treeNode sk.P layer tree) height leaves
    let path := (List.range height).map fun z => (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    some (wots ++ path.flatten, (levels.getD height []).getD 0 [])
  else
    let path := (List.range sk.b).map fun z => (sk.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    some (wots ++ path.flatten ++ sk.surrogates.flatten, sk.root)

def sign (sk : SecretKey) (m : Bytes) : Option Bytes := do
  if m.length ≠ MSG_LEN then none else
    let o := keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)
    let (R, index, indices) ← randomizer sk m ATTEMPTS (toNat (o.take N))
    let (tree, leaf) := position index 0
    let (M, fors) := forsSign sk.P sk.S tree leaf indices
    let (sig0, M) ← signLayer sk index 0 M
    let (sig1, M) ← signLayer sk index 1 M
    let (sig2, _) ← signLayer sk index 2 M
    some (R ++ fors ++ sig0 ++ sig1 ++ sig2)

def verifyLayer (P : Bytes) (index layer : Nat) (M sig : Bytes) : Option Bytes := do
  let (tree, leaf) := position index layer
  let pk ← wotsPkFromSig P layer tree leaf M (sig.take (4 + V * N))
  some (climb (treeNode P layer tree) pk leaf (chunks (sig.drop (4 + V * N)) N))

def verify (pk m sig : Bytes) : Bool :=
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then false else
    let P := pk.take N
    let root := pk.drop N
    let (index, indices) := digest (sig.take N) P root m
    let (tree, leaf) := position index 0
    let M := forsPkFromSig P tree leaf indices ((sig.drop N).take (K * (A + 1) * N))
    let s0 := sig.drop (N + K * (A + 1) * N)
    match verifyLayer P index 0 M (s0.take (4 + V * N + 5 * N)) with
    | none => false
    | some M =>
      let s1 := s0.drop (4 + V * N + 5 * N)
      match verifyLayer P index 1 M (s1.take (4 + V * N + 5 * N)) with
      | none => false
      | some M =>
        let s2 := s1.drop (4 + V * N + 5 * N)
        match verifyLayer P index 2 M s2 with
        | none => false
        | some M => decide (M = root)

end Sparkle.IP.PQC.LeanSphincs
