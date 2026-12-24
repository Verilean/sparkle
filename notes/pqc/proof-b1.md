# PQC proof step B1: the official `Spec.position` against the DigestHW ports

Scope. This is a kernel-checked theorem about ONE combinational part of the existing circuit
`IP/PQC/DigestHW.lean`: the output ports `index`, `tree0`, `leaf0`, `tree1`, `leaf1`, `leaf2` are the official
`Spec.position` of the output index. It is **not** a proof of the hash (Keccak/SHAKE), of the randomizer
search (that it finds an index, or stops), or of the signature. Sections 5 and 6 list what is not covered.

Labels: "proved" = checked by the Lean kernel in the build below. "Measured" = observed in the build log of this job.
"Estimate" = arithmetic, not measured.

## 1. What is imported, and how the normal build stays clean

* Upstream: the pinned leanSPHINCS checkout, commit `8cc0d76056d9a102bb08fd245d96bb08e77b3e0a`, package root
  `formal/` (Lean v4.36.0, the same toolchain as this repository). The official definition used is
  `leanSphincs.Spec.position` (`formal/Scheme/Spec.lean`, with `LAYERS = [5, 5, 20]`), imported as it is,
  not copied.
* Mechanism: a separate Lake package `proofs/pqc-spec/` (same sidecar pattern as `proofs/`). Its
  `lakefile.toml` requires Sparkle **by path** (`../../`) and upstream **by path**
  (`../../workspaces/lean-sphincs/formal`, i.e. the pinned checkout is placed at `workspaces/lean-sphincs`
  of the repository root; the directory is not tracked by git). Upstream pulls VCVio (rev `f1e63c78…`) and
  Mathlib (rev `fc4f59e5…`, as in upstream's manifest) in; those revisions come from upstream's own
  `lake-manifest.json`, so the sidecar resolved the same ones (measured: the fetch log names them).
* Sparkle's root `lakefile.lean` is unchanged; no root target depends on `proofs/pqc-spec`, so
  `lake build` at the root neither fetches nor builds upstream, VCVio or the sidecar.
  (The sidecar does build `IP.PQC.DigestHW` and its Sparkle dependencies, as modules of the Sparkle package.)
* Import was feasible offline from the build cache: yes (Mathlib came from the node's cache, the other
  packages were fetched at their pinned revisions).

## 2. Statements (Lean text, from `proofs/pqc-spec/PqcSpec/`)

The hardware slices, as functions of the 30-bit index (`Position.lean`; they restate the `extractLsb'` calls of
DigestHW's outputs):

```lean
def hwTree0 (i : BitVec 30) : BitVec 25 := i.extractLsb' 5 25
def hwLeaf0 (i : BitVec 30) : BitVec 5  := i.extractLsb' 0 5
def hwTree1 (i : BitVec 30) : BitVec 20 := i.extractLsb' 10 20
def hwLeaf1 (i : BitVec 30) : BitVec 5  := i.extractLsb' 5 5
def hwLeaf2 (i : BitVec 30) : BitVec 20 := i.extractLsb' 10 20

theorem position_layer0 (i : BitVec 30) :
    position i.toNat 0 = ((hwTree0 i).toNat, (hwLeaf0 i).toNat)
theorem position_layer1 (i : BitVec 30) :
    position i.toNat 1 = ((hwTree1 i).toNat, (hwLeaf1 i).toNat)
theorem position_layer2 (i : BitVec 30) :     -- layer-2 tree: derived value 0, DigestHW has no port for it
    position i.toNat 2 = (0, (hwLeaf2 i).toNat)
```

These hold for every 30-bit index (no hypothesis). The layer-2 tree `0` is derived: `index < 2^30` and the
layer-2 tree is `index / 2^10 / 2^20`.

The circuit (`Circuit.lean`). `State` is the register tuple of `digestHW`'s `circuit do`; `foundOf` is the
`foundR` slot, `dOf` the `dR` slot, `idxOfD d = d.extractLsb' 8 25 ++ d.extractLsb' 0 5` is DigestHW's `idxNow`.

```lean
theorem digestHW_position (start loadEn : Signal dom Bool) (loadData : Signal dom (BitVec 8))
    (bIn : Signal dom (BitVec 5)) (cap : Signal dom (BitVec 33)) :
    ∃ L : Signal dom State, ∀ t,
      let o := digestHW start loadEn loadData bIn cap
      o.found.val t = foundOf (L.val t) ∧
      (o.found.val t = true →
        o.index.val t = idxOfD (dOf (L.val t)) ∧
        position (o.index.val t).toNat 0 = ((o.tree0.val t).toNat, (o.leaf0.val t).toNat) ∧
        position (o.index.val t).toNat 1 = ((o.tree1.val t).toNat, (o.leaf1.val t).toNat) ∧
        position (o.index.val t).toNat 2 = (0, (o.leaf2.val t).toNat)) ∧
      (o.found.val t = false →
        o.index.val t = 0#30 ∧ o.tree0.val t = 0#25 ∧ o.leaf0.val t = 0#5 ∧
        o.tree1.val t = 0#20 ∧ o.leaf1.val t = 0#5 ∧ o.leaf2.val t = 0#20) ∧
      (position (o.index.val t).toNat 0 = ((o.tree0.val t).toNat, (o.leaf0.val t).toNat) ∧
       position (o.index.val t).toNat 1 = ((o.tree1.val t).toNat, (o.leaf1.val t).toNat) ∧
       position (o.index.val t).toNat 2 = (0, (o.leaf2.val t).toNat))

theorem digestHW_found_at_reset ... : (digestHW start loadEn loadData bIn cap).found.val 0 = false
```

`digestHW_ports` is the lemma underneath: every port is, at every cycle, `if foundOf (L.val t) then <slice of
idxNow> else 0`, each proved by `rfl` after the circuit is unfolded.

Reading of the result about the real circuit:

* The ports are zeroed when `found` is false, as in the code (`Signal.mux foundR … 0`), so the actual circuit
  does what the DigestHW header comment says. No discrepancy was found. The proof is by definitional unfolding;
  if the circuit did not zero them, `rfl` would have failed.
* The statement is for all input signals (`start`, `loadEn`, `loadData`, `bIn`, `cap`) and every cycle `t`.
  There is no start-latch assumption and no input-hold assumption; the circuit has no index input and none was
  added. Reset and start follow the clock semantics of `Signal.loop`/`Signal.register`: at cycle 0 the state
  is the reset state (`digestHW_found_at_reset`: `found` is false there, so all ports read 0), and `start`
  affects the ports only through the circuit's own registers (inside `L`), which the theorem does not constrain.
* `L` is the circuit's own register trace (the `Signal.loop` of `runCircuitH`, abstracted by `generalize` in
  the proof; the existential is how that is written in a statement). The claims that do not mention `L`
  (zero when not found; ports = `Spec.position` of `o.index`, for all `t`) are plain facts about the outputs.
  The claim `o.index = idxOfD (dOf L)` ties the output index to the `dR` register's slot, and rests on the
  proof, not on a name visible in the statement.

Index formula against the official digest (`Digest.lean`, **conditional**):

```lean
theorem idxOfD_spec (d : Bytes) (D : BitVec 216) (hlen : 27 ≤ d.length)
    (hD : D.toNat = toNat (d.take 27)) :
    (idxOfD D).toNat = toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5
```

The right side is the index of `Spec.digest`. The hypothesis `hD` says the register `dR` holds the first 27 bytes of
the digest `d` (big-endian, byte 26 lowest). That `dR` really holds them is a property of the Keccak hardware
and the byte feeder, **not proved here**.

## 3. Why memory and completion waits do not apply

The ports are a combinational function of the registers `foundR` and `dR` (slices, one `mux`, no memory read,
no handshake). Nothing is waited for: the claim is about every cycle, and the value of `dR` at a cycle is
whatever the circuit has produced by then. Whether and when `found` becomes true (the sponge finishing, the
search stopping) is not part of this statement; that is the unproved search/hash part.

## 4. Build and results

Prepare (once): put the pinned checkout at `workspaces/lean-sphincs` of the repository root, for example
`mkdir -p workspaces/lean-sphincs && git -C <upstream clone> archive 8cc0d76056d9a102bb08fd245d96bb08e77b3e0a | tar -x -C workspaces/lean-sphincs`.

Run (not a default target of Sparkle):

```
cd proofs/pqc-spec && lake exe cache get && lake build PqcSpec
# in a kjob pod, from the repository root:
kjob lake -d proofs/pqc-spec exe cache get
kjob lake -d proofs/pqc-spec build PqcSpec
```

Measured (this job, one node, Mathlib cache present, VCVio and upstream `Scheme` built from source):
"Build completed successfully (6024 jobs)", 160 s wall, no `sorry` (no `sorry` warning in the log). The
module `PqcSpec/Axioms.lean` prints the axioms; the build log shows:

```
position_layer0           depends on axioms: [propext, Quot.sound]
position_layer1           depends on axioms: [propext, Quot.sound]
position_layer2           depends on axioms: [propext, Quot.sound]
digestHW_ports            depends on axioms: [propext, Classical.choice, Quot.sound]
digestHW_position         depends on axioms: [propext, Classical.choice, Quot.sound]
digestHW_found_at_reset   depends on axioms: [propext, Classical.choice, Quot.sound]
idxOfD_spec               depends on axioms: [propext, Classical.choice, Quot.sound]
```

Control (measured): replacing the layer-1 tree slice `extractLsb' 10 20` by `extractLsb' 9 20` makes the same
proof fail (`omega` finds a counterexample), and the index 1024 gives a concrete difference (checked by
`decide +kernel`), so the theorem does not hold for an arbitrary slice.

Not measured: a full cold build from an empty package directory (an estimate from the upstream reproduction in
`proof-inventory.md` is of the order of an hour, because of VCVio and upstream; here those were built on a node
that had the other caches).

## 5. What this covers and what it does not

Covers: the bit slicing of the 30-bit index into the (tree, leaf) ports of the existing `digestHW`, for the
profile `LAYERS = [5, 5, 20]`, against the official `Spec.position`; the found-gating of those ports; the reset
value of `found`.

Does not cover:
* the hash: that `dR` holds the Keccak-256 digest bytes of the official input (`idxOfD_spec` assumes it);
* the randomizer search: that `found` is ever true, that the first accepted `R` is the official one, the
  acceptance test (`okB`), the attempt cap, or termination;
* the signature, the WOTS/FORS/hypertree parts, memory or the host path;
* that the ports are used correctly by whatever reads them downstream;
* the generated file `DigestHW.lean` against its generator (the proof is over the committed file);
* `lake comparator` for upstream (not run).
