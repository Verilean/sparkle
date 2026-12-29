/-
  IP.PQC.Proof.CmdHist — the EXTERNAL COMMAND HISTORY ACCEPTED BY THE SEQUENCER, and `KeyPair` derived from a common
  history (notes/pqc/shared-sponge.md, section 15.13, item 1).

  `KeyPair` (DedKeys) asked, for paired captures, (a) the same number of keygen port `done`s before the two sign starts
  and (b) keygen's idle commands prefix-compatible up to them (`KCmdPre`). Both are derived here from the commands the
  two SEQUENCERS accept:
  * `hist W D T`: the list of commands the sequencer `W` ACCEPTED (at `IDLE`) before `T`, each with its external
    data: `cmdClr`, the seed load (`idle && loadEn`) with its byte, `cmdKg` with its `bIn`, `cmdSignOk`, `cmdSignNo`,
    `cmdKgNo` (`Cmd`). `D : SeqD` carries the external seed byte / `bIn` and keygen's `bIn` register `bkR`; `SeqDOK`
    is the data wiring (keygen's `loadData` is the external byte, its `bIn` is `bkR`, `bkR <~ cmdKg ? bIn : bkR`,
    `cmdKg` excludes `cmdClr` and the seed load), satisfied by the generated top (`top_seqDOK`, kernel-`rfl` facts of
    TopHistView / TopSeqView).
  * `kh_eq`: keygen's idle command list is the keygen part of the history, up to the one command still in flight
    (a `cmdKg` accepted at `T - 1` reaches keygen as `start` at `T`): `kh W D T = kcmds kx T ++ pend W D T`.
  * `kcmdpre_of_hist`: two configurations whose accepted histories are prefix-compatible up to `B1` / `B2`
    (`HistPre`) present prefix-compatible keygen commands up to `B1` / `B2` (`KCmdPre`).
  * `hist_eq_at_sign`: at two sign starts with the same number of earlier accepted sign commands (`nsign`) below the
    bounds, the two histories are EQUAL; so keygen's command lists there are equal (`kcmds_at_sign`), keygen is idle
    there, and `kndone_sync_loc` (KeygenSync) gives the same number of keygen port `done`s (`kndone_at_sign`).
  * `keypair_of_hist`: `KeyPair` from `HistPre` and `SignPair` (the paired captures belong to sign starts of the same
    rank: the same number of earlier accepted sign commands). `top_layer_chain_hist`, `top_layer_result_hist`: the
    top's layer against the dedicated configuration with `KeyPair` replaced by those.
  NOT derived: `SignPair` (the rank of a capture's signature; the layer's capture count per signature is not fixed
  here), the layer's / FORS's / the digest's command prefixes (their command data depends on the sign's data path).
-/
import IP.PQC.Proof.KeygenSync
import IP.PQC.Proof.DedKeys
import IP.PQC.Proof.TopHistView

set_option linter.unusedVariables false

namespace Sparkle.IP.PQC.Proof.CmdHist

open Sparkle.Core Sparkle.Core.Domain Sparkle.Core.Signal
open Sparkle.IP.PQC.Proof.SeqGen
open Sparkle.IP.PQC.Proof.TopSeqView (stNext)
open Sparkle.IP.PQC.Proof.KeygenStep Sparkle.IP.PQC.Proof.KeygenModel Sparkle.IP.PQC.Proof.KeygenSplit
open Sparkle.IP.PQC.Proof.LayerLink (LSt LInV)
open Sparkle.IP.PQC.Proof.SpArbiter (acc Svc)
open Sparkle.IP.PQC.Proof.DigestModel (acc_step)
open Sparkle.IP.PQC.Proof.KeygenLoc (KCmdPre kcmdpre_mono)
open Sparkle.IP.PQC.Proof.KeygenSync (kcmds_succ kndone_sync_loc)

/-- The data the sequencer passes with its commands: the external seed byte and `bIn` at each cycle, and keygen's
    `bIn` register (`bkR`). -/
structure SeqD where
  ldD : Nat → BitVec 8
  bI : Nat → BitVec 4
  bk : Nat → BitVec 4

/-- THE DATA WIRING (the generated top's: `top_seqDOK`). -/
structure SeqDOK (W : SeqW) (D : SeqD) (kx : Nat → KInV) : Prop where
  kgx : ∀ t, W.cKg t = true → W.cClr t = false ∧ W.ld t = false
  ldat : ∀ t, (kx t).loadData = D.ldD t
  kb : ∀ t, (kx t).bIn = D.bk t
  bks : ∀ t, D.bk (t + 1) = (if W.cKg t then D.bI t else D.bk t)

/-- One command accepted by the sequencer, with its external data. -/
structure Cmd where
  clr : Bool
  load : Bool
  data : BitVec 8
  kg : Bool
  b : BitVec 4
  sign : Bool
  signNo : Bool
  kgNo : Bool

/-- A cycle where the sequencer accepts a command. -/
def accepted (W : SeqW) (t : Nat) : Bool :=
  W.cClr t || W.ld t || W.cKg t || W.cSOk t || W.cSNo t || W.cKNo t

/-- The command accepted at `t` with its data (data masked when not used). -/
def cmdAt (W : SeqW) (D : SeqD) (t : Nat) : Cmd :=
  ⟨W.cClr t, W.ld t, (if W.ld t then D.ldD t else 0#8), W.cKg t, (if W.cKg t then D.bI t else 0#4), W.cSOk t,
   W.cSNo t, W.cKNo t⟩

/-- THE ACCEPTED COMMAND HISTORY before `T`. -/
def hist (W : SeqW) (D : SeqD) (T : Nat) : List Cmd := acc (accepted W) (cmdAt W D) 0 T

/-- Two configurations accepted prefix-compatible histories up to the bounds. -/
def HistPre (W1 : SeqW) (D1 : SeqD) (W2 : SeqW) (D2 : SeqD) (B1 B2 : Nat) : Prop :=
  ∀ T1 T2, T1 ≤ B1 → T2 ≤ B2 → hist W1 D1 T1 <+: hist W2 D2 T2 ∨ hist W2 D2 T2 <+: hist W1 D1 T1

/-- The number of accepted sign commands before `T`. -/
def nsign (W : SeqW) (D : SeqD) (T : Nat) : Nat := ((hist W D T).filter (·.sign)).length

/-- Keygen's command values (`cmdX` of a seed load / of a start). -/
def loadC (d : BitVec 8) : KInV := ⟨false, 0#4, true, d, 0#5, 0#10, 0#5, false, false, 0#8, false⟩
def startC (b : BitVec 4) : KInV := ⟨true, b, false, 0#8, 0#5, 0#10, 0#5, false, false, 0#8, false⟩

/-- The keygen part of one accepted command. -/
def kproj (c : Cmd) : List KInV := (if c.load then [loadC c.data] else []) ++ (if c.kg then [startC c.b] else [])

/-- The keygen part of the history. -/
def kh (W : SeqW) (D : SeqD) (T : Nat) : List KInV := (hist W D T).flatMap kproj

/-- The keygen start still in flight at `T` (`cmdKg` accepted at `T - 1`). -/
def pend (W : SeqW) (D : SeqD) : Nat → List KInV
  | 0 => []
  | T + 1 => if W.cKg T then [startC (D.bI T)] else []

theorem hist_succ (W : SeqW) (D : SeqD) (T : Nat) :
    hist W D (T + 1) = hist W D T ++ (if accepted W T then [cmdAt W D T] else []) := by
  unfold hist; rw [acc_step]

theorem kh_succ (W : SeqW) (D : SeqD) (T : Nat) :
    kh W D (T + 1) = kh W D T ++ ((if W.ld T then [loadC (D.ldD T)] else []) ++
      (if W.cKg T then [startC (D.bI T)] else [])) := by
  unfold kh; rw [hist_succ, List.flatMap_append]
  congr 1
  unfold accepted
  cases hc : W.cClr T <;> cases hl : W.ld T <;> cases hk : W.cKg T <;> cases hs : W.cSOk T <;>
    cases hn : W.cSNo T <;> cases ho : W.cKNo T <;> simp [kproj, cmdAt, hc, hl, hk, hs, hn, ho]

section G

variable {W : SeqW} {D : SeqD} {kx : Nat → KInV} {lx : Nat → LInV}

theorem st2_prev (h : SeqOK W kx lx) : ∀ t, W.st t = 2#5 → ∃ t', t = t' + 1 ∧ W.cKg t' = true
  | 0, e => by rw [h.st0] at e; exact absurd e (by decide)
  | t' + 1, e => ⟨t', rfl, Sparkle.IP.PQC.Proof.TopSeqInv.sn_2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h.step t').symm e⟩

theorem st1_of_cmd (h : SeqOK W kx lx) (t : Nat) (hc : W.cKg t = true ∨ W.ld t = true ∨ W.cSOk t = true) :
    W.st t = 1#5 :=
  Classical.byContradiction fun c => by
    obtain ⟨-, a2, a3, -, -, a6⟩ := h.off t c
    rcases hc with e | e | e
    · rw [a2] at e; exact absurd e (by decide)
    · rw [a6] at e; exact absurd e (by decide)
    · rw [a3] at e; exact absurd e (by decide)

theorem st2_next (h : SeqOK W kx lx) (hd : SeqDOK W D kx) (t : Nat) (hk : W.cKg t = true) : W.st (t + 1) = 2#5 := by
  have h1 := st1_of_cmd h t (Or.inl hk)
  rw [h.step t, h1, (hd.kgx t hk).1, hk]
  simp [stNext]

/-- Keygen's idle command cycles are the `KG_S` cycles and the seed loads. -/
theorem kiscmd_g (h : SeqOK W kx lx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx t)) (t : Nat) :
    kIsCmd kx t = ((W.st t == 2#5) || W.ld t) := by
  unfold kIsCmd
  rw [h.kst, h.kld]
  cases hc : ((W.st t == 2#5) || W.ld t)
  · simp only [Bool.and_false]
  · have h0 : kr_stR (R kx t) = 0#6 := Classical.byContradiction fun c => by
      have e3 := (g_inv h hq hl t).1 c
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with e | e
      · rw [e3] at e; exact absurd e (by decide)
      · have := st1_of_cmd h t (Or.inr (Or.inl e)); rw [e3] at this; exact absurd this (by decide)
    simp only [h0, beq_self_eq_true, Bool.true_and]

/-- KEYGEN'S COMMANDS ARE THE KEYGEN PART OF THE ACCEPTED HISTORY, up to the start still in flight. -/
theorem kh_eq (h : SeqOK W kx lx) (hd : SeqDOK W D kx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx t)) : ∀ T, kh W D T = kcmds kx T ++ pend W D T := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [kh_succ, ih, kcmds_succ, kiscmd_g h hq hl, List.append_assoc, List.append_assoc]
    congr 1
    -- pend T ++ kev T = kc T ++ pend (T + 1)
    have hA : ∀ T', T = T' + 1 → W.cKg T' = true →
        pend W D T ++ ((if W.ld T then [loadC (D.ldD T)] else []) ++ (if W.cKg T then [startC (D.bI T)] else [])) =
        (if ((W.st T == 2#5) || W.ld T) then [cmdX (kx T)] else []) ++ pend W D (T + 1) := by
      intro T' hT hk
      subst hT
      have s2 := st2_next h hd T' hk
      obtain ⟨-, a2, -, -, -, a6⟩ := h.off (T' + 1) (by rw [s2]; decide)
      have hcx : cmdX (kx (T' + 1)) = startC (D.bI T') := by
        have hs : (kx (T' + 1)).start = true := by rw [h.kst, s2]; rfl
        have hl' : (kx (T' + 1)).loadEn = false := by rw [h.kld, a6]
        have hb : (kx (T' + 1)).bIn = D.bI T' := by rw [hd.kb, hd.bks, hk]; rfl
        simp only [cmdX, startC, hs, hl', hb, ite_true, Bool.false_eq_true, ite_false]
      simp only [pend, hk, a2, a6, s2, ite_true, Bool.false_eq_true, ite_false, List.append_nil, beq_self_eq_true,
        Bool.true_or, hcx]
    cases T with
    | zero =>
      have h0 : W.st 0 = 0#5 := h.st0
      obtain ⟨-, a2, -, -, -, a6⟩ := h.off 0 (by rw [h0]; decide)
      simp [pend, a2, a6, h0]
    | succ T' =>
      by_cases hk : W.cKg T' = true
      · exact hA T' rfl hk
      · have hk' : W.cKg T' = false := by simpa using hk
        have hn2 : W.st (T' + 1) ≠ 2#5 := fun e => by
          obtain ⟨t', ht, hk2⟩ := st2_prev h _ e
          obtain rfl : t' = T' := by omega
          rw [hk'] at hk2; exact absurd hk2 (by decide)
        have e2 : (W.st (T' + 1) == 2#5) = false := by simpa using hn2
        cases hld : W.ld (T' + 1)
        · simp [pend, hk', e2]
        · have hkg : W.cKg (T' + 1) = false := by
            cases c : W.cKg (T' + 1)
            · rfl
            · rw [(hd.kgx _ c).2] at hld; exact absurd hld (by decide)
          have hcx : cmdX (kx (T' + 1)) = loadC (D.ldD (T' + 1)) := by
            have hs : (kx (T' + 1)).start = false := by rw [h.kst]; simpa using hn2
            have hl' : (kx (T' + 1)).loadEn = true := by rw [h.kld, hld]
            have hdd : (kx (T' + 1)).loadData = D.ldD (T' + 1) := hd.ldat _
            simp only [cmdX, loadC, hs, hl', hdd, ite_true, Bool.false_eq_true, ite_false]
          simp [pend, hk', e2, hkg, hcx]

theorem kcmds_pre_kh (h : SeqOK W kx lx) (hd : SeqDOK W D kx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx t)) (T : Nat) : kcmds kx T <+: kh W D T := by
  rw [kh_eq h hd hq hl T]; exact List.prefix_append _ _

/-- At a sign start no keygen start is in flight: keygen's commands there ARE the keygen part of the history. -/
theorem kcmds_at_sign0 (h : SeqOK W kx lx) (hd : SeqDOK W D kx) (hq : ∀ t, kReq (KR kx t) = false → (kx t).dn = false)
    (hl : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx t)) (s : Nat) (hs : W.cSOk s = true) :
    kcmds kx s = kh W D s := by
  rw [kh_eq h hd hq hl s]
  have h1 := st1_of_cmd h s (Or.inr (Or.inr hs))
  cases s with
  | zero => rfl
  | succ s' =>
    cases hk : W.cKg s'
    · simp [pend, hk]
    · rw [st2_next h hd s' hk] at h1; exact absurd h1 (by decide)

end G

theorem kh_pre (W1 : SeqW) (D1 : SeqD) (W2 : SeqW) (D2 : SeqD) (T1 T2 : Nat)
    (h : hist W1 D1 T1 <+: hist W2 D2 T2) : kh W1 D1 T1 <+: kh W2 D2 T2 := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.flatMap kproj, by unfold kh; rw [← hr, List.flatMap_append]⟩

/-- PREFIX-COMPATIBLE ACCEPTED HISTORIES GIVE PREFIX-COMPATIBLE KEYGEN COMMANDS (`KCmdPre`) up to the same bounds. -/
theorem kcmdpre_of_hist {W1 W2 : SeqW} {D1 D2 : SeqD} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV}
    (h1 : SeqOK W1 kx1 lx1) (hd1 : SeqDOK W1 D1 kx1) (hq1 : ∀ t, kReq (KR kx1 t) = false → (kx1 t).dn = false)
    (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx1 t))
    (h2 : SeqOK W2 kx2 lx2) (hd2 : SeqDOK W2 D2 kx2) (hq2 : ∀ t, kReq (KR kx2 t) = false → (kx2 t).dn = false)
    (hl2 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx2 t)) (B1 B2 : Nat) (hp : HistPre W1 D1 W2 D2 B1 B2) :
    KCmdPre kx1 kx2 B1 B2 := by
  intro T1 T2 a b
  have p1 := kcmds_pre_kh h1 hd1 hq1 hl1 T1
  have p2 := kcmds_pre_kh h2 hd2 hq2 hl2 T2
  rcases hp T1 T2 a b with e | e
  · exact List.prefix_or_prefix_of_prefix (p1.trans (kh_pre _ _ _ _ _ _ e)) p2
  · exact List.prefix_or_prefix_of_prefix p1 (p2.trans (kh_pre _ _ _ _ _ _ e))

theorem eq_of_pre_last (L1 L2 : List Cmd) (a b : Cmd) (ha : a.sign = true)
    (hn : (L1.filter (·.sign)).length = (L2.filter (·.sign)).length) (h : L1 ++ [a] <+: L2 ++ [b]) : L1 = L2 := by
  have hle := h.length_le
  simp only [List.length_append, List.length_singleton] at hle
  rcases Nat.lt_or_ge L1.length L2.length with hlt | hge
  · exfalso
    have e := List.prefix_iff_eq_take.mp h
    rw [List.take_append_of_le_length (by simp; omega)] at e
    have hp : L1 ++ [a] <+: L2 := e ▸ List.take_prefix _ _
    have := (hp.filter (·.sign)).length_le
    simp [List.filter_append, ha] at this
    omega
  · have e := h.eq_of_length (by simp; omega)
    exact (List.append_inj e (by omega)).1

/-- AT CORRESPONDING SIGN STARTS THE HISTORIES ARE EQUAL: sign starts `s1` / `s2` below the bounds, with the same
    number of earlier accepted sign commands, under `HistPre`. -/
theorem hist_eq_at_sign (W1 : SeqW) (D1 : SeqD) (W2 : SeqW) (D2 : SeqD) (B1 B2 : Nat) (hp : HistPre W1 D1 W2 D2 B1 B2)
    (s1 s2 : Nat) (hb1 : s1 < B1) (hb2 : s2 < B2) (hs1 : W1.cSOk s1 = true) (hs2 : W2.cSOk s2 = true)
    (hn : nsign W1 D1 s1 = nsign W2 D2 s2) : hist W1 D1 s1 = hist W2 D2 s2 := by
  have e1 : hist W1 D1 (s1 + 1) = hist W1 D1 s1 ++ [cmdAt W1 D1 s1] := by
    rw [hist_succ]; simp [accepted, hs1]
  have e2 : hist W2 D2 (s2 + 1) = hist W2 D2 s2 ++ [cmdAt W2 D2 s2] := by
    rw [hist_succ]; simp [accepted, hs2]
  rcases hp (s1 + 1) (s2 + 1) hb1 hb2 with h | h
  · rw [e1, e2] at h
    exact eq_of_pre_last _ _ _ _ (by simp [cmdAt, hs1]) hn h
  · rw [e1, e2] at h
    exact (eq_of_pre_last _ _ _ _ (by simp [cmdAt, hs2]) hn.symm h).symm

/-- At corresponding sign starts the two keygens accepted the same command lists. -/
theorem kcmds_at_sign {W1 W2 : SeqW} {D1 D2 : SeqD} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV}
    (h1 : SeqOK W1 kx1 lx1) (hd1 : SeqDOK W1 D1 kx1) (hq1 : ∀ t, kReq (KR kx1 t) = false → (kx1 t).dn = false)
    (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx1 t))
    (h2 : SeqOK W2 kx2 lx2) (hd2 : SeqDOK W2 D2 kx2) (hq2 : ∀ t, kReq (KR kx2 t) = false → (kx2 t).dn = false)
    (hl2 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx2 t)) (B1 B2 : Nat) (hp : HistPre W1 D1 W2 D2 B1 B2)
    (s1 s2 : Nat) (hb1 : s1 < B1) (hb2 : s2 < B2) (hs1 : W1.cSOk s1 = true) (hs2 : W2.cSOk s2 = true)
    (hn : nsign W1 D1 s1 = nsign W2 D2 s2) : kcmds kx1 s1 = kcmds kx2 s2 := by
  rw [kcmds_at_sign0 h1 hd1 hq1 hl1 s1 hs1, kcmds_at_sign0 h2 hd2 hq2 hl2 s2 hs2]
  unfold kh; rw [hist_eq_at_sign W1 D1 W2 D2 B1 B2 hp s1 s2 hb1 hb2 hs1 hs2 hn]

/-- THE SAME NUMBER OF KEYGEN PORT `done`s BEFORE CORRESPONDING SIGN STARTS (both keygens are idle there and accepted
    the same commands; `kndone_sync_loc`). -/
theorem kndone_at_sign {W1 W2 : SeqW} {D1 D2 : SeqD} {kx1 kx2 : Nat → KInV} {lx1 lx2 : Nat → LInV}
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (ok1 : KRunOK kx1 F) (ok2 : KRunOK kx2 F)
    (h1 : SeqOK W1 kx1 lx1) (hd1 : SeqDOK W1 D1 kx1) (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx1 t))
    (h2 : SeqOK W2 kx2 lx2) (hd2 : SeqDOK W2 D2 kx2) (hl2 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR lx2 t))
    (B1 B2 : Nat) (hp : HistPre W1 D1 W2 D2 B1 B2)
    (s1 s2 : Nat) (hb1 : s1 < B1) (hb2 : s2 < B2) (hs1 : W1.cSOk s1 = true) (hs2 : W2.cSOk s2 = true)
    (hn : nsign W1 D1 s1 = nsign W2 D2 s2) : kndone kx1 s1 = kndone kx2 s2 := by
  have hq1 : ∀ t, kReq (KR kx1 t) = false → (kx1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 : ∀ t, kReq (KR kx2 t) = false → (kx2 t).dn = false := fun t h => (ok2.quiet t h).2
  have i1 : kr_stR (R kx1 s1) = 0#6 := Classical.byContradiction fun c => by
    have := (g_inv h1 hq1 hl1 s1).1 c; rw [st1_of_cmd h1 s1 (Or.inr (Or.inr hs1))] at this
    exact absurd this (by decide)
  have i2 : kr_stR (R kx2 s2) = 0#6 := Classical.byContradiction fun c => by
    have := (g_inv h2 hq2 hl2 s2).1 c; rw [st1_of_cmd h2 s2 (Or.inr (Or.inr hs2))] at this
    exact absurd this (by decide)
  exact kndone_sync_loc kx1 kx2 F ok1 ok2 B1 B2
    (kcmdpre_of_hist h1 hd1 hq1 hl1 h2 hd2 hq2 hl2 B1 B2 hp) s1 s2 (by omega) (by omega) i1 i2
    (kcmds_at_sign h1 hd1 hq1 hl1 h2 hd2 hq2 hl2 B1 B2 hp s1 s2 hb1 hb2 hs1 hs2 hn)

/-! ## The generated top -/

section Top
open Sparkle.IP.PQC.Proof.TopSeqView Sparkle.IP.PQC.Proof.SpArbiterTop Sparkle.IP.PQC.Proof.SpArbiterTopArb
open Sparkle.IP.PQC.Proof.SpArbiterBridge (nextOf viewOf)
open Sparkle.IP.PQC.Proof.TopHistView (tHv hv_run hv_same)
open Sparkle.IP.PQC.Proof.KeygenLink (KIn kU kState kInAt)
open Sparkle.IP.PQC.Proof.LayerLink (LIn lU lState lInAt)
open Sparkle.IP.PQC.Proof.TopSeqInv (TopKey)
open Sparkle.IP.PQC.Proof.DedKeys (KeyPair)
open Sparkle.IP.PQC.Proof.ClientContract

variable {dom : DomainConfig}

/-- The top's command data: the external seed byte and `bIn`, the register `bkR`. -/
noncomputable def topD (x : TIn dom) : SeqD :=
  ⟨fun t => x.loadData.val t, fun t => x.bIn.val t, fun t => (tSeq x).bkR.val t⟩

/-- THE GENERATED TOP SATISFIES THE DATA WIRING (kernel-`rfl` facts of TopSeqView / TopHistView). -/
theorem top_seqDOK (x : TIn dom) : SeqDOK (topW x) (topD x) (kInAt (kI0 x)) := by
  refine ⟨fun t hk => ?_, fun t => rfl, fun t => rfl, fun t => ?_⟩
  · have c := sq_comb x (Signal.loop (nextOf (tI x) (tB x))) t
    obtain ⟨-, -, -, -, -, -, hany, hkg, -⟩ := c
    change (tSeq x).cmdKg.val t = true at hk
    rw [hkg, hany] at hk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    refine ⟨by show (tSeq x).cmdClr.val t = false; simpa using hk.1.1.1.2, ?_⟩
    show ((tSeq x).idle.val t && x.loadEn.val t) = false
    rw [hk.2]; simp
  · obtain ⟨-, -, -, hb⟩ := hv_run x t
    obtain ⟨-, -, -, -, hc, hbk, -⟩ := hv_same x (Signal.loop (nextOf (tI x) (tB x)))
    show (tSeq x).bkR.val (t + 1) = (if (tSeq x).cmdKg.val t then x.bIn.val t else (tSeq x).bkR.val t)
    rw [← hbk, ← hc]; exact hb

/-- THE PAIRED CAPTURES BELONG TO CORRESPONDING SIGN STARTS: for paired captures (as in `KeyPair`), the two sign starts
    had the same number of earlier accepted sign commands. -/
def SignPair (x : TIn dom) (W : SeqW) (D : SeqD) (i1 : KIn dom) (x1 : Nat → LInV) (D1 D2 : Nat) : Prop :=
  ∀ t1 t2 s0 d s0' d', t1 < D1 → t2 < D2 →
    Sparkle.IP.PQC.Proof.LayerKRead.lCap (LR x1 t1) = true →
    Sparkle.IP.PQC.Proof.LayerKRead.lCap (lState (lI0 x) t2) = true →
    Sparkle.IP.PQC.Proof.LayerChain.lncap x1 t1 = Sparkle.IP.PQC.Proof.LayerChain.lncap (lInAt (lI0 x)) t2 →
    Sparkle.IP.PQC.Proof.LayerChain.lKAddr (LR x1 t1) = Sparkle.IP.PQC.Proof.LayerChain.lKAddr (lState (lI0 x) t2) →
    TopKey x t2 s0 d → GKey W (kInAt i1) t1 s0' d' → nsign W D s0' = nsign (topW x) (topD x) s0

/-- `KeyPair` FROM THE ACCEPTED COMMAND HISTORY: if the dedicated configuration (`SeqOK`, `SeqDOK`, keygen `i1` on its
    own sponge, layer `x1` with `LInv2`) and the top accepted prefix-compatible histories up to `D1` / `D2`, and the
    paired captures belong to corresponding sign starts (`SignPair`), then `KeyPair` holds: the same number of keygen
    port `done`s before the two sign starts and `KCmdPre` up to them. -/
theorem keypair_of_hist (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S)
    (i1 : KIn dom) (S' : Svc dom) (hS' : S'.OK) (hO' : SvcOrdered S') (hW' : KDedWired (kInAt i1) S') (hF : S'.F = F)
    (W : SeqW) (D : SeqD) (x1 : Nat → LInV) (hW : SeqOK W (kInAt i1) x1) (hD : SeqDOK W D (kInAt i1))
    (hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t)) (D1 D2 : Nat)
    (hp : HistPre W D (topW x) (topD x) D1 D2) (hsp : SignPair x W D i1 x1 D1 D2) :
    KeyPair x W i1 x1 D1 D2 := by
  intro t1 t2 s0 d s0' d' h1 h2 c1 c2 hn ha htk hk'
  obtain ⟨hkg, -, hpo, -⟩ := seq_units x
  have ok2 := Sparkle.IP.PQC.Proof.TopKeygenChain.top_keygen_runOK_of x busy F hS hO (kI0 x) hkg hpo
  have ok1 : KRunOK (kInAt i1) F := hF ▸ k_ded_runOK (kInAt i1) S' hS' hO' hW'
  have hq1 : ∀ t, kReq (KR (kInAt i1) t) = false → (kInAt i1 t).dn = false := fun t h => (ok1.quiet t h).2
  have hq2 := Sparkle.IP.PQC.Proof.TopSeqInv.top_kq x busy F hS hO
  have hs1 : s0' < D1 := by have := hk'.2.1; omega
  have hs2 : s0 < D2 := by have := htk.1.2.1; omega
  have hok1 : W.cSOk s0' = true := hk'.2.2.2.1
  have hok2 : (topW x).cSOk s0 = true := htk.1.2.2.2.1
  have hn' := hsp t1 t2 s0 d s0' d' h1 h2 c1 c2 hn ha htk hk'
  refine ⟨kndone_at_sign F ok1 ok2 hW hD hl1 (top_seqOK x) (top_seqDOK x) (top_linv2 x) D1 D2 hp s0' s0 hs1 hs2
    hok1 hok2 hn', ?_⟩
  exact kcmdpre_mono _ _ D1 D2 s0' s0 (by omega) (by omega)
    (kcmdpre_of_hist hW hD hq1 hl1 (top_seqOK x) (top_seqDOK x) hq2 (top_linv2 x) D1 D2 hp)

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain in
/-- THE TOP'S HT LAYER vs THE DEDICATED CONFIGURATION, keygen side from the accepted command history:
    `top_layer_chain_ded` with `KeyPair` replaced by `HistPre` + `SignPair` (+ the data wiring `SeqDOK`). -/
theorem top_layer_chain_hist (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      ∀ (W : SeqW) (D : SeqD), SeqOK W (kInAt i1) x1 → SeqDOK W D (kInAt i1) →
      ∀ d1 d2, LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1) →
      lDn (x1 d1) = true → lDn (lInAt (lI0 x) d2) = true → lnd x1 d1 = lnd (lInAt (lI0 x)) d2 →
      HistPre W D (topW x) (topD x) d1 d2 → SignPair x W D i1 x1 d1 d2 →
        LSim (R x1 (d1 + 1)) (lState (lI0 x) (d2 + 1)) ∧ tagOf (x1 d1) = tagOf (lInAt (lI0 x) d2) ∧
        lobs x1 (d1 + 1) = lobs (lInAt (lI0 x)) (d2 + 1) ∧ lncap x1 (d1 + 1) = lncap (lInAt (lI0 x)) (d2 + 1) := by
  intro x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D hW hD d1 d2 hext hd1 hd2 hn
    hp hsp
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  exact Sparkle.IP.PQC.Proof.DedKeys.top_layer_chain_ded x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl
    fE fG fK fN i1 S' hS' hO' hW' hF W hW d1 d2 hext hd1 hd2 hn
    (keypair_of_hist x busy F hS hO i1 S' hS' hO' hW' hF W D x1 hW hD hl1 d1 d2 hp hsp)

open Sparkle.IP.PQC.Proof.LayerChain Sparkle.IP.PQC.Proof.LayerSim Sparkle.IP.PQC.Proof.TopLayerChain
  Sparkle.IP.PQC.Proof.LayerResult Sparkle.IP.PQC.Proof.LayerSplit in
/-- THE TOP'S HT LAYER RESULT vs THE DEDICATED CONFIGURATION (as `top_layer_chain_hist`, for `top_layer_result_ded`). -/
theorem top_layer_result_hist (x : TIn dom) (busy : Nat → Bool)
    (F : BitVec 8 → BitVec 16 → List (BitVec 8 × Bool) → List (BitVec 8))
    (hS : (tArb (tInt x) busy F).S.OK) (hO : SvcOrdered (tArb (tInt x) busy F).S) :
    ∀ (x1 : Nat → LInV) (SE SG SK SN : Svc dom), SE.OK → SG.OK → SK.OK → SN.OK →
      SvcOrdered SE → SvcOrdered SG → SvcOrdered SK → SvcOrdered SN → LDedWired x1 SE SG SK SN →
      SE.F = F → SG.F = F → SK.F = F → SN.F = F →
      ∀ (i1 : KIn dom) (S' : Svc dom), S'.OK → SvcOrdered S' → KDedWired (kInAt i1) S' → S'.F = F →
      ∀ (W : SeqW) (D : SeqD), SeqOK W (kInAt i1) x1 → SeqDOK W D (kInAt i1) →
      ∀ d1 d2 e1, LCmdPre x1 (lInAt (lI0 x)) (d1 + 1) (d2 + 1) →
      lDn (x1 d1) = true → lDn (lInAt (lI0 x) d2) = true → lnd x1 d1 = lnd (lInAt (lI0 x)) d2 →
      d1 < e1 → lr_stR (R x1 e1) = 0#5 → (∀ u, d1 < u → u < e1 → lr_stR (R x1 u) ≠ 0#5) →
      (∀ u, d1 < u → u < e1 → lDn (x1 u) = false) →
      HistPre W D (topW x) (topD x) e1 (d2 + (e1 - d1)) → SignPair x W D i1 x1 e1 (d2 + (e1 - d1)) →
        d1 + 1 < e1 ∧ LSim (R x1 e1) (lState (lI0 x) (d2 + (e1 - d1))) ∧
        lOutR (R x1 e1) = lOutR (lState (lI0 x) (d2 + (e1 - d1))) ∧
        lr_stR (lState (lI0 x) (d2 + (e1 - d1))) = 0#5 ∧
        (∀ u, d2 < u → u < d2 + (e1 - d1) → lr_stR (lState (lI0 x) u) ≠ 0#5 ∧ lDn (lInAt (lI0 x) u) = false) := by
  intro x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl fE fG fK fN i1 S' hS' hO' hW' hF W D hW hD d1 d2 e1 hext hd1 hd2
    hn hde hidle hfirst hlast hp hsp
  have hok := l_ded_runOK x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl (fG.trans fE.symm) (fK.trans fE.symm)
    (fN.trans fE.symm)
  have hl1 : ∀ t, Sparkle.IP.PQC.Proof.LayerHold.LInv2 (LR x1 t) := fun t => (run_inv x1 SE.F hok t).2
  exact Sparkle.IP.PQC.Proof.DedKeys.top_layer_result_ded x busy F hS hO x1 SE SG SK SN hE hG hK hN oE oG oK oN hWl
    fE fG fK fN i1 S' hS' hO' hW' hF W hW d1 d2 e1 hext hd1 hd2 hn hde hidle hfirst hlast
    (keypair_of_hist x busy F hS hO i1 S' hS' hO' hW' hF W D x1 hW hD hl1 e1 (d2 + (e1 - d1)) hp hsp)

end Top

end Sparkle.IP.PQC.Proof.CmdHist

#print axioms Sparkle.IP.PQC.Proof.CmdHist.kh_eq
#print axioms Sparkle.IP.PQC.Proof.CmdHist.kcmdpre_of_hist
#print axioms Sparkle.IP.PQC.Proof.CmdHist.hist_eq_at_sign
#print axioms Sparkle.IP.PQC.Proof.CmdHist.kcmds_at_sign
#print axioms Sparkle.IP.PQC.Proof.CmdHist.kndone_at_sign
#print axioms Sparkle.IP.PQC.Proof.CmdHist.top_seqDOK
#print axioms Sparkle.IP.PQC.Proof.CmdHist.keypair_of_hist
#print axioms Sparkle.IP.PQC.Proof.CmdHist.top_layer_chain_hist
#print axioms Sparkle.IP.PQC.Proof.CmdHist.top_layer_result_hist
