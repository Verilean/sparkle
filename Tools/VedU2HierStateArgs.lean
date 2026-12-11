/-
  H2d: the facts and tactic lines the hierarchical checker's proof script uses for the ARGUMENTS of a child
  call that reads the parent's REGISTER STATE (`Tools/VedU2HierRegEntry.lean`).

  The open parent's `#verify_elab_deep` exports the state of its top loop (`_deep_state`) and of every
  nested loop (`_deep_state_n<j>`, `Tools/DeepNestedState.lean`).  An argument that IS one register (a direct
  slot) is tied to that register's reader by the pack of the state theorem that holds it; an argument that is a
  derived net over register state reads the loop inside a term, so the state theorems rewrite the loop to its
  pack and each reader equals the IR register (`hRd`).  The text produced here is what `scriptText` splices in.
-/
import Lean
import Sparkle.IR.AST

namespace Tools.VedU2HierStateArgs

/-- What the script knows about the open parent's exported facts. -/
structure DeepInfo where
  /-- widths of the open circuit's register slots -/
  regWs : List Nat
  /-- number of inputs of the open circuit (data inputs, then one per child call) -/
  nIn : Nat
  /-- the parent's register output names, slot order -/
  pm : List String
  /-- H2c-state: the register slots the exported loop-state theorem's pack holds, in pack order (the top loop's
  block of the flat register list; a nested circuit's registers are not in it) -/
  block : List Nat := []
  /-- H2d: the exported state theorems of the NESTED loops (script spelling, register slots in pack order) -/
  nested : List (String × List Nat) := []
  /-- H2d: the copies of a nested circuit's registers (slot, the slot it is equal to) and the equation's name -/
  dups : List (Nat × Nat × String) := []
  /-- the open parent, as the script spells it -/
  openUser : String := ""
  /-- VED compose: the checked arrangement, the module's widths, and the option `ved.compose.step` -/
  b0 : List Sparkle.IR.AST.Stmt := []
  wd : String → Nat := fun _ => 0
  compose : Bool := false
  /-- option `ved.compose.multiOut`: the statement is `U2HRStmtK`, the shape `HierShapeK` -/
  multiOut : Bool := false
  /-- VED compose connect: the option `ved.compose.connect` (Tools/VedComposeConnect.lean) -/
  connect : Bool := false
  /-- measurement only (`VED_COMPOSE_NOSHARE`): do not share the bundle-slice prefix walk -/
  noShare : Bool := false
  /-- measurement only (`VED_COMPOSE_NOHOIST`): keep the instance-independent prelude in every instance's block -/
  noHoist : Bool := false
  /-- measurement only (`VED_COMPOSE_NODK`): the shape facts by `decide`, not `decide +kernel` -/
  noKernelDecide : Bool := false
  /-- measurement only (`VED_COMPOSE_NOOKONCE`): `hord` re-evaluates `OrderOkHS` instead of using `hOK` -/
  noOkOnce : Bool := false
  /-- measurement only (`VED_COMPOSE_NOFAST`): `hOK` by the kernel evaluation of `OrderOkHS` itself, not of `OrderOkFast` (+ soundness) -/
  noFastOrder : Bool := false
  /-- measurement only (`VED_COMPOSE_NOFASTW`): the `WidthStmt` fact by the kernel evaluation of the statement itself, not of `widthFast` (+ soundness) -/
  noFastWidth : Bool := false
  /-- measurement only (`VED_COMPOSE_NOFASTWR`): `WOKb` / `RegsOk` by the list-scanning `Bool`s, not the map-based ones -/
  noFastWR : Bool := false
  /-- option `ved.compose.multiCircuit`: the normalised register / port comparison (`RegsOkNF`) -/
  normN : Bool := false
  /-- VED compose: the indices of the body that give the arrangement (`Tools.VedCompose.permBy`) -/
  perm : List Nat := []

/-- The spellings the lines use. -/
structure Sp where
  /-- the top state theorem -/
  state : String
  /-- the deep circuit and its slot names -/
  deep : String
  nm : String
  /-- the IR state recurrence and the inputs' join, as the script spells them -/
  irS : String
  inpU : String
  /-- the arguments the state theorems are applied to -/
  sigsAll : String
  /-- `rd<slot>`'s name, given the slot -/
  rd : Nat → String
  /-- H3-open: the loop knot of the declaration (`<knot> <binder signals>`, applied to `t` below): the declaration's own
  loop is the open parent's loop at the oracle along it, so the top state theorem is read through it -/
  knot : Option String := none

/-- The top state theorem at `t`, as a fact about the loop the declaration's term holds (H3-open: through the knot). -/
def topState (sp : Sp) : String :=
  match sp.knot with
  | some k => s!"(({k} t).trans ({sp.state} {sp.sigsAll} t))"
  | none => s!"{sp.state} {sp.sigsAll} t"

/-- The state theorems, the readers' equalities with the IR registers and the copies' equalities, as script lines;
and the names of the facts the per-port simps use. -/
def stateFacts (sp : Sp) (di : DeepInfo) : Array String × List String × List String := Id.run do
  let mut X : Array String := #[]
  let mut stFacts : List String := ["hstA"]
  X := X.push s!"  have hstA := {topState sp}"
  let nestedSlots := di.nested.flatMap (·.2)
  for (nm, _) in di.nested, jj in List.range di.nested.length do
    X := X.push s!"  have hstN{jj} := {nm} {sp.sigsAll} t"
    stFacts := stFacts ++ [s!"hstN{jj}"]
  let rdSlots := (di.block ++ nestedSlots ++ di.dups.map (·.1)).eraseDups
  for slot in rdSlots do
    X := X.push s!"  have hRd{slot} : ({sp.rd slot} {sp.sigsAll} t).toNat = {sp.irS} ins t ({slot} : Fin {di.regWs.length}) := by"
    X := X.push s!"    unfold {sp.irS} {sp.inpU}"
    X := X.push s!"    refine Eq.trans ?_ (Cdo.irState_eq {sp.deep} {sp.nm} hinj _ _ _).symm"
    X := X.push s!"    rfl"
    if di.block.contains slot || nestedSlots.contains slot then stFacts := stFacts ++ [s!"hRd{slot}"]
  -- H2e: the loops as values.  A state theorem reads the registers through `rd<slot> <sigsAll> t`, whose arguments
  -- contain the loop again; the loop is rewritten to `BitVec.ofNat w (irS …)` instead, by definitional matching
  -- (`ved_rw_loops`), so that nothing of the declaration's term remains in the goal
  for slot in rdSlots do
    X := X.push s!"  have hrdE{slot} : {sp.rd slot} {sp.sigsAll} t = BitVec.ofNat {di.regWs[slot]!} ({sp.irS} ins t ({slot} : Fin {di.regWs.length})) := by"
    X := X.push s!"    apply BitVec.eq_of_toNat_eq"
    X := X.push s!"    rw [hRd{slot}, BitVec.toNat_ofNat]"
    X := X.push s!"    exact (Nat.mod_eq_of_lt hlS{slot}).symm"
  let loopSlots : List (String × List Nat) := ("hstA", di.block) :: (di.nested.zipIdx.map fun ((_, b), jj) => (s!"hstN{jj}", b))
  let mut loopFacts : List String := []
  for (h, slots) in loopSlots do
    X := X.push s!"  have hL{h} := {h}"
    unless slots.isEmpty do
      X := X.push s!"  rw [{", ".intercalate (slots.map fun sl => s!"hrdE{sl}")}] at hL{h}"
    loopFacts := loopFacts ++ [s!"hL{h}"]
  for (slot, c, dn) in di.dups do
    X := X.push s!"  have hSm{slot} : {sp.irS} ins t ({slot} : Fin {di.regWs.length}) = {sp.irS} ins t ({c} : Fin {di.regWs.length}) := by"
    X := X.push s!"    rw [← hRd{slot}, ← hRd{c}, {dn} {sp.sigsAll} t]"
    stFacts := stFacts ++ [s!"hSm{slot}"]
  return (X, stFacts, loopFacts)

/-- The fact `hAl<bn>` for an argument `ad` that IS the register `slot`: the argument signal is the register's
Signal-level state, read from the pack of the state theorem that holds the register (the top loop's, a nested
loop's, or through the equality of a nested circuit's copy). -/
def slotLines (sp : Sp) (di : DeepInfo) (bn ad : String) (slot : Nat) : Array String := Id.run do
  let mut X : Array String := #[]
  let dupT := di.dups.find? (·.1 == slot)
  let slot0 := match dupT with | some (_, c, _) => c | none => slot
  let (stName, pos) := if di.block.contains slot0 then (sp.state, di.block.idxOf slot0) else
    match di.nested.find? (·.2.contains slot0) with
    | some (nm, b) => (nm, b.idxOf slot0)
    | none => (sp.state, (di.block.idxOf? slot0).getD slot0)
  let sel := (List.range pos).foldl (fun s _ => s ++ ".2") "x" ++ ".1"
  if !di.block.contains slot0 && (di.nested.find? (·.2.contains slot0)).isNone then
    X := X.push s!"  fail \"H2D: register slot {slot} is in no exported state block (top {di.block}, nested {di.nested}, copies {di.dups})\""
  let dupRw := match dupT with | some (_, _, dn) => s!"rw [{dn} {sp.sigsAll} t]; " | none => ""
  X := X.push s!"  have hAl{bn} : (({ad} ins).val t).toNat = {sp.irS} ins t ({slot} : Fin {di.regWs.length}) := by"
  X := X.push s!"    have hst := {if stName == sp.state then topState sp else s!"{stName} {sp.sigsAll} t"}"
  X := X.push s!"    have h1 : ({ad} ins).val t = {sp.rd slot} {sp.sigsAll} t := by {dupRw}ved_kernel_exact (congrArg (fun x => {sel}) hst)"
  X := X.push s!"    unfold {sp.irS} {sp.inpU}"
  X := X.push s!"    refine Eq.trans ?_ (Cdo.irState_eq {sp.deep} {sp.nm} hinj _ _ _).symm"
  X := X.push s!"    rw [h1]"
  X := X.push s!"    rfl"
  return X

/-- The lemmas that read a signal term pointwise (`(a op b).val t = a.val t op b.val t`, all `rfl`). -/
def pointwiseL : String :=
  "sigval_append, ved_sigval_append, Tools.VedU1Lemmas.add_val, Tools.VedU1Lemmas.and_val, Tools.VedU1Lemmas.or_val, Tools.VedU1Lemmas.xor_val, Tools.VedU1Lemmas.sub_val, Tools.VedU1Lemmas.mux_val, Tools.VedU1Lemmas.compl_val, Sparkle.Core.Signal.Signal.map"

/-- The tactic lines closing the goal of one argument of a stateful call (`fj`: the call's stream definition,
`netSimpL`: the net simp set, `fs`: the facts in scope, `stU`: the state facts when the argument is not one of the
register slots). -/
def portLines (di : DeepInfo) (dbg : Bool) (bn : String) (isSlot : Bool) (ad fj netSimpL : String) (fs : List String)
    (stU : List String) (lps : List String := []) : Array String := Id.run do
  let mut X : Array String := #[]
  let obs := "Tools.VedU1Contract.PTy.obs"
  let adU := if isSlot then "" else s!"{ad}, "
  let facts := ", ".intercalate fs
  -- VED compose connect: the unfolding simps run at the loop copies only (`hL..`: what `ved_rw_loops` reads), not at the state
  -- theorems and all `n` register readers `hRd<slot>` (one simp per hypothesis: observed ~1.4 s each at 34 registers, 25 inputs)
  let stU' := if di.connect then [] else stU
  unless stU.isEmpty do
    -- the state theorem speaks of `Signal.loop (loopFOf ..)` and of the arguments `PTy.sig ins ..`; the
    -- declaration's term has the loop unfolded and the signals unfolded: bring the facts to the same form
    for h in stU.filter (·.startsWith "hst") do
      X := X.push s!"    try unfold loopFOf at {h}"
    X := X.push s!"    try simp (config := \{ maxSteps := 2000000 }) [loopFOf, {adU}{obs}, {netSimpL}] at {" ".intercalate (stU' ++ lps)}"
    if dbg then X := X.push s!"    all_goals ved_eprint_state \"stU-simp {bn}\""
  if stU.isEmpty then
    X := X.push s!"    simp [{fj}, {adU}{obs}, {netSimpL}, hin, {facts}]"
  else
    -- the argument's terms keep a nested circuit folded, the state theorems have it unfolded
    X := X.push s!"    simp (config := \{ maxSteps := 2000000 }) [{fj}, {adU}{obs}, {netSimpL}, hin, {facts}]"
    if dbg then X := X.push s!"    trace \"H2D-PORT {bn} after first simp\""
    if dbg then X := X.push s!"    all_goals (ved_eprint_state \"A-first {bn}\")"
    X := X.push s!"    all_goals ved_unfold_helpers {di.openUser}"
    if dbg then X := X.push s!"    trace \"H2D-PORT {bn} after helpers\""
    if dbg then X := X.push s!"    all_goals (ved_eprint_state \"B-helpers {bn}\")"
    -- a concatenation of signals (`onesAdd16Sig`, unfolded above) is read pointwise.  The full simp set does not apply
    -- `sigval_append` to it (it unfolds `Signal.pure` to a term that is not type correct at instance transparency
    -- first), `simp only` does; the facts get the same pass so that both sides keep one normal form
    X := X.push s!"    all_goals (try simp only [{pointwiseL}] at {" ".intercalate (stU' ++ lps)} ⊢)"
    -- the loops of the declaration's term, whatever their syntactic form, become the register values; `{ val := f }.val t`
    -- is reduced first, so that the loop sits at the goal's time and not under a binder
    unless lps.isEmpty do X := X.push s!"    all_goals (try dsimp only)"
    unless lps.isEmpty do X := X.push s!"    all_goals (try ved_rw_loops {" ".intercalate lps})"
    if dbg then X := X.push s!"    all_goals (ved_eprint_state \"B2-loops {bn}\")"
    -- `toNat` through the concatenations (`ved_toNat_append`: the core lemma needs the width `m + n`, the term has the
    -- literal) and the slices
    X := X.push s!"    all_goals (try simp (config := \{ maxSteps := 2000000 }) [apply_ite BitVec.toNat, BitVec.extractLsb'_toNat, ved_toNat_append, ved_sigval_append, {netSimpL}, hin, {facts}])"
    if dbg then X := X.push s!"    all_goals ved_eprint_state \"D-final {bn}\""
  return X

end Tools.VedU2HierStateArgs
