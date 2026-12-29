import Sparkle
import IP.BitNet.SDRAM.Params
import IP.BitNet.SDRAM.Model

/-!
  Simulation driver of the generation top (`IP/BitNet/Seq/GenTop.lean`): JIT-simulated sequencer + weight binding + SDRAM
  controller, wired to the behavioural SDRAM model (`IP/BitNet/SDRAM/Model.lean`), one clock per loop iteration.  Shared by the
  CI test (`GenerateTest.lean`, seeded synthetic configuration) and the local real-configuration run (`GenerateReal.lean`).

  The top's outputs are read by port name (`GenObs`, one field per output port `<unit>_<field>`; see `GenTop.lean`), not by bit offset.
-/

open Sparkle.IP.BitNet.SDRAM

namespace Tests.BitNet.Gen

/-- One trace segment: a run of trace records of equal (token, layer, tag); count, hash and (for the full tags) the values. -/
structure Seg where
  tok : Nat
  layer : Nat
  tag : Nat
  count : Nat
  hash : Nat
  full : Array (Int × Int)
  deriving BEq, Repr, Inhabited

def hashStep (h idx : Nat) (v : Int) : Nat :=
  (h * 1000003 + idx * 4294967296 + (v % 4294967296).toNat + 1) % (2 ^ 61 - 1)

def fld (n lo w : Nat) : Nat := (n >>> lo) % 2 ^ w

/-- The inputs of one clock cycle of the generation top, by port name. -/
structure GenIn where
  startTok : Bool
  tokIn : Nat
  selfFeed : Bool
  seqReset : Bool
  dbgFault : Nat
  dqIn : Nat

/-- The outputs the drivers and tests read, one field per output port of the generation top (field = port name `<unit>_<field>`; flags are 0 / 1). -/
structure GenObs where
  seq_reqValid : Nat := 0
  seq_wReady : Nat := 0
  seq_trV : Nat := 0
  seq_trLayer : Nat := 0
  seq_trTag : Nat := 0
  seq_trIdx : Nat := 0
  seq_trVal : Nat := 0
  seq_tokV : Nat := 0
  seq_tokOut : Nat := 0
  seq_busy : Nat := 0
  seq_pc : Nat := 0
  seq_layer : Nat := 0
  seq_kvReqValid : Nat := 0
  seq_kvReqWrite : Nat := 0
  seq_kvAddr : Nat := 0
  seq_kvLen : Nat := 0
  seq_kvRReady : Nat := 0
  seq_kvWValid : Nat := 0
  seq_kvStatus : Nat := 0
  sdram_cmd : Nat := 0
  sdram_ba : Nat := 0
  sdram_addr : Nat := 0
  sdram_dqOe : Nat := 0
  sdram_dqOut : Nat := 0
  sdram_initDone : Nat := 0
  sdram_wReady : Nat := 0
  sdram_sValid : Nat := 0
  sdram_done : Nat := 0
  sdram_reqReady : Nat := 0
  bind_status : Nat := 0
  bind_wValid : Nat := 0
  bind_idle : Nat := 0
  kvArb_ack : Nat := 0
  kvArb_driveReq : Nat := 0
  kvArb_owns : Nat := 0
  kvArb_status : Nat := 0
  deriving Inhabited

/-- The named output ports of a JIT simulation of the generation top as a `GenObs` (a macro: every simulated top has its own `SimOutput` type with the same port names). -/
macro "genObs! " o:term:max : term =>
  `(({ seq_reqValid := ($o).seq_reqValid.toNat,
       seq_wReady := ($o).seq_wReady.toNat,
       seq_trV := ($o).seq_trV.toNat,
       seq_trLayer := ($o).seq_trLayer.toNat,
       seq_trTag := ($o).seq_trTag.toNat,
       seq_trIdx := ($o).seq_trIdx.toNat,
       seq_trVal := ($o).seq_trVal.toNat,
       seq_tokV := ($o).seq_tokV.toNat,
       seq_tokOut := ($o).seq_tokOut.toNat,
       seq_busy := ($o).seq_busy.toNat,
       seq_pc := ($o).seq_pc.toNat,
       seq_layer := ($o).seq_layer.toNat,
       seq_kvReqValid := ($o).seq_kvReqValid.toNat,
       seq_kvReqWrite := ($o).seq_kvReqWrite.toNat,
       seq_kvAddr := ($o).seq_kvAddr.toNat,
       seq_kvLen := ($o).seq_kvLen.toNat,
       seq_kvRReady := ($o).seq_kvRReady.toNat,
       seq_kvWValid := ($o).seq_kvWValid.toNat,
       seq_kvStatus := ($o).seq_kvStatus.toNat,
       sdram_cmd := ($o).sdram_cmd.toNat,
       sdram_ba := ($o).sdram_ba.toNat,
       sdram_addr := ($o).sdram_addr.toNat,
       sdram_dqOe := ($o).sdram_dqOe.toNat,
       sdram_dqOut := ($o).sdram_dqOut.toNat,
       sdram_initDone := ($o).sdram_initDone.toNat,
       sdram_wReady := ($o).sdram_wReady.toNat,
       sdram_sValid := ($o).sdram_sValid.toNat,
       sdram_done := ($o).sdram_done.toNat,
       sdram_reqReady := ($o).sdram_reqReady.toNat,
       bind_status := ($o).bind_status.toNat,
       bind_wValid := ($o).bind_wValid.toNat,
       bind_idle := ($o).bind_idle.toNat,
       kvArb_ack := ($o).kvArb_ack.toNat,
       kvArb_driveReq := ($o).kvArb_driveReq.toNat,
       kvArb_owns := ($o).kvArb_owns.toNat,
       kvArb_status := ($o).kvArb_status.toNat } : GenObs))

/-- Drive one clock cycle of a simulated generation top (a macro, same reason): the `GenIn` fields go to the input ports of the same name. -/
macro "genStep! " sim:term:max i:term:max ty:term:max : term =>
  `(do
      Sparkle.Core.Sim.Sim.step $sim
        ({ _gen_startTok := (if ($i).startTok then 1#1 else 0#1), _gen_tokIn := BitVec.ofNat 16 ($i).tokIn,
           _gen_selfFeed := (if ($i).selfFeed then 1#1 else 0#1), _gen_seqReset := (if ($i).seqReset then 1#1 else 0#1),
           _gen_dbgFault := BitVec.ofNat 3 ($i).dbgFault, _gen_dqIn := BitVec.ofNat 32 ($i).dqIn } : $ty)
      let o ← Sparkle.Core.Sim.Sim.read $sim
      return genObs! o)

/-- A top under simulation: one call = one clock cycle. -/
structure GenDut where
  step : GenIn → IO GenObs
  destroy : IO Unit

structure Opts where
  nSteps : Nat
  prompt : Array Nat
  fullTags : List Nat := [23, 25, 26]
  /-- keep only these tags in the compared trace (empty = all) -/
  keepTags : List Nat := []
  fault : Nat := 0
  maxCycles : Nat := 4000000
  /-- cycles after the controller's `initDone` before the first token starts -/
  settle : Nat := 8
  /-- print a progress line per token -/
  verbose : Bool := false
  /-- called when token `i` (0-based) has been produced, with the SDRAM model (test hook: corrupt memory) -/
  afterToken : Nat → Model → IO Unit := fun _ _ => pure ()
  /-- KV positions of the build and vocabulary size: REQUIRED (0 = unset, rejected by `Opts.check`) -/
  maxPos : Nat := 0
  vocab : Nat := 0
  /-- idle cycles observed after the last token (no new start): the legitimate remaining transfers finish, anything else is recorded -/
  drain : Nat := 2000

/-- The one entry check of every run (CLI, serve, tests): valid step count (1 .. KV positions), non-empty prompt of at most the KV
    positions (a test may run fewer steps than the prompt is long and compare the prefix), every token inside the vocabulary (and the 16-bit token port).  Checked BEFORE any value is truncated to the hardware widths. -/
def Opts.checkBase (o : Opts) : Option String :=
  if o.maxPos == 0 || o.vocab == 0 then some "limits (KV positions, vocabulary) not set"
  else if o.vocab > 65536 then some s!"vocabulary {o.vocab} does not fit the 16-bit token port"
  else if o.nSteps == 0 then some "zero steps"
  else if o.nSteps > o.maxPos then some s!"{o.nSteps} steps exceed the {o.maxPos} KV positions"
  else if o.prompt.isEmpty then some "empty prompt"
  else if o.prompt.size > o.maxPos then some s!"prompt of {o.prompt.size} tokens exceeds the {o.maxPos} KV positions"
  else match o.prompt.find? (· ≥ o.vocab) with
    | some t => some s!"prompt token {t} outside the vocabulary ({o.vocab})"
    | none => none

/-- Check for a request that must GENERATE (serve): additionally the prompt has to fit in the steps with at least one generated token. -/
def Opts.check (o : Opts) : Option String :=
  match o.checkBase with
  | some e => some e
  | none => if o.prompt.size > o.nSteps then some s!"prompt of {o.prompt.size} tokens leaves no generated token in {o.nSteps} steps" else none

structure Run where
  segs : Array Seg := #[]
  toks : Array Nat := #[]
  tokCycles : Array Nat := #[]
  /-- sequencer-side consumed words (a word is consumed when the binding offers it and the sequencer is ready) -/
  words : Nat := 0
  bindViol : Nat := 0
  sdViols : Array (Nat × Viol) := #[]
  done : Bool := false
  timedOut : Bool := false
  cycles : Nat := 0
  initDone : Nat := 0
  nAct : Nat := 0
  nPre : Nat := 0
  nRef : Nat := 0
  nRd : Nat := 0
  /-- refresh commands after power-up that have a READ command within 80 cycles before and after (refresh between read bursts) -/
  refBetweenReads : Nat := 0
  refAfterInit : Nat := 0
  maxRefGap : Nat := 0
  requests : Nat := 0
  logitHash : Array Nat := #[]
  /-- KV port: requests accepted (all / writes), words pushed to the write FIFO, words read, OR of the sequencer's and the arbiter's status bits -/
  kvReqs : Nat := 0
  kvWrReqs : Nat := 0
  kvWrWords : Nat := 0
  kvRdWords : Nat := 0
  kvStat : Nat := 0
  arbStat : Nat := 0
  /-- the outputs of the last simulated cycle (for stall diagnosis) -/
  lastOut : GenObs := {}
  /-- observed after the last token (drain period): extra token pulses, extra trace records, new requests -/
  extraTok : Nat := 0
  extraTrace : Nat := 0
  extraReq : Nat := 0
  drained : Nat := 0

/-- Smallest drain period (idle cycles after the last token) that counts as "drain observed". -/
def minDrain : Nat := 1000

/-- THE clean-run predicate (tests' acceptance, `--serve` of both drivers): the run finished all steps without timeout, no SDRAM
    or binding violation, nothing after the last token (no extra token / trace record / request), and the drain period was observed.
    (The request domain is checked before the run by `Opts.check` / `Opts.checkBase`.) -/
def Run.clean (r : Run) : Bool :=
  r.done && !r.timedOut && r.sdViols.isEmpty && r.bindViol == 0
  && r.extraTok == 0 && r.extraTrace == 0 && r.extraReq == 0 && minDrain ≤ r.drained

/-- Failure text of a run that is not clean (lists every failure counter). -/
def Run.unclean (r : Run) : String :=
  s!"simulation did not complete cleanly: done={r.done} timedOut={r.timedOut} sdram violations={r.sdViols.size} binding violations={r.bindViol} extra tokens/trace/requests after the last token={r.extraTok}/{r.extraTrace}/{r.extraReq} drain cycles={r.drained}"

def refStats (cmds : Array (Nat × Nat)) : Nat × Nat × Nat := Id.run do
  -- (refreshes after the mode register set, those between reads, largest gap between consecutive refreshes)
  let mrs := (cmds.findIdx? (·.2 == 0)).getD cmds.size
  let mut n := 0
  let mut between := 0
  let mut prev : Option Nat := none
  let mut gap := 0
  for i in [mrs:cmds.size] do
    let (c, k) := cmds[i]!
    if k == 1 then
      n := n + 1
      if let some p := prev then gap := max gap (c - p)
      prev := some c
      let before := (List.range 40).any fun j => i > j && (let (c2, k2) := cmds[i - 1 - j]!; k2 == 5 && c - c2 ≤ 80) && i - 1 - j ≥ mrs
      let after := (List.range 40).any fun j => i + 1 + j < cmds.size && (let (c2, k2) := cmds[i + 1 + j]!; k2 == 5 && c2 - c ≤ 80)
      if before && after then between := between + 1
  return (n, between, gap)

def runGen (dut : GenDut) (m : Model) (o : Opts) : IO Run := do
  if let some e := o.checkBase then throw (IO.userError s!"invalid run request: {e}")
  let mut r : Run := {}
  let mut cur : Option Seg := none
  let mut running := false
  let mut stepIdx := 0
  let mut nextStart := 0
  let mut startCyc := 0
  let mut t := 0
  let mut sawInit := false
  let mut prevReq := false
  let mut tokCount := 0
  let mut drainLeft := o.drain
  while stepIdx < o.nSteps || drainLeft > 0 do
    if t > o.maxCycles then
      r := { r with timedOut := true }
      break
    let draining := stepIdx ≥ o.nSteps
    if draining then
      drainLeft := drainLeft - 1
      r := { r with drained := r.drained + 1 }
    let startNow := sawInit && !running && !draining && t ≥ nextStart
    let tokIn := if stepIdx < o.prompt.size then o.prompt[stepIdx]! else 0
    let dqv := (← m.dq).toNat
    let out ← dut.step { startTok := startNow, tokIn, selfFeed := stepIdx ≥ o.prompt.size, seqReset := t == 0, dbgFault := o.fault, dqIn := dqv }
    -- SDRAM pins
    m.step { cmd := out.sdram_cmd, ba := out.sdram_ba, addr := out.sdram_addr, oe := out.sdram_dqOe == 1, dq := out.sdram_dqOut }
    if out.sdram_initDone == 1 && !sawInit then
      sawInit := true
      r := { r with initDone := t }
      nextStart := t + o.settle
    -- weight binding
    r := { r with bindViol := r.bindViol ||| out.bind_status }
    if out.bind_wValid == 1 && out.seq_wReady == 1 then r := { r with words := r.words + 1 }
    -- KV port (sequencer) and arbiter
    if out.kvArb_ack == 1 then
      r := { r with kvReqs := r.kvReqs + 1, kvWrReqs := r.kvWrReqs + (if out.seq_kvReqWrite == 1 then 1 else 0) }
    if out.seq_kvWValid == 1 && out.sdram_wReady == 1 then r := { r with kvWrWords := r.kvWrWords + 1 }
    if out.seq_kvRReady == 1 && out.sdram_sValid == 1 && out.kvArb_owns == 1 then r := { r with kvRdWords := r.kvRdWords + 1 }
    r := { r with kvStat := r.kvStat ||| out.seq_kvStatus, arbStat := r.arbStat ||| out.kvArb_status }
    let rq := out.seq_reqValid == 1
    if rq && !prevReq then
      r := { r with requests := r.requests + 1 }
      if draining then r := { r with extraReq := r.extraReq + 1 }
    prevReq := rq
    -- trace tap
    if out.seq_trV == 1 && draining then r := { r with extraTrace := r.extraTrace + 1 }
    else if out.seq_trV == 1 then
      let layer := out.seq_trLayer
      let tag := out.seq_trTag
      let idx := out.seq_trIdx
      let v : Int := let u := out.seq_trVal; if u ≥ 2 ^ 31 then (u : Int) - 2 ^ 32 else (u : Int)
      let isFull := o.fullTags.contains tag
      let keep := o.keepTags.isEmpty || o.keepTags.contains tag
      if keep then
        match cur with
        | some s =>
          if s.tok == tokCount && s.layer == layer && s.tag == tag then
            cur := some { s with count := s.count + 1, hash := hashStep s.hash idx v, full := if isFull then s.full.push (idx, v) else s.full }
          else
            r := { r with segs := r.segs.push s }
            cur := some { tok := tokCount, layer, tag, count := 1, hash := hashStep 0 idx v, full := if isFull then #[(idx, v)] else #[] }
        | none =>
          cur := some { tok := tokCount, layer, tag, count := 1, hash := hashStep 0 idx v, full := if isFull then #[(idx, v)] else #[] }
    if startNow then
      running := true; startCyc := t
    if out.seq_tokV == 1 && draining then r := { r with extraTok := r.extraTok + 1 }
    else if out.seq_tokV == 1 then
      r := { r with toks := r.toks.push out.seq_tokOut, tokCycles := r.tokCycles.push (t - startCyc) }
      o.afterToken tokCount m
      tokCount := tokCount + 1
      running := false; stepIdx := stepIdx + 1; nextStart := t + 3
      if o.verbose then IO.println s!"    token {stepIdx - 1}: out {out.seq_tokOut}, {t - startCyc} cycles (at cycle {t})"
    r := { r with lastOut := out }
    t := t + 1
  if let some s := cur then r := { r with segs := r.segs.push s }
  let st ← m.st.get
  let cmds ← m.cmds
  let (nref, between, gap) := refStats cmds
  return { r with done := stepIdx == o.nSteps, cycles := t, sdViols := st.viols, nAct := st.nAct, nPre := st.nPre, nRef := st.nRef,
                  nRd := st.nRd, refAfterInit := nref, refBetweenReads := between, maxRefGap := gap }

/-- Write a word image into the model memory at word address 0. -/
def loadImage (m : Model) (img : Array UInt32) : IO Unit := do
  m.mem.modify fun a => Id.run do
    let mut a := a
    for i in [0:img.size] do a := a.set! i img[i]!
    return a

/-- Little-endian u32 words of a byte array (length padded with zeros). -/
def wordsOfBytes (b : ByteArray) : Array UInt32 := Id.run do
  let n := (b.size + 3) / 4
  let mut a : Array UInt32 := Array.mkEmpty n
  for i in [0:n] do
    let g := fun j => if 4 * i + j < b.size then (b.get! (4 * i + j)).toUInt32 else 0
    a := a.push (g 0 ||| (g 1 <<< 8) ||| (g 2 <<< 16) ||| (g 3 <<< 24))
  return a

-- ---------------------------------------------------------------------------------------------
-- golden / trace files (format of `notes/bitnet-tang20k/layerseq/gen_golden.py`)
-- ---------------------------------------------------------------------------------------------

def parseInt (s : String) : Int := match s.toInt? with | some v => v | none => 0
def parseNat (s : String) : Nat := match s.toNat? with | some v => v | none => 0
def words' (l : String) : List String := (l.splitOn " ").filter (· ≠ "")
def hexNat (s : String) : Nat := s.foldl (fun a c => a * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def readWordsFile (path : String) : IO (Array Nat) := do
  let txt ← IO.FS.readFile path
  let mut ws : Array Nat := #[]
  for l in txt.splitOn "\n" do
    for w in words' l do ws := ws.push (hexNat w)
  pure ws

/-- `key value...` lines. -/
def loadMeta (path : String) : IO (List (String × List String)) := do
  let metaTxt ← IO.FS.readFile path
  pure <| (metaTxt.splitOn "\n").filterMap fun l => match words' l with | k :: vs => some (k, vs) | [] => none

def metaGet (mt : List (String × List String)) (k : String) : List Nat :=
  match mt.find? (·.1 == k) with | some (_, v) => v.map parseNat | none => []

def loadTrace (path : String) : IO (Array Seg) := do
  let tTxt ← IO.FS.readFile path
  let lines := (tTxt.splitOn "\n").filter (· ≠ "") |>.toArray
  let mut segs : Array Seg := #[]
  let mut i := 0
  while i < lines.size do
    match words' lines[i]! with
    | "S" :: tok :: lay :: tag :: cnt :: h :: full :: _ =>
      let n := parseNat cnt
      let mut fv : Array (Int × Int) := #[]
      if parseNat full == 1 then
        for j in [0:n] do
          match words' lines[i + 1 + j]! with
          | a :: b :: _ => fv := fv.push (parseInt a, parseInt b)
          | _ => pure ()
        i := i + n
      segs := segs.push { tok := parseNat tok, layer := parseNat lay, tag := parseNat tag, count := n, hash := parseNat h, full := fv }
    | _ => pure ()
    i := i + 1
  pure segs

-- ---------------------------------------------------------------------------------------------
-- frame layer of the host link (SLIP framing of `IP/Net/SLIP.lean` + CRC-32 of `IP/Net/CRC32.lean`; see `notes/bitnet-tang20k/generate/pc_host.py`)
-- ---------------------------------------------------------------------------------------------

def crc32 (b : Array UInt8) : UInt32 := Id.run do
  let mut c : UInt32 := 0xFFFFFFFF
  for x in b do
    c := c ^^^ x.toUInt32
    for _ in [0:8] do
      c := if c &&& 1 == 1 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1
  return c ^^^ 0xFFFFFFFF

def slipEncode (b : Array UInt8) : ByteArray := Id.run do
  let mut o := ByteArray.empty.push 0xC0
  for x in b do
    if x == 0xC0 then o := (o.push 0xDB).push 0xDC
    else if x == 0xDB then o := (o.push 0xDB).push 0xDD
    else o := o.push x
  return o.push 0xC0

/-- Split a byte stream into frames; `none` on a malformed escape. -/
def slipDecode (b : ByteArray) : Option (Array (Array UInt8)) := Id.run do
  let mut frames : Array (Array UInt8) := #[]
  let mut cur : Array UInt8 := #[]
  let mut esc := false
  for x in b.toList do
    if esc then
      if x == 0xDC then cur := cur.push 0xC0
      else if x == 0xDD then cur := cur.push 0xDB
      else return none
      esc := false
    else if x == 0xDB then esc := true
    else if x == 0xC0 then
      if !cur.isEmpty then frames := frames.push cur
      cur := #[]
    else cur := cur.push x
  if !cur.isEmpty || esc then return none
  return some frames

def makeFrame (ftype seq : Nat) (payload : Array UInt8) : ByteArray :=
  let n := payload.size
  let body : Array UInt8 := #[ftype.toUInt8, seq.toUInt8, n.toUInt8, (n >>> 8).toUInt8] ++ payload
  let c := crc32 body
  slipEncode (body ++ #[c.toUInt8, (c >>> 8).toUInt8, (c >>> 16).toUInt8, (c >>> 24).toUInt8])

/-- (type, seq, payload) of a raw frame, if length and CRC are right. -/
def parseFrame (raw : Array UInt8) : Option (Nat × Nat × Array UInt8) :=
  if raw.size < 8 then none else
  let n := raw[2]!.toNat + 256 * raw[3]!.toNat
  if raw.size != 4 + n + 4 then none else
  let body := raw.extract 0 (4 + n)
  let c := raw[4 + n]!.toUInt32 ||| (raw[5 + n]!.toUInt32 <<< 8) ||| (raw[6 + n]!.toUInt32 <<< 16) ||| (raw[7 + n]!.toUInt32 <<< 24)
  if crc32 body != c then none else some (raw[0]!.toNat, raw[1]!.toNat, raw.extract 4 (4 + n))

/-- Read all of stdin as bytes. -/
partial def readAllStdin : IO ByteArray := do
  let h ← IO.getStdin
  let rec go (acc : ByteArray) : IO ByteArray := do
    let b ← h.read 4096
    if b.isEmpty then return acc else go (acc ++ b)
  go ByteArray.empty

/-- The one generating request of both serve paths: domain check (`Opts.check`), run, clean-run predicate (`Run.clean`); the newly
    generated tokens, or the error text. -/
def generateClean (run : Opts → IO Run) (o : Opts) : IO (Except String (Array Nat)) := do
  if let some e := o.check then return .error e
  let r ← run o
  if !r.clean then return .error r.unclean
  return .ok (r.toks.extract (o.prompt.size - 1) r.toks.size)

/-- Serve one host request (raw bytes) with `generate prompt maxNew`: the reply bytes (GENERATED or ERROR frame) and the exit status
    (0 only for GENERATED). -/
def serveBytes (inp : ByteArray) (generate : Array Nat → Nat → IO (Except String (Array Nat))) : IO (ByteArray × UInt32) := do
  let rep : IO.Ref ByteArray ← IO.mkRef ByteArray.empty
  let reply := fun (t : Nat) (seq : Nat) (p : Array UInt8) => rep.modify (· ++ makeFrame t seq p)
  let err := fun (seq : Nat) (e : String) => do reply 0x7F seq e.toUTF8.toList.toArray; return ((← rep.get), (1 : UInt32))
  let some frames := slipDecode inp | err 0 "bad SLIP escape"
  if frames.size != 1 then return (← err 0 "expected one frame")
  let some (t, seq, pl) := parseFrame frames[0]! | err 0 "bad frame (length or CRC)"
  if t != 1 || pl.size < 4 || pl.size % 2 != 0 then return (← err seq "bad PROMPT frame")
  let maxNew := pl[0]!.toNat + 256 * pl[1]!.toNat
  let ids := (List.range ((pl.size - 2) / 2)).toArray.map fun i => pl[2 + 2 * i]!.toNat + 256 * pl[3 + 2 * i]!.toNat
  match ← generate ids maxNew with
  | .error e => err seq e
  | .ok g =>
    reply 2 seq (g.foldl (fun a v => a.push v.toUInt8 |>.push (v >>> 8).toUInt8) #[])
    return ((← rep.get), (0 : UInt32))

/-- Serve one host request (PROMPT frame on stdin), write the reply frame to stdout. -/
def serveOnce (generate : Array Nat → Nat → IO (Except String (Array Nat))) : IO UInt32 := do
  let inp ← readAllStdin
  let (b, code) ← serveBytes inp generate
  let out ← IO.getStdout
  out.write b; out.flush
  return code

/-- Collector-level injection: wraps a top so that, `delay` cycles after the `nTok`-th token pulse, one extra output appears
    (kind 0 token pulse, 1 trace record, 2 new sequencer request, 3 binding violation bit, 4 SDRAM ACTIVATE commands that violate the protocol). -/
def injectDut (dut : GenDut) (nTok delay kind : Nat) : IO GenDut := do
  let cnt ← IO.mkRef 0
  let since ← IO.mkRef (none : Option Nat)
  return { step := fun i => do
             let out ← dut.step i
             match ← since.get with
             | some d =>
               since.set (some (d + 1))
               let hit := d == delay || (kind == 4 && d == delay + 1)
               if !hit then return out
               return match kind with
                 | 0 => { out with seq_tokV := 1, seq_tokOut := 7 }
                 | 1 => { out with seq_trV := 1 }
                 | 2 => { out with seq_reqValid := 1 }
                 | 3 => { out with bind_status := out.bind_status ||| 1 }
                 | _ => { out with sdram_cmd := 3 }
             | none =>
               if out.seq_tokV == 1 then
                 cnt.modify (· + 1)
                 if (← cnt.get) == nTok then since.set (some 0)
               return out
         , destroy := dut.destroy }

end Tests.BitNet.Gen
