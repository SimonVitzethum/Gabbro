module

public import Core.Trusted.Runs.Registers

/-
  Flow through control and the provenance of answers, as legs over the code of A (and, with the same rules,
  of B in `Axiomatic.FlowB`): each context is followed by a shadow of its registers. A branch puts its
  register's label and answers on the control until the nearest join (`Code.joinAt`), or for the rest of
  the start without one; a loop keeps gathered labels and depends on its newest answers only. Values under
  a control, index-chosen handles and taken payloads carry what they depend on; answers in memory are
  followed through stored and loaded words, whose cell label the flow legs bound.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- What the legs follow of one context beyond the machine, with answers named by `α`: the label of each number
    and handle register with the control it was written under, the answers each depends on, the open branches
    (label, answers, join, address of the branch), and the answer taken last to each question. -/
structure Shadow (α : Type) where
  lab : Reg → Nat
  capLab : Reg → Nat
  ans : Reg → List α
  capAns : Reg → List α
  ctl : List (Nat × List α × Option Nat × Nat)
  taken : Nat → Option α
  /-- The label of the take that filled each message register: its question and its control. -/
  msgLab : Reg → Nat
  /-- The label of the context's course since its start: of every branch it passed, which a join does not
      drop (how many steps it took, and so when it reaches a later step, depends on them). -/
  course : Nat
  /-- The answers each word of memory the context stored depends on (a store hands its value's answers to the
      word, a load hands the word's answers to its register), so an answer kept in memory is followed too. -/
  memAns : Nat → List α
  /-- Memory faults at event indices below this bound have been planted in `memAns` (on B, where faults are
      not steps of a context; on A they are steps and plant themselves). -/
  faultsTo : Nat
  /-- The global memory-shape label: every shape-carrying step's contribution (allocation size and control;
      free/grant/share/quarantine/revoke cell, handle and control; preempt's passed-on cells, victim and
      control; an end's or domain change's control), as `shapeLab`/`shapeAt` collects it. Whether an
      allocation fits and which handle `pick` sees depends on the whole shape, so every shadow collects it. -/
  shape : Nat
  /-- The answers the shape label depends on, as `shape` collects them: an allocation's status and handle and a picked
      handle carry the shape answers from before it, and each shape-carrying step adds its own (the answers of its size
      or handle and its control, of the acting context, or an outside step's last taken answers for the questions the
      outside context took) for the steps after it. Foreign answers in this list are judged current against their own
      receiving context's last take, as `AnswersCurrent` reads them. -/
  shapeAns : List α

variable {α : Type}

/-- No label, no answer, no open branch. -/
def Shadow.empty : Shadow α :=
  ⟨fun _ => 0, fun _ => 0, fun _ => [], fun _ => [], [], fun _ => none, fun _ => 0, 0, fun _ => [], 0, 0, []⟩

/-- The shadow of a context from the control it starts with: its registers hold what the loader, or a crash, left in
    them, with the labels that carries, so an effect that reads one before the code wrote it is judged by them. -/
def Shadow.start (lab capLab : Reg → Nat) : Shadow α := { Shadow.empty with lab, capLab }

/-- A register a fault of the processor set carries a value of the fault's choosing, not the program's: taint it with
    bit 64, so no flow from it reaches a cell or channel below that bit (`FlowsKept`), and record the phantom answer
    `ph` (one no take produced: on A the phantom tag, on B an event index past the end of the execution) in its answer
    dependence and its handle's, for data and for authority alike — so a glitched value reaching an effect breaks the
    answers legs whatever its label. On hardware selected without the `reliablecompute` row such a run is not carried by
    the goal: the checker must refuse the program or the row must be selected, as for the memory-safety leg. -/
def Shadow.taintReg (sh : Shadow α) (ph : α) (r : Reg) : Shadow α :=
  { sh with lab := fun q => if q = r then sh.lab q ||| (1 <<< 64) else sh.lab q
            capLab := fun q => if q = r then sh.capLab q ||| (1 <<< 64) else sh.capLab q
            ans := fun q => if q = r then ph :: sh.ans q else sh.ans q
            capAns := fun q => if q = r then ph :: sh.capAns q else sh.capAns q }

/-- Forget the answers of the words `[b, b + sz)`: a word a creation or erasure zeroed carries no answer
    dependence from before (a later load of it reads zero or the durable contents, not the stored answer). -/
def Shadow.clearMem (sh : Shadow α) (b sz : Nat) : Shadow α :=
  { sh with memAns := fun x => if b ≤ x ∧ x < b + sz then [] else sh.memAns x }

/-- The shadow a crash leaves: the labels of the control the context restarts with (`lab`, `capLab`), the answers of
    the words of durable memory (`inDur`), which keep their contents across it, and the label of the memory shape. No
    region outlives a crash, so the shape depends on no answer from before it. -/
def Shadow.keepDur (sh : Shadow α) (inDur : Nat → Bool) (lab capLab : Reg → Nat) : Shadow α :=
  { Shadow.start lab capLab with
    memAns := fun x => if inDur x then sh.memAns x else []
    faultsTo := sh.faultsTo
    shape := sh.shape
    shapeAns := [] }

/-- The registers of the address a load, a store or a read-modify-write accesses: handle and offset. -/
def Instr.memAddr : Instr → Option (Reg × Reg)
  | .load _ k off .. | .store k off .. | .rmw _ _ k off .. => some (k, off)
  | _ => none

/-- The words of memory an instruction reads or writes, given where each handle register points (`capLoc`) and
    the address of a handle and an offset register (`addrOf`): the word a load, a store or a swap accesses,
    and the words a comparison in constant time compares. -/
def Instr.memWords (ins : Instr) (capLoc : Reg → Nat) (addrOf : Reg → Reg → Nat) : List Nat :=
  match ins with
  | .ctEq _ a b => [capLoc a, capLoc b]
  | _ => (ins.memAddr.map fun p => addrOf p.1 p.2).toList

/-- The open branches at address `pc`: those that join there are closed. -/
def Shadow.at (sh : Shadow α) (pc : Nat) : Shadow α :=
  { sh with ctl := sh.ctl.filter fun e => e.2.2.1 != some pc }

/-- The label of the control. -/
def Shadow.ctlLab (sh : Shadow α) : Nat := sh.ctl.foldl (fun l e => l ||| e.1) 0

/-- The answers the control depends on. -/
def Shadow.ctlAns (sh : Shadow α) : List α := sh.ctl.flatMap fun e => e.2.1

/-- The label of what instruction `ins` reads, with the control. -/
def Shadow.inLab (sh : Shadow α) (ins : Instr) : Nat :=
  (ins.flow.2.1.map sh.lab ++ ins.flow.2.2.2.map sh.capLab).foldl (· ||| ·) sh.ctlLab |||
    match ins with
    | .msgPayload _ m => sh.msgLab m
    | .msgPresent _ m => sh.msgLab m
    | _ => 0

/-- The answers what instruction `ins` reads depends on, with the control and, for a payload or presence of
    a message, the answer in message register `m` (`msgAns`). -/
def Shadow.inAns (sh : Shadow α) (ins : Instr) (msgAns : Reg → List α) : List α :=
  ins.flow.2.1.flatMap sh.ans ++ ins.flow.2.2.2.flatMap sh.capAns ++ sh.ctlAns ++
    match ins with
    | .msgPayload _ m => msgAns m
    | .msgPresent _ m => msgAns m
    | _ => []

/-- The answers a shape-carrying instruction contributes to the shape answers: an allocation's, an end's
    and a domain change's input answers; a free, grant, share, quarantine or revoke's handle answers with
    its control; a preempt's victim answers with its control. -/
def Shadow.shapeAnsOf (sh : Shadow α) (ins : Instr) (msgAns : Reg → List α) : List α :=
  match ins with
  | .alloc .. | .allocS .. | .allocP .. | .stop | .switchDomain _ => sh.inAns ins msgAns
  | .free k | .grant k _ _ | .share k _ | .quarantine k | .revoke k | .protect k => sh.capAns k ++ sh.ctlAns
  | .preempt r => sh.ans r ++ sh.ctlAns
  | _ => []

/-- The shape label a step contributes to the machine's memory shape: its `shape` field for the
    shape-carrying steps, zero otherwise. -/
def Step.shapeContrib : Step → Nat
  | .alloc _ _ _ _ _ _ _ _ _ shp | .allocFresh _ _ _ _ _ _ _ _ _ shp _ => shp
  | .free _ _ _ shp => shp
  | .grant _ _ _ _ shp => shp
  | .share _ _ _ shp => shp
  | .quarantine _ _ shp => shp
  | .revoke _ _ shp => shp
  | .protect _ _ shp => shp
  | .endCtx _ shp => shp
  | .switchDomain _ _ shp => shp
  | .preempt _ _ shp => shp
  | _ => 0

/-- The shadow after instruction `ins` at `pc`, with join, post labels (`post`/`postCap`: the machine's
    own labels after the step — for an allocation the memory shape before it, so the shadow never labels a
    written handle below the machine; for `.pick` the index label joined with open control and prior shape,
    and the picked handle's answers carry the shape answers), message answers, the take's answer, memory
    words, and the clock phantom `ph` under `phQ`. `freeLab` is the label of a freed/granted/shared/
    quarantined/revoked cell, for `preempt` the labels of passing handles. -/
def Shadow.step (sh0 : Shadow α) (pc : Nat) (ins : Instr) (join : Option Nat) (post : Reg → Nat)
    (postCap : Reg → Nat)
    (msgAns : Reg → List α) (took : Option (Nat × Option α)) (words : List Nat)
    (freeLab : Nat) (ph : α) (phQ : Nat) : Shadow α :=
  let sh0 := sh0.at pc
  let as0 := sh0.inAns ins msgAns
  let sh := match ins, words with
    | .store _ _ _ _ _ w _, a :: _ | .rmw .swap _ _ _ _ _ _ w, a :: _ => { sh0 with memAns := fun x =>
        if x = a then (if w.part = none then as0 else as0 ++ sh0.memAns x) else sh0.memAns x }
    | .rmw .., a :: _ => { sh0 with memAns := fun x => if x = a then as0 ++ sh0.memAns x else sh0.memAns x }
    | _, _ => sh0
  let lb := sh.inLab ins
  let as := match ins with
    | .load .. | .rmw .. | .ctEq .. => as0 ++ words.flatMap sh0.memAns
    | _ => as0
  match ins with
  | .branch r _ =>
    let old := ((sh.ctl.find? fun e => e.2.2.2 == pc).map Prod.fst).getD 0
    { sh with ctl := (sh.lab r ||| old, sh.ans r, join, pc) :: sh.ctl.filter fun e => e.2.2.2 != pc
              course := sh.course ||| lb }
  | .switchDomain _ =>
    { Shadow.empty with
      ctl := sh.ctl
      taken := sh.taken
      course := sh.course
      memAns := sh.memAns
      faultsTo := sh.faultsTo
      shape := sh.shape ||| lb
      shapeAns := sh.shapeAns ++ sh0.shapeAnsOf ins msgAns }
  | .take m _ =>
    let sh := { sh with msgLab := fun x => if x = m then lb ||| sh.course else sh.msgLab x }
    match took with
    | some (q, a) => { sh with taken := fun x => if x = q then a else sh.taken x }
    | none => sh
  | .clock r => { sh with
      lab := fun q => if q = r then post q ||| lb ||| sh.course else sh.lab q,
      ans := fun q => if q = r then ph :: as else sh.ans q,
      taken := fun x => if x = phQ then some ph else sh.taken x }
  | _ =>
    let allocIns := match ins with
      | .alloc .. | .allocS .. | .allocP .. => true
      | _ => false
    let handleIns := match ins with
      | .free _ | .grant _ _ _ | .share _ _ | .quarantine _ | .revoke _ | .protect _ => true
      | _ => false
    let preemptIns := match ins with
      | .preempt _ => true
      | _ => false
    let pickIns := match ins with
      | .pick _ _ => true
      | _ => false
    let spawnIns := match ins with
      | .spawn .. => true
      | _ => false
    let stopIns := match ins with
      | .stop => true
      | _ => false
    { sh with
      lab := fun q => if q ∈ ins.flow.1 then post q ||| lb else sh.lab q
      ans := fun q => if q ∈ ins.flow.1 then
        (if allocIns || spawnIns then as ++ sh0.shapeAns else as)
        else sh.ans q
      capLab := fun q => if q ∈ ins.flow.2.2.1 then postCap q ||| lb else sh.capLab q
      capAns := fun q => if q ∈ ins.flow.2.2.1 then
        (if allocIns || pickIns then as ++ sh0.shapeAns else as)
        else sh.capAns q
      shape := if allocIns then sh.shape ||| lb
        else if handleIns || preemptIns then sh.shape ||| lb ||| freeLab
        else if stopIns then sh.shape ||| lb else sh.shape
      shapeAns := if allocIns then sh.shapeAns ++ as0
        else if handleIns || preemptIns || stopIns then sh.shapeAns ++ sh0.shapeAnsOf ins msgAns
        else sh.shapeAns }

/-- The label a send carries to its channel, with its control: its declared label, its question and its
    payload, unless the payload is the result of a release function a declared release sends (its authority
    register is no part of what it sends: no observer sees the authorising answer in a send). -/
def Shadow.sendLab (sh : Shadow α) (qid payload label : Nat) (released : Bool) (rel : Bool) : Nat :=
  label ||| sh.lab qid ||| (if released && rel then 0 else sh.lab payload) ||| sh.ctlLab

/-- The answers the instruction `ins` depends on when it has an effect. -/
def Shadow.deps (sh : Shadow α) (ins : Instr) (msgAns : Reg → List α) : List α :=
  if ins.effect then sh.inAns ins msgAns else []

/-- An answer with its provenance on A, as B names an answer by its receive event: a receipt carries the
    receiving context, the crash epoch (a crash empties `received`, so indices alone would repeat) and the
    index in `received` since that crash, and the message; the clock phantom is current itself (B's index
    past the end); a fault or glitch phantom is never current. -/
inductive Ans where
  | receipt (c : Ctx) (epoch idx : Nat) (m : Msg)
  | clock
  | phantom
  deriving DecidableEq

/-- The question a tagged answer belongs to; a phantom belongs to the clock's question. -/
def Ans.qid : Ans → Nat
  | .receipt _ _ _ m => m.qid
  | .clock => 2 ^ 64
  | .phantom => 2 ^ 64

/-- The last receipt before `bound` among the first `bound` entries of `received` matching `p`, by index. -/
def lastReceivedIdx (s : State) (bound : Nat) (p : Ctx × Msg → Bool) : Option (Nat × Msg) :=
  ((List.range s.received.length).reverse.find? fun i => i < bound && match s.received[i]? with
    | some e => p e
    | none => false).bind fun i => (s.received[i]?).map fun e => (i, e.2)

/-- The tagged newest receipt for question `q` of context `c` in `s`, in crash epoch `ep`. -/
def newestTagged (s : State) (ep : Nat) (c : Ctx) (q : Nat) : Option Ans :=
  (lastReceivedIdx s s.received.length (fun e => decide (e.1 = c ∧ e.2.qid = q))).map fun p =>
    Ans.receipt c ep p.1 p.2

open Classical in
/-- What a take of `q` shows (`shownAnswer`), tagged: an empty take leaves no answer to `q` current. -/
noncomputable def shownTagged (s : State) (ep : Nat) (c : Ctx) (q : Nat) : Option Ans :=
  if openAsk s c q then none else newestTagged s ep c q

/-- The crashes and warm restarts among the first `k` steps of `tr`, each of which empties `received`: the receipt
    epoch at step `k`. -/
def crashEpoch (tr : List (Option CEv × CSys)) (k : Nat) : Nat :=
  ((List.range k).filter fun i => match (tr[i]?).map Prod.fst with
    | some (some (.env .crash)) | some (some (.env .crashWarm)) => true
    | _ => false).length

/-- The tagged answer message register `m` of `l` in state `s` holds: a take filled it at the received
    length `l.taken m`, so its receipt is the last matching receipt before that bound (the newest for its
    question then); a register no take filled, or none matching, carries the phantom, never current. -/
def msgAnsOf (s : State) (ep : Nat) (c : Ctx) (l : Ctl) (m : Reg) : List Ans :=
  match l.msg m with
  | none => []
  | some msg =>
    match lastReceivedIdx s (l.taken m) (fun e => decide (e.1 = c ∧ e.2 = msg)) with
    | some p => [Ans.receipt c ep p.1 msg]
    | none => [.phantom]

/-- The tagged newest receipt per question of `c` in `s`, in epoch `ep` (as `State.lastTaken`, tagged). -/
def lastTakenTagged (s : State) (ep : Nat) (c : Ctx) : List Ans :=
  ((List.range s.received.length).filterMap fun i => match s.received[i]? with
    | some e => if e.1 = c then some (Ans.receipt c ep i e.2) else none
    | none => none).foldr (fun a acc => if acc.any (fun a' => a'.qid == a.qid) then acc else a :: acc) []

/-- The shadow of each context after the first `k` steps of a trace of A from `u₀`: a step of a context moves its
    shadow, and a crash starts every shadow anew, from the control it leaves. -/
noncomputable def shadowOf (code : Code) (u₀ : CSys) (tr : List (Option CEv × CSys)) : Nat → Ctx → Shadow Ans
  | 0, c => .start (u₀.ctl c).lab (u₀.ctl c).capLab
  | k + 1, c =>
    match (tr[k]?).map Prod.fst with
    | some (some (.act c' r _ _ _ _ _)) =>
      if c' = c then
        let l := (preState u₀ tr k).ctl c
        let l' := (preState u₀ tr (k + 1)).ctl c
        match code.instr l.pc with
        | some ins =>
          let sh := (shadowOf code u₀ tr k c).step l.pc ins (code.joinAt l.pc) l'.lab l'.capLab
            (fun m => msgAnsOf (preState u₀ tr k).ref (crashEpoch tr k) c l m)
            (match ins with
              | .take _ q => some (l.reg q, shownTagged (preState u₀ tr k).ref (crashEpoch tr k) c (l.reg q))
              | _ => none)
            (ins.memWords (fun r => (l.cap r).loc) l.addr)
            (match ins with
              | .free kk | .grant kk _ _ | .share kk _ | .quarantine kk | .revoke kk | .protect kk =>
                  cellLabel (preState u₀ tr k).ref (l.cap kk)
              | .preempt rr => ((preState u₀ tr k).ref.held (l.reg rr)).foldl
                  (fun a h => joinLabel a (cellLabel (preState u₀ tr k).ref h)) 0
              | _ => 0)
            .clock (2 ^ 64)
          match ins with
          | .alloc k size label kind _ _ exec =>
            match r with
            | some (.allocFail ..) | some (.allocFresh ..) => sh
            | _ =>
              let base := (l'.cap k).loc
              let sz := l.reg size
              if (preState u₀ tr k).ref.keeps c base sz label (kindOf kind) exec = false then
                sh.clearMem base sz
              else sh
          | .allocS k st size label kind _ _ exec =>
            match r with
            | some (.allocFail ..) | some (.allocFresh ..) => sh
            | _ =>
              let base := (l'.cap k).loc
              let sz := l.reg size
              if (preState u₀ tr k).ref.keeps c base sz label (kindOf kind) exec = false then
                sh.clearMem base sz
              else sh
          | .allocP _ _ _ label use =>
            match r with
            | some (.alloc _ base sz ..) =>
              if (preState u₀ tr k).ref.keeps c base sz label (kindOf use.kind) false = false then
                sh.clearMem base sz
              else sh
            | _ => sh
          | .erase k =>
            let b := (l.cap k).loc
            let sz := ((preState u₀ tr k).ref.cells b).elim 1 Cell.size
            sh.clearMem b sz
          | _ => sh
        | none => shadowOf code u₀ tr k c
      else
        let shC := shadowOf code u₀ tr k c
        match r, code.instr ((preState u₀ tr k).ctl c').pc with
        | some st, some ins =>
          { shC with shape := shC.shape ||| st.shapeContrib,
                     shapeAns := shC.shapeAns ++ (shadowOf code u₀ tr k c').shapeAnsOf ins
                       (fun m => msgAnsOf (preState u₀ tr k).ref (crashEpoch tr k) c'
                         ((preState u₀ tr k).ctl c') m) }
        | some st, none => { shC with shape := shC.shape ||| st.shapeContrib }
        | none, _ => shC
    | some (some (.env .crash)) =>
      (shadowOf code u₀ tr k c).keepDur (preState u₀ tr k).ref.inDurable
        ((preState u₀ tr (k + 1)).ctl c).lab ((preState u₀ tr (k + 1)).ctl c).capLab
    | some (some (.env .crashWarm)) =>
      (shadowOf code u₀ tr k c).keepDur (preState u₀ tr k).ref.inDurable
        ((preState u₀ tr (k + 1)).ctl c).lab ((preState u₀ tr (k + 1)).ctl c).capLab
    | some (some (.glitch c' _ r _ _)) =>
      if c' = c then (shadowOf code u₀ tr k c).taintReg .phantom r else shadowOf code u₀ tr k c
    | some (some (.glitchPc c' _ r _ _ npc)) =>
      if c' = c then { (shadowOf code u₀ tr k c).taintReg .phantom r with
        ctl := ((1 <<< 64), [.phantom], none, npc) :: (shadowOf code u₀ tr k c).ctl }
      else shadowOf code u₀ tr k c
    | some (some (.env (.fault l _))) =>
      { shadowOf code u₀ tr k c with
        memAns := fun x => if x = l then [.phantom] else (shadowOf code u₀ tr k c).memAns x }
    | some (some (.env st)) =>
      { shadowOf code u₀ tr k c with
        shape := (shadowOf code u₀ tr k c).shape ||| st.shapeContrib,
        shapeAns := if st.shapeContrib = 0 then (shadowOf code u₀ tr k c).shapeAns
          else (shadowOf code u₀ tr k c).shapeAns ++
            lastTakenTagged (preState u₀ tr k).ref (crashEpoch tr k) st.ctx }
    | _ => shadowOf code u₀ tr k c

/-- Flows through control in A: every effect, with what it reads and its open control, stays within the
    level of its observers: a send within its channel's level, a question at level zero, a write/end/erasure/
    narrowing/wrap/handle-passing within its cell (a write under control above zero only into a cell of
    the context's own domain), a creation within the cell's label, a domain change within that domain's
    level, and a start/join/lock/unlock/end/forced-exit only at level
    zero with course at level zero (no branch on higher data since the start). -/
def FlowsWithin (step : CSys → Option CEv → CSys → Prop) (code : Code) (hw : Hw) (level chan : Nat → Nat)
    (u₀ : CSys) : Prop :=
  ∀ tr, Trace step u₀ tr → ∀ k c r v d cell w rd ins, (tr[k]?).map Prod.fst = some (some (.act c r v d cell w rd)) →
    code.instr ((preState u₀ tr k).ctl c).pc = some ins →
    let u := preState u₀ tr k
    let l := u.ctl c
    let sh := (shadowOf code u₀ tr k c).at l.pc
    let lb := sh.inLab ins
    match ins with
    | .send qid payload label ch released _ => Flows (sh.sendLab qid payload label released (l.rel payload)) (chan ch)
    | .ask _ => (sh.course ||| lb) = 0
    | .alloc _ _ label .. => Flows (lb ||| u.ref.room hw) label
    | .allocS _ _ _ label .. => Flows (lb ||| u.ref.room hw) label
    | .allocP _ _ _ label _ => Flows (lb ||| u.ref.shapeLab) label
    | .store h .. | .rmw _ _ h .. => Flows lb (cellLabel u.ref (l.cap h)) ∧
      ins.ExchangeOpen sh.course (cellLabel u.ref (l.cap h)) ∧
      (sh.ctlLab = 0 ∨ (u.ref.cells (l.cap h).loc).elim False fun cell =>
        cell.owner = u.ref.dom c ∧ cell.gen = (l.cap h).gen)
    | .free h | .quarantine h | .revoke h | .erase h | .persist h | .protect h
    | .grant h _ _ | .share h _ | .mac _ h .. => Flows lb (cellLabel u.ref (l.cap h))
    | .crypto h (some n) .. => Flows lb (cellLabel u.ref (l.cap h)) ∧ Flows lb (cellLabel u.ref (l.cap n))
    | .crypto h none .. => Flows lb (cellLabel u.ref (l.cap h))
    | .wrap h d => Flows lb (cellLabel u.ref (l.cap h)) ∧ Flows lb (cellLabel u.ref (l.cap d))
    | .switchDomain dm => Flows lb (level dm)
    | .spawn .. | .join _ | .lock .. | .unlock _ | .stop | .preempt _ => (sh.course ||| lb) = 0
    | .const .. | .arith .. | .jump _ | .branch .. | .load .. | .fence _ | .take .. | .pick .. | .clock _ | .ctEq ..
    | .mark _ | .require _ | .assert _ | .msgPayload .. | .msgPresent .. | .hash .. | .flushTiming => True

/-- The effects of A stay within their levels (`FlowsWithin`), and the text writes every register before it reads it
    (`Code.WritesFirst`): both runs the relational legs compare hold what the same loader or crash left, so those legs
    do not see it shown by an address, a branch or a time. -/
def FlowsKept (step : CSys → Option CEv → CSys → Prop) (code : Code) (hw : Hw) (level chan : Nat → Nat)
    (u₀ : CSys) : Prop :=
  code.WritesFirst ∧ FlowsWithin step code hw level chan u₀

/-- The last take of the tagged receipt `a`'s own receiving context in A at step `k`, symmetrically
    to B (`TakenByB` binds the same origin by its receive event): a program context's is its shadow's
    `taken` for the question; an outside context takes nothing, so its last answer is its newest tagged
    receipt for the question (`newestTagged`). A phantom is taken by no context. -/
noncomputable def takenBy (outside : Ctx → Bool) (code : Code) (u₀ : CSys)
    (tr : List (Option CEv × CSys)) (k : Nat) (a : Ans) : Option Ans :=
  match a with
  | .receipt c' _ _ m =>
    if outside c' = true then newestTagged (preState u₀ tr k).ref (crashEpoch tr k) c' m.qid
    else (shadowOf code u₀ tr k c').taken m.qid
  | _ => none

/-- Current answers in A: on every run, every tagged answer an effect depends on, through data or
    control, is still the last take of its own receiving context (`takenBy` on that context, its epoch
    and its receipt index) — never merely an equal message last taken by another context. The clock
    phantom is current itself, as B's index past the end is; a fault or glitch phantom never is. An answer the text
    lets a program keep (`Decl.mayKeep`: a draw, or an item) stands beside the later ones. This says what an effect
    may compute with; what authorises it is the newest answer always (`ToctouFree`). -/
def AnswersCurrent (step : CSys → Option CEv → CSys → Prop) (code : Code) (u₀ : CSys)
    (decl : Decl) : Prop :=
  ∀ tr, Trace step u₀ tr → ∀ k c r v d cell w rd ins, (tr[k]?).map Prod.fst = some (some (.act c r v d cell w rd)) →
    code.instr ((preState u₀ tr k).ctl c).pc = some ins →
    ∀ a ∈ ((shadowOf code u₀ tr k c).at ((preState u₀ tr k).ctl c).pc).deps ins
      (fun r => msgAnsOf (preState u₀ tr k).ref (crashEpoch tr k) c ((preState u₀ tr k).ctl c) r),
      a = .clock ∨ takenBy decl.outside code u₀ tr k a = some a ∨
        ∃ c' e n m, a = .receipt c' e n m ∧ decl.mayKeep m.qid

end Gabbro.Core.Ref
