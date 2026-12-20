module

public import Core.Trusted.Runs.Forms

/-
  Flow through control and the provenance of answers, as legs over the code of A (and, with the same rules,
  of B in `Axiomatic.FlowB`): the machines stay as they are, and the legs follow each context along a run with
  a shadow of its registers. A branch puts the label and the answers of its register on the control of the
  context until the branch joins, at the nearest address every way on from it comes to (`Code.joinAt`); a
  branch without one stays on the control for the rest of the start. Every value written under a control
  carries it, a handle chosen by an index carries the index, and a payload taken from an answer carries the answer. A
  branch that runs again (a loop) keeps the labels it gathered and depends on its newest answers
  only. A value a context keeps in memory carries the label of its cell (the flow legs bound what is written
  there); its answers are followed through registers, control and the words it stores and loads again.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The registers an instruction writes and reads: number registers written, number registers read, handle
    registers written, handle registers read. -/
def Instr.flow : Instr → List Reg × List Reg × List Reg × List Reg
  | .const r _ => ([r], [], [], [])
  | .arith _ r a b => ([r], [a, b], [], [])
  | .branch r _ => ([], [r], [], [])
  | .alloc k size .. => ([], [size], [k], [])
  | .allocS k st size .. => ([st], [size], [k], [])
  | .allocP k st pages .. => ([st], [pages], [k], [])
  | .free k => ([], [], [], [k])
  | .load r k off .. => ([r], [off], [], [k])
  | .store k off v _ _ _ auth => ([], [off, v] ++ auth.toList, [], [k])
  | .swap r k off v .. => ([r], [off, v], [], [k])
  | .send qid payload _ _ _ auth => ([], [qid, payload] ++ auth.toList, [], [])
  | .ask qid => ([], [qid], [], [])
  | .take _ q => ([], [q], [], [])
  | .grant k dst auth => ([], [dst] ++ auth.toList, [], [k])
  | .pick k i => ([], [i], [k], [])
  | .quarantine k => ([], [], [], [k])
  | .revoke k => ([], [], [], [k])
  | .erase k => ([], [], [], [k])
  | .persist k => ([], [], [], [k])
  | .protect k => ([], [], [], [k])
  | .spawn c _ => ([], [c], [], [])
  | .join c => ([], [c], [], [])
  | .clock r => ([r], [], [], [])
  | .crypto key nonce _ algo => ([], algo.toList, [], [key] ++ nonce.toList)
  | .wrap key dest => ([], [], [], [key, dest])
  | .ctEq r a b => ([r], [], [], [a, b])
  | .assert r => ([], [r], [], [])
  | .msgPayload r _ => ([r], [], [], [])
  | .msgPresent r _ => ([r], [], [], [])
  | .share k dst => ([], [dst], [], [k])
  | .hash r a b => ([r], [a, b], [], [])
  | .mac r key data _ => ([r], [data], [], [key])
  | .preempt r => ([r], [r], [], [])
  | _ => ([], [], [], [])

/-- The instruction has an effect beyond its registers: it reaches memory, a handle, a lock, a context or the
    outside. -/
def Instr.effect : Instr → Bool
  | .const .. | .arith .. | .jump _ | .branch .. | .take .. | .pick .. | .clock _ | .ctEq .. | .assert _
  | .msgPayload .. | .msgPresent .. | .hash .. | .fence _ | .flushTiming | .mark _ | .require _ | .load .. => false
  | _ => true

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
  /-- The label of the memory shape, globally: of every shape-carrying step of every context and of the
      outside (an allocation's size and control; a free, grant, share, quarantine or revoke's cell, handle
      and control; a preempt's passed-on cells, victim and control; an end's or domain change's control), as
      the machine's `shapeLab`/`shapeAt` collects them. Whether a further allocation fits and which handle
      a `pick` sees depends on the whole shape, so every context's shadow collects all of it. -/
  shape : Nat
  /-- The answers the shape label depends on, as `shape` collects them: an allocation's status and handle
      and a picked handle carry the shape answers from before it, and each shape-carrying step adds its own
      (the answers of its size or handle and its control, of the acting context, or an outside step's last
      taken answers for the questions the outside context took) for the steps after it. Foreign answers in
      this list are judged current against their own receiving context's last take, as `AnswersCurrent`
      reads them. -/
  shapeAns : List α

variable {α : Type}

/-- No label, no answer, no open branch. -/
def Shadow.empty : Shadow α :=
  ⟨fun _ => 0, fun _ => 0, fun _ => [], fun _ => [], [], fun _ => none, fun _ => 0, 0, fun _ => [], 0, 0, []⟩

/-- A register a fault of the processor set carries a value of the fault's choosing, not the program's:
    taint it with bit 64, so no flow from it reaches a cell or channel below that bit (`FlowsKept`), and
    record the phantom answer `ph` (one no take produced: on A a payload of `2 ^ 64`, which no receive
    carries; on B an event index past the end of the execution) in its answer dependence and its handle's,
    for data and for authority alike — so a glitched value reaching an effect breaks the answers legs
    whatever its label. On hardware selected without the `reliablecompute` row such a run is not carried
    by the goal: the checker must refuse the program or the row must be selected, as for the memory-safety leg. -/
def Shadow.taintReg (sh : Shadow α) (ph : α) (r : Reg) : Shadow α :=
  { sh with lab := fun q => if q = r then sh.lab q ||| (1 <<< 64) else sh.lab q
            capLab := fun q => if q = r then sh.capLab q ||| (1 <<< 64) else sh.capLab q
            ans := fun q => if q = r then ph :: sh.ans q else sh.ans q
            capAns := fun q => if q = r then ph :: sh.capAns q else sh.capAns q }

/-- Forget the answers of the words `[b, b + sz)`: a word a creation or erasure zeroed carries no answer
    dependence from before (a later load of it reads zero or the durable contents, not the stored answer). -/
def Shadow.clearMem (sh : Shadow α) (b sz : Nat) : Shadow α :=
  { sh with memAns := fun x => if b ≤ x ∧ x < b + sz then [] else sh.memAns x }

/-- The shadow a crash leaves: nothing but the answers of the words of durable memory (`inDur`), which keep
    their contents across it. -/
def Shadow.keepDur (sh : Shadow α) (inDur : Nat → Bool) : Shadow α :=
  { Shadow.empty with
    memAns := fun x => if inDur x then sh.memAns x else []
    faultsTo := sh.faultsTo
    shape := sh.shape
    shapeAns := sh.shapeAns }

/-- The registers of the address a load, a store or a swap accesses: handle and offset. -/
def Instr.memAddr : Instr → Option (Reg × Reg)
  | .load _ k off .. | .store k off .. | .swap _ k off .. => some (k, off)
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
  | .alloc _ _ _ _ _ _ _ _ _ shp => shp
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

/-- The shadow after instruction `ins` at `pc`, with join, post labels (`post` for number registers,
    `postCap` for handle registers: the machine's own labels after the step, which for an allocation carry
    the memory shape before it, so the shadow never labels a written handle below the machine does; for
    `.pick` the machine label is the index register's label joined with the open control and the memory
    shape before it, which `postCap` carries, and the picked handle's answers carry the shape answers,
    as the handle it names depends on the whole held-list history), message answers, the answer a take
    took, memory words, and the clock's timeline phantom `ph` under sentinel `phQ` (current itself).
    The parameter `freeLab` is the label of the cell an instruction frees, grants, shares, quarantines or
    revokes, and for a `preempt` the labels of the cells of the handles that pass on. -/
def Shadow.step (sh0 : Shadow α) (pc : Nat) (ins : Instr) (join : Option Nat) (post : Reg → Nat)
    (postCap : Reg → Nat)
    (msgAns : Reg → List α) (took : Option (Nat × Option α)) (words : List Nat)
    (tookLab freeLab : Nat)
    (ph : α) (phQ : Nat) : Shadow α :=
  let sh0 := sh0.at pc
  let as0 := sh0.inAns ins msgAns
  let sh := match ins, words with
    | .store .., a :: _ => { sh0 with memAns := fun x => if x = a then as0 else sh0.memAns x }
    | .swap .., a :: _ => { sh0 with memAns := fun x => if x = a then as0 else sh0.memAns x }
    | _, _ => sh0
  let lb := sh.inLab ins
  let as := match ins with
    | .load .. | .swap .. | .ctEq .. => as0 ++ words.flatMap sh0.memAns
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
    let sh := { sh with msgLab := fun x => if x = m then lb ||| sh.course ||| tookLab else sh.msgLab x }
    match took with
    | some (q, a) => { sh with taken := fun x => if x = q then a else sh.taken x }
    | none => sh
  | .clock r => { sh with
      lab := fun q => if q = r then post q ||| lb ||| sh.course ||| (1 <<< 64) else sh.lab q,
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
    let stopIns := match ins with
      | .stop => true
      | _ => false
    { sh with
      lab := fun q => if q ∈ ins.flow.1 then post q ||| lb else sh.lab q
      ans := fun q => if q ∈ ins.flow.1 then (if allocIns then as ++ sh0.shapeAns else as) else sh.ans q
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

/-- The shadow of each context after the first `k` steps of a trace of A from `u₀`: a step of a context moves its
    shadow, and a crash starts every shadow anew. -/
noncomputable def shadowOf (code : Code) (u₀ : CSys) (tr : List (Option CEv × CSys)) : Nat → Ctx → Shadow Msg
  | 0, _ => Shadow.empty
  | k + 1, c =>
    match (tr[k]?).map Prod.fst with
    | some (some (.act c' r _ _ _ _ _)) =>
      if c' = c then
        let l := (preState u₀ tr k).ctl c
        let l' := (preState u₀ tr (k + 1)).ctl c
        match code.instr l.pc with
        | some ins =>
          let sh := (shadowOf code u₀ tr k c).step l.pc ins (code.joinAt l.pc) l'.lab l'.capLab
            (fun m => (l.msg m).toList)
            (match ins with
              | .take _ q => some (l.reg q, newestReceived (preState u₀ tr k).ref c (l.reg q))
              | _ => none)
            (ins.memWords (fun r => (l.cap r).loc) l.addr)
            (match ins with
              | .take _ q => ((newestReceived (preState u₀ tr k).ref c (l.reg q)).elim 0 Msg.label)
              | _ => 0)
            (match ins with
              | .free kk | .grant kk _ _ | .share kk _ | .quarantine kk | .revoke kk | .protect kk =>
                  cellLabel (preState u₀ tr k).ref (l.cap kk)
              | .preempt rr => ((preState u₀ tr k).ref.held (l.reg rr)).foldl
                  (fun a h => joinLabel a (cellLabel (preState u₀ tr k).ref h)) 0
              | _ => 0)
            ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64)
          match ins with
          | .alloc k size label kind _ _ exec =>
            match r with
            | some (.allocFail ..) => sh
            | _ =>
              let base := (l'.cap k).loc
              let sz := l.reg size
              if (preState u₀ tr k).ref.keeps c base sz label (kindOf kind) exec = false then
                sh.clearMem base sz
              else sh
          | .allocS k st size label kind _ _ exec =>
            match r with
            | some (.allocFail ..) => sh
            | _ =>
              let base := (l'.cap k).loc
              let sz := l.reg size
              if (preState u₀ tr k).ref.keeps c base sz label (kindOf kind) exec = false then
                sh.clearMem base sz
              else sh
          | .allocP _ _ _ label _ =>
            match r with
            | some (.alloc _ base sz ..) =>
              if (preState u₀ tr k).ref.keeps c base sz label .data false = false then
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
          { shC with shape := shC.shape ||| st.shapeContrib
                     shapeAns := shC.shapeAns ++ (shadowOf code u₀ tr k c').shapeAnsOf ins
                       (fun m => (((preState u₀ tr k).ctl c').msg m).toList) }
        | some st, none => { shC with shape := shC.shape ||| st.shapeContrib }
        | none, _ => shC
    | some (some (.env .crash)) =>
      (shadowOf code u₀ tr k c).keepDur (preState u₀ tr k).ref.inDurable
    | some (some (.glitch c' _ r _ _)) =>
      if c' = c then (shadowOf code u₀ tr k c).taintReg ⟨0, 0, 2 ^ 64⟩ r else shadowOf code u₀ tr k c
    | some (some (.env (.fault l _))) =>
      { shadowOf code u₀ tr k c with
        memAns := fun x => if x = l then [⟨0, 0, 2 ^ 64⟩] else (shadowOf code u₀ tr k c).memAns x }
    | some (some (.env st)) =>
      { shadowOf code u₀ tr k c with
        shape := (shadowOf code u₀ tr k c).shape ||| st.shapeContrib,
        shapeAns := if st.shapeContrib = 0 then (shadowOf code u₀ tr k c).shapeAns
          else (shadowOf code u₀ tr k c).shapeAns ++ (preState u₀ tr k).ref.lastTaken st.ctx }
    | _ => shadowOf code u₀ tr k c

/-- Flows through control in A: on every run, every effect of a context, with what it reads and its open control,
    stays within the level of those who observe it: a send within its channel, a question asked within level
    zero (every level sees it), a write, an end, an erasure, a narrowing, a wrap or a passing on of a handle
    within its cell (a write under a control above level zero only into a cell of the context's own domain,
    whose secrets erasure clears when the domain is left), a creation within the cell's label, a change of
    domain within the level of that domain, and a value a clock read carries the top bit (the ticks of
    every context are in it), and a start, a join, taking and releasing a lock, the end of a context and forcing one out
    only at
    level zero, with a course at level zero (no branch on data above it since the context started): they
    decide which contexts can act, and when, which every scheduler sees (it never runs a context that cannot
    act). -/
def FlowsKept (step : CSys → Option CEv → CSys → Prop) (code : Code) (level : Nat → Nat) (u₀ : CSys) : Prop :=
  ∀ tr, Trace step u₀ tr → ∀ k c r v d cell w rd ins, (tr[k]?).map Prod.fst = some (some (.act c r v d cell w rd)) →
    code.instr ((preState u₀ tr k).ctl c).pc = some ins →
    let u := preState u₀ tr k
    let l := u.ctl c
    let sh := (shadowOf code u₀ tr k c).at l.pc
    let lb := sh.inLab ins
    match ins with
    | .send qid payload label ch released _ => Flows (sh.sendLab qid payload label released (l.rel payload)) ch
    | .ask _ => (sh.course ||| lb) = 0
    | .alloc _ _ label .. => Flows (lb ||| u.ref.shapeLab) label
    | .allocS _ _ _ label .. => Flows (lb ||| u.ref.shapeLab) label
    | .allocP _ _ _ label _ => Flows (lb ||| u.ref.shapeLab) label
    | .store h .. | .swap _ h .. => Flows lb (cellLabel u.ref (l.cap h)) ∧
      (sh.ctlLab = 0 ∨ (u.ref.cells (l.cap h).loc).elim False fun cell =>
        cell.owner = u.ref.dom c ∧ cell.gen = (l.cap h).gen)
    | .free h | .quarantine h | .revoke h | .erase h | .persist h | .protect h
    | .grant h _ _ | .share h _ | .mac _ h .. => Flows lb (cellLabel u.ref (l.cap h))
    | .crypto h (some n) .. => Flows lb (cellLabel u.ref (l.cap h)) ∧ Flows lb (cellLabel u.ref (l.cap n))
    | .crypto h none .. => Flows lb (cellLabel u.ref (l.cap h))
    | .wrap h d => Flows lb (cellLabel u.ref (l.cap h)) ∧ Flows lb (cellLabel u.ref (l.cap d))
    | .switchDomain dm => Flows lb (level dm)
    | .spawn .. | .join _ | .lock .. | .unlock _ | .stop | .preempt _ => (sh.course ||| lb) = 0
    | _ => True

/-- Current answers in A: on every run, every answer an effect of a context depends on, through data or
    control, is the last answer its receiving context took for its question: no decision rests on a copy a
    newer take of that context replaced. An answer a foreign context took into the global shape answers is
    current exactly when it is that context's last take for its question (`takenBy`), and an own answer
    exactly when it is the acting context's, as before. -/
noncomputable def takenBy (code : Code) (u₀ : CSys) (tr : List (Option CEv × CSys)) (k : Nat) (c' : Ctx)
    (q : Nat) : Option Msg :=
  (shadowOf code u₀ tr k c').taken q

def AnswersCurrent (step : CSys → Option CEv → CSys → Prop) (code : Code) (u₀ : CSys) : Prop :=
  ∀ tr, Trace step u₀ tr → ∀ k c r v d cell w rd ins, (tr[k]?).map Prod.fst = some (some (.act c r v d cell w rd)) →
    code.instr ((preState u₀ tr k).ctl c).pc = some ins →
    ∀ m ∈ ((shadowOf code u₀ tr k c).at ((preState u₀ tr k).ctl c).pc).deps ins
      (fun r => (((preState u₀ tr k).ctl c).msg r).toList),
      ∃ c', takenBy code u₀ tr k c' m.qid = some m

end Gabbro.Core.Ref
