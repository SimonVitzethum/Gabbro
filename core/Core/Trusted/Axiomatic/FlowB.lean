module

public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Runs.Flow

/-
  Flow through control and the provenance of answers over the code of B, by the rules of A (`Runs.Flow`): a
  context of the program follows the code as `Visits` does, and its shadow follows with it; an answer is named
  by the index of its arrival.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The answer a take put into a message register: the question and the index of the arrival it took. -/
def tookB (t t' : TCtl) : Instr → Option (Nat × Option Nat)
  | .take m q => some (t.reg q, (t'.msg m).map Prod.fst)
  | _ => none

/-- The label of the answer a take put into a message register (zero when it took none), as A's `take`. -/
def tookLabB (t' : TCtl) : Instr → Nat
  | .take m _ => ((t'.msg m).map fun p => p.2.label).getD 0
  | _ => 0

/-- The label of the cell a free, grant, share, quarantine or revoke names, and for a preempt the labels of
    the cells of the handles that pass on, for the shape the shadow collects (zero for every other
    instruction). -/
def freeLabB (x : Execution) (i : Nat) (t : TCtl) : Instr → Nat
  | .free k | .grant k _ _ | .share k _ | .quarantine k | .revoke k | .protect k => x.createdLabelAt (t.cap k) i
  | .preempt r => (x.heldList (t.reg r) i).foldl (fun a h => joinLabel a (x.createdLabelAt h i)) 0
  | _ => 0

/-- The shape label an event contributes to the machine's memory shape: its `shape` field for the
    shape-carrying events, zero otherwise. -/
def Ev.shapeContrib : Ev → Nat
  | .alloc _ _ _ _ _ _ _ _ _ _ shp => shp
  | .free _ _ _ shp => shp
  | .grant _ _ _ _ shp => shp
  | .share _ _ _ shp => shp
  | .quarantine _ _ shp => shp
  | .revoke _ _ shp => shp
  | .protect _ _ shp => shp
  | .endCtx _ shp => shp
  | .switchDomain _ _ shp => shp
  | .preempt _ _ _ shp => shp
  | _ => 0

/-- The event carries a shape contribution. -/
def Ev.shapeCarrying : Ev → Bool
  | .alloc .. | .free .. | .grant .. | .share .. | .quarantine .. | .revoke .. | .protect .. | .endCtx ..
    | .switchDomain .. | .preempt .. => true
  | _ => false

/-- Index `j` is the last answer context `c'` took for question `q` before bound `i`: in `c'`'s
    visits of the code, the control reached before `c'`'s first event at or after `i` (every event
    of `c'` before `i` visited, none from `i` on) holds `j` in a message register for `q`, and no
    message register of that control holds a later take for `q`. A take writes the newest received
    index into its register, so the held indices for `q` grow with the takes: the greatest held
    index is the last take, as the shadow's `taken` map records along the same visits. -/
def TakenByB (x : Execution) (code : Code) (hw : Hw) (c' : Ctx) (q j i : Nat) : Prop :=
  ∃ evs u rest m, x.EventsOf c' evs ∧
    Visits x code hw c' (TCtl.init code c') evs u rest ∧
    (∀ p ∈ rest, i ≤ p.1) ∧ (∀ p ∈ evs, p.1 < i → p ∉ rest) ∧
    (u.msg m).map Prod.fst = some j ∧ (u.msg m).map (fun p => p.2.qid) = some q ∧
    ∀ m' idx msg', u.msg m' = some (idx, msg') → msg'.qid = q → idx ≤ j

open Classical in
/-- The indices of the answers context `ctx` took (and no later take for their question replaced
    before `j`) that arrived for `ctx` before `j`: only taken arrivals, judged by `TakenByB`
    against their receiving context, never every arrival. -/
noncomputable def recvIdxTo (x : Execution) (code : Code) (hw : Hw) (ctx j : Nat) : List Nat :=
  (List.range j).filterMap fun r => match x.event r with
    | some (.recv c' msg) =>
        if c' = ctx ∧ TakenByB x code hw c' msg.qid r j then some r else none
    | _ => none

open Classical in
/-- The size of the cell an erasure of handle `h` zeroes: its creation's size, or zero when no creation
    in `x` names that base and generation (then B zeroes nothing there). -/
noncomputable def Execution.eraseSize (x : Execution) (h : Handle) : Nat :=
  if hs : ∃ a size owner label kind purpose, x.Created a h.base size h.gen owner label kind purpose then
    Classical.choose (Classical.choose_spec hs)
  else 0

/-- Forget the answers of the words an instruction zeroes on B: an allocation's range, unless it keeps
    its contents (`KeepsAt`: it recreates the durable region exactly and the last cell there flows into
    it), and an erasure's range. -/
noncomputable def ShadowVisits.clearFor (x : Execution) (idx dm : Nat) (sh : Shadow Nat) (ins : Instr) (t t' : TCtl) :
    Shadow Nat :=
  match ins with
  | .alloc k size label kind _ _ exec =>
    let base := (t'.cap k).base
    let sz := t.reg size
    let owner := match x.event idx with
      | some (.alloc _ _ _ _ o _ _ _ _ _ _) => o
      | _ => dm
    let prev := ((List.range idx).filterMap (fun a => match x.event a with
      | some (.alloc _ b _ _ o l kk _ _ _ _) => if b == base then some (o, l, kk) else none
      | _ => none)).getLast?
    match x.durRegion, prev with
    | some (b, n), some (o', l', k') =>
      if b = base ∧ sz = n ∧ Flows l' label ∧ o' = owner ∧ k' = (cellKindOf kind).withExec exec then sh
      else sh.clearMem base sz
    | _, _ => sh.clearMem base sz
  | .allocS k st size label kind _ _ exec =>
    let base := (t'.cap k).base
    let sz := t.reg size
    let owner := match x.event idx with
      | some (.alloc _ _ _ _ o _ _ _ _ _ _) => o
      | _ => dm
    let prev := ((List.range idx).filterMap (fun a => match x.event a with
      | some (.alloc _ b _ _ o l kk _ _ _ _) => if b == base then some (o, l, kk) else none
      | _ => none)).getLast?
    match x.durRegion, prev with
    | some (b, n), some (o', l', k') =>
      if b = base ∧ sz = n ∧ Flows l' label ∧ o' = owner ∧ k' = (cellKindOf kind).withExec exec then sh
      else sh.clearMem base sz
    | _, _ => sh.clearMem base sz
  | .allocP k _ _ label _ =>
    let base := (t'.cap k).base
    let sz := match x.event idx with
      | some (.alloc _ _ s _ _ _ _ _ _ _ _) => s
      | _ => 0
    let owner := match x.event idx with
      | some (.alloc _ _ _ _ o _ _ _ _ _ _) => o
      | _ => dm
    let prev := ((List.range idx).filterMap (fun a => match x.event a with
      | some (.alloc _ b _ _ o l kk _ _ _ _) => if b == base then some (o, l, kk) else none
      | _ => none)).getLast?
    match x.durRegion, prev with
    | some (b, n), some (o', l', k') =>
      if b = base ∧ sz = n ∧ Flows l' label ∧ o' = owner ∧ k' = (cellKindOf 0).withExec false then sh
      else sh.clearMem base sz
    | _, _ => sh.clearMem base sz
  | .erase k => sh.clearMem (t.cap k).base (x.eraseSize (t.cap k))
  | _ => sh

/-- Plant the memory faults at event indices below `upto` that no earlier step has planted, and fold
    every foreign shape-carrying event below `upto` into the shadow's global shape (its own steps fold
    their contributions through `Shadow.step`): a faulted word carries the phantom answer `x.size`
    (past the last event, so no take produced it and no taken index equals it), until a store, an
    allocation or an erasure writes the word again. A foreign event's shape answers are the answers its
    context took before it and no later take of that context replaced (an outside party's grant, share or
    allocation contributes its clearance label and those taken answers of the party). -/
noncomputable def Shadow.plantTo (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (upto : Nat) (sh : Shadow Nat) :
    Shadow Nat :=
  ((List.range upto).foldl (fun sh j =>
    if sh.faultsTo ≤ j then
      (match x.event j with
       | some (.fault l _) =>
           { sh with memAns := fun w => if w = l then [x.size] else sh.memAns w, faultsTo := j + 1 }
       | some e =>
           if e.shapeCarrying && decide (e.ctx ≠ c) then
             { sh with faultsTo := j + 1, shape := sh.shape ||| e.shapeContrib,
                       shapeAns := sh.shapeAns ++ recvIdxTo x code hw e.ctx j }
           else { sh with faultsTo := j + 1 }
       | none => { sh with faultsTo := j + 1 })
    else sh) sh)

def Shadow.applyFaults (x : Execution) (upto : Nat) (sh : Shadow Nat) : Shadow Nat :=
  ((List.range upto).foldl (fun sh j =>
    if sh.faultsTo ≤ j then
      (match x.event j with
       | some (.fault l _) => { sh with memAns := fun w => if w = l then [x.size] else sh.memAns w, faultsTo := j + 1 }
       | _ => { sh with faultsTo := j + 1 })
    else sh) sh)

/-- `clearFor` at an emitting step: an allocation that failed zeroes nothing, so only an event that
    allocates or erases clears. -/
noncomputable def ShadowVisits.clearForEv (x : Execution) (idx dm : Nat) (sh : Shadow Nat) (e : Ev) (ins : Instr) (t t'
  : TCtl) :
    Shadow Nat :=
  match e with
  | .alloc .. => ShadowVisits.clearFor x idx dm sh ins t t'
  | .erase .. => ShadowVisits.clearFor x idx dm sh ins t t'
  | _ => sh

/-- `Visits` with the shadow of the context: an instruction moves the shadow as in A (with the memory faults
    before it planted first), a crash starts it anew. -/
inductive ShadowVisits (x : Execution) (code : Code) (hw : Hw) (c : Ctx) :
    TCtl → Shadow Nat → List (Nat × Ev) → TCtl → Shadow Nat → List (Nat × Ev) → Prop where
  | here {t : TCtl} {sh : Shadow Nat} {evs : List (Nat × Ev)} :
      Thread x code hw c t evs → ShadowVisits x code hw c t sh evs t sh evs
  | silent {t t' u : TCtl} {sh sh' : Shadow Nat} {ins : Instr} {evs rest : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins → Silent x hw.hash c (nextIndex x evs) (t.atJoin code.joinAt) ins t' →
      x.DomainAt c (nextIndex x evs) dm →
      ShadowVisits x code hw c { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ }
        (ShadowVisits.clearFor x (nextIndex x evs) dm ((Shadow.plantTo x code hw c (nextIndex x evs) sh).step t.pc ins
          (code.joinAt t.pc) t'.lab t'.capLab (fun m => ((t.msg m).map Prod.fst).toList) (tookB t t' ins)
          (ins.memWords (fun r => (t.cap r).base) t.addr) (tookLabB t' ins)
          (freeLabB x (nextIndex x evs) t ins) (x.size + 1) (2 ^ 64)) ins t t')
        evs u sh' rest →
      ShadowVisits x code hw c t sh evs u sh' rest
  | emit {t t' u : TCtl} {sh sh' : Shadow Nat} {ins : Instr} {i : Nat} {e : Ev} {evs rest : List (Nat × Ev)}
      (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins →
      Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i (t.atJoin code.joinAt) ins e t' → x.DomainAt c i dm →
      ShadowVisits x code hw c { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ }
        (ShadowVisits.clearForEv x i dm ((Shadow.plantTo x code hw c i sh).step t.pc ins (code.joinAt t.pc)
          t'.lab t'.capLab (fun m =>
          ((t.msg m).map Prod.fst).toList) (tookB t t' ins)
          (ins.memWords (fun r => (t.cap r).base) t.addr) (tookLabB t' ins) (freeLabB x i t ins)
          (x.size + 1) (2 ^ 64)) e ins t t')
        evs u sh' rest →
      ShadowVisits x code hw c t sh ((i, e) :: evs) u sh' rest
  | tick {t u : TCtl} {sh sh' : Shadow Nat} {p : Pending} {i : Nat} {evs rest : List (Nat × Ev)} :
      t.owed = some p → p.ticked = false → x.uarchAt i p.cell = p.w →
      ShadowVisits x code hw c { t with owed := some { p with ticked := true } } sh evs u sh' rest →
      ShadowVisits x code hw c t sh ((i, .tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs) u sh' rest
  | touch {t u : TCtl} {sh sh' : Shadow Nat} {p : Pending} {i : Nat} {evs rest : List (Nat × Ev)} :
      t.owed = some p → p.ticked = true → ShadowVisits x code hw c { t with owed := none } sh evs u sh' rest →
      ShadowVisits x code hw c t sh ((i, .touch c p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) u sh'
        rest
  | spec {t u : TCtl} {sh sh' : Shadow Nat} {i pc n w ds : Nat} {sc : List TChoice} {evs rest : List (Nat × Ev)}
      (dm : Nat) :
      t.owed = none → x.DomainAt c i dm → pc = t.pc →
      TransientB x code hw c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc →
      ShadowVisits x code hw c t sh evs u sh' rest →
      ShadowVisits x code hw c t sh ((i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs) u sh' rest
  | answer {t u : TCtl} {sh sh' : Shadow Nat} {i : Nat} {m : Message} {evs rest : List (Nat × Ev)} :
      ShadowVisits x code hw c t sh evs u sh' rest → ShadowVisits x code hw c t sh ((i, .recv c m) :: evs) u sh' rest
  | crash {t u : TCtl} {sh sh' : Shadow Nat} {i : Nat} {evs rest : List (Nat × Ev)} :
      ShadowVisits x code hw c (TCtl.init code c) (sh.keepDur fun l => match x.durRegion with
        | some (b, n) => decide (b ≤ l ∧ l < b + n)
        | none => false) evs u sh' rest →
      ShadowVisits x code hw c t sh ((i, .crash) :: evs) u sh' rest
  | glitch {t u : TCtl} {sh sh' : Shadow Nat} {i : Nat} {r : Reg} {v : Nat} {h : Handle}
      {evs rest : List (Nat × Ev)} :
      hw.cpuFaults = true → t.owed = none →
      ShadowVisits x code hw c { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q }
        (sh.taintReg x.size r) evs u sh' rest →
      ShadowVisits x code hw c t sh ((i, .glitch c t.pc r v h) :: evs) u sh' rest
  | stopCrash {t u : TCtl} {sh sh' : Shadow Nat} {i k : Nat} {evs rest rest' : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → StopTail x hw c dm t evs →
      ShadowVisits x code hw c (TCtl.init code c) (sh.keepDur fun l => match x.durRegion with
        | some (b, n) => decide (b ≤ l ∧ l < b + n)
        | none => false) rest u sh' rest' →
      ShadowVisits x code hw c t sh ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, .crash) :: rest)) u sh' rest'

/-- Flows through control in B, as in A: wherever a context of the program executes an effect in an execution in
    `E`, the effect, with what it reads and its open control, stays within the level of those who see it
    (a start, a join, taking and releasing a lock, the end of a context and forcing one out only at level zero
    with a course at level zero, as in A: they decide which contexts can act, and when). -/
def FlowsKeptB (E : Execution → Prop) (code : Code) (hw : Hw) (outside : Ctx → Bool) (level : Nat → Nat) : Prop :=
  (∀ x, E x → ∀ c evs u sh i e rest ins w t', outside c = false → x.EventsOf c evs →
    ShadowVisits x code hw c (TCtl.init code c) Shadow.empty evs u sh ((i, e) :: rest) → u.owed = none →
    code.instr u.pc = some ins → Emits x hw (fun ins' => hw.dur ins' w (u.view ins')) c i u ins e t' →
    match ins with
    | .send qid payload label ch released _ => Flows ((sh.at u.pc).sendLab qid payload label released (u.rel payload))
      ch
    | .ask _ => ((sh.at u.pc).course ||| (sh.at u.pc).inLab ins) = 0
    | .alloc _ _ label .. => Flows ((sh.at u.pc).inLab ins ||| x.shapeAt i) label
    | .allocS _ _ _ label .. => Flows ((sh.at u.pc).inLab ins ||| x.shapeAt i) label
    | .allocP _ _ _ label _ => Flows ((sh.at u.pc).inLab ins ||| x.shapeAt i) label
    | .store h .. | .swap _ h .. =>
      (∀ lb, x.CellLabel i (u.cap h) lb → Flows ((sh.at u.pc).inLab ins) lb) ∧
      ((sh.at u.pc).ctlLab = 0 ∨
        (∃ a size o lb kind purpose, x.Created a (u.cap h).base size (u.cap h).gen o lb kind purpose) ∧
        ∀ a size o lb kind purpose d, x.Created a (u.cap h).base size (u.cap h).gen o lb kind purpose →
          x.DomainAt c i d → o = d)
    | .free h | .quarantine h | .revoke h | .erase h | .persist h | .protect h
    | .grant h _ _ | .share h _ | .mac _ h .. =>
      ∀ lb, x.CellLabel i (u.cap h) lb → Flows ((sh.at u.pc).inLab ins) lb
    | .crypto h (some n) .. => (∀ lb, x.CellLabel i (u.cap h) lb → Flows ((sh.at u.pc).inLab ins) lb) ∧
      ∀ lb, x.CellLabel i (u.cap n) lb → Flows ((sh.at u.pc).inLab ins) lb
    | .crypto h none .. => ∀ lb, x.CellLabel i (u.cap h) lb → Flows ((sh.at u.pc).inLab ins) lb
    | .wrap h d => (∀ lb, x.CellLabel i (u.cap h) lb → Flows ((sh.at u.pc).inLab ins) lb) ∧
      ∀ lb, x.CellLabel i (u.cap d) lb → Flows ((sh.at u.pc).inLab ins) lb
    | .switchDomain dm => Flows ((sh.at u.pc).inLab ins) (level dm)
    | .spawn .. | .join _ | .lock .. | .unlock _ | .stop | .preempt _ =>
      ((sh.at u.pc).course ||| (sh.at u.pc).inLab ins) = 0
    | _ => True) ∧
  ∀ x, E x → ∀ c evs u sh i rest shp, outside c = false → x.EventsOf c evs →
    ShadowVisits x code hw c (TCtl.init code c) Shadow.empty evs u sh ((i, .endCtx c shp) :: rest) → u.owed = none →
    code.instr u.pc = some .stop → ((sh.at u.pc).course ||| (sh.at u.pc).inLab .stop) = 0

/-- Current answers in B, as in A; the clock's timeline phantom (`x.size + 1`) is current itself. An
    answer is current when it is the last answer its receiving context took for its question before the
    effect (`TakenByB`); for the acting context that is the shadow's own last take along these visits,
    for a foreign context (whose answers the global shape answers carry) its own last take in its visits. -/
def AnswersCurrentB (E : Execution → Prop) (code : Code) (hw : Hw) (outside : Ctx → Bool) : Prop :=
  (∀ x, E x → ∀ c evs u sh i e rest ins w t', outside c = false → x.EventsOf c evs →
    ShadowVisits x code hw c (TCtl.init code c) Shadow.empty evs u sh ((i, e) :: rest) → u.owed = none →
    code.instr u.pc = some ins → Emits x hw (fun ins' => hw.dur ins' w (u.view ins')) c i u ins e t' →
    ∀ j ∈ (sh.at u.pc).deps ins (fun m => ((u.msg m).map Prod.fst).toList),
      j = x.size + 1 ∨ ∃ c' msg, x.event j = some (.recv c' msg) ∧ TakenByB x code hw c' msg.qid j i) ∧
  ∀ x, E x → ∀ c evs u sh i rest shp, outside c = false → x.EventsOf c evs →
    ShadowVisits x code hw c (TCtl.init code c) Shadow.empty evs u sh ((i, .endCtx c shp) :: rest) → u.owed = none →
    code.instr u.pc = some .stop →
    ∀ j ∈ (sh.at u.pc).deps .stop (fun m => ((u.msg m).map Prod.fst).toList),
      j = x.size + 1 ∨ ∃ c' msg, x.event j = some (.recv c' msg) ∧ TakenByB x code hw c' msg.qid j i

end Gabbro.Core.Axiomatic
