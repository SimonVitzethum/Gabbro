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

/-- The label of the cell a free, grant, share, quarantine or revoke names, and for a preempt the labels of the cells of
    the handles that pass on, for the shape the shadow collects (zero for every other instruction). -/
def freeLabB (x : Execution) (i : Nat) (t : TCtl) : Instr → Nat
  | .free k | .grant k _ _ | .share k _ | .quarantine k | .revoke k | .protect k => x.createdLabelAt (t.cap k) i
  | .preempt r => (x.heldList (t.reg r) i).foldl (fun a h => joinLabel a (x.createdLabelAt h i)) 0
  | _ => 0

/-- The shape label an event contributes to the machine's memory shape: its `shape` field for the
    shape-carrying events, zero otherwise. -/
def Ev.shapeContrib : Ev → Nat
  | .alloc _ _ _ _ _ _ _ _ _ _ shp | .allocFresh _ _ _ _ _ _ _ _ _ _ shp _ => shp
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

/-- The event is one of an instruction that asks for or changes the memory shape: a refused allocation adds no label,
    yet its answers, as in A. -/
def Ev.shapeCarrying : Ev → Bool
  | .alloc .. | .allocFresh .. | .allocFail .. | .free .. | .grant .. | .share .. | .quarantine .. | .revoke ..
    | .protect .. | .endCtx .. | .switchDomain .. | .preempt .. => true
  | _ => false

/-- The `taken` map of `Shadow.step` over one instruction of B, as a function of the map before it:
    a take overwrites the entry for its question (with `none` when it took no answer), a clock takes
    the timeline phantom, every other instruction (a domain switch included) keeps it. -/
def takenStepB (x : Execution) (tk : Nat → Option Nat) (ins : Instr) (t t' : TCtl) : Nat → Option Nat :=
  match ins with
  | .take m q => fun qq => if qq = t.reg q then (t'.msg m).map Prod.fst else tk qq
  | .clock _ => fun qq => if qq = 2 ^ 64 then some (x.size + 1) else tk qq
  | _ => tk

/-- `Visits` with the `taken` map of the shadow: an instruction moves the map by `takenStepB`, a crash
    starts it anew (as `Shadow.keepDur` does), every other step keeps it, the end of the context too: as in A,
    an ended context took last what it took last. -/
inductive TakenVisitsB (x : Execution) (code : Code) (hw : Hw) (c : Ctx) :
    TCtl → (Nat → Option Nat) → List (Nat × Ev) → TCtl → (Nat → Option Nat) → List (Nat × Ev) → Prop where
  | here {t : TCtl} {tk : Nat → Option Nat} {evs : List (Nat × Ev)} :
      Thread x code hw c t evs → TakenVisitsB x code hw c t tk evs t tk evs
  | silent {t t' u : TCtl} {tk tk' tk'' : Nat → Option Nat} {ins : Instr} {evs rest : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins → Silent x hw.hash c (nextIndex x evs) (t.atJoin code.joinAt) ins t' →
      x.DomainAt c (nextIndex x evs) dm →
      x.uarchAt (nextIndex x evs) (hw.timingCell dm) = w → tk' = takenStepB x tk ins t t' →
      TakenVisitsB x code hw c { t' with owed := some ⟨ins, t.view x (nextIndex x evs) ins, t.touchOf x (nextIndex x
        evs) t' ins, hw.timingCell dm, w, false⟩ }
        tk' evs u tk'' rest →
      TakenVisitsB x code hw c t tk evs u tk'' rest
  | emit {t t' u : TCtl} {tk tk' tk'' : Nat → Option Nat} {ins : Instr} {i : Nat} {e : Ev}
      {evs rest : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins →
      Emits x hw (fun ins' => hw.dur ins' w (t.view x i ins')) c i (t.atJoin code.joinAt) ins e t' → x.DomainAt c i dm →
      x.uarchAt i (hw.timingCell dm) = w →
      tk' = takenStepB x tk ins t t' →
      TakenVisitsB x code hw c { t' with owed := some ⟨ins, t.view x i ins, t.touchOf x i t' ins, hw.timingCell dm, w,
        false⟩ }
        tk' evs u tk'' rest →
      TakenVisitsB x code hw c t tk ((i, e) :: evs) u tk'' rest
  | tick {t u : TCtl} {tk tk' : Nat → Option Nat} {p : Pending} {i : Nat} {evs rest : List (Nat × Ev)} :
      t.owed = some p → p.ticked = false →
      TakenVisitsB x code hw c { t with owed := some { p with ticked := true } } tk evs u tk' rest →
      TakenVisitsB x code hw c t tk ((i, .tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs) u tk' rest
  | touch {t u : TCtl} {tk tk' : Nat → Option Nat} {p : Pending} {i : Nat} {evs rest : List (Nat × Ev)} :
      t.owed = some p → p.ticked = true → TakenVisitsB x code hw c { t with owed := none } tk evs u tk' rest →
      TakenVisitsB x code hw c t tk ((i, .touch c p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) u tk'
        rest
  | spec {t u : TCtl} {tk tk' : Nat → Option Nat} {i pc n w ds : Nat} {sc : List TChoice} {evs rest : List (Nat × Ev)}
      (dm : Nat) :
      t.owed = none → x.DomainAt c i dm → pc = t.pc →
      TransientB x code hw c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc →
      TakenVisitsB x code hw c t tk evs u tk' rest →
      TakenVisitsB x code hw c t tk ((i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs) u tk' rest
  | answer {t u : TCtl} {tk tk' : Nat → Option Nat} {i : Nat} {m : Message} {evs rest : List (Nat × Ev)} :
      TakenVisitsB x code hw c t tk evs u tk' rest →
      TakenVisitsB x code hw c t tk ((i, .recv c m) :: evs) u tk' rest
  | crash {t t0 u : TCtl} {tk tk' : Nat → Option Nat} {i : Nat} {e : Ev} {evs rest : List (Nat × Ev)} :
      e = .crash ∨ e = .crashWarm → RestartTCtlOk code c t0 →
      TakenVisitsB x code hw c t0 (fun _ => none) evs u tk' rest →
      TakenVisitsB x code hw c t tk ((i, e) :: evs) u tk' rest
  | glitch {t u : TCtl} {tk tk' : Nat → Option Nat} {i : Nat} {r : Reg} {v : Nat} {h : Handle}
      {evs rest : List (Nat × Ev)} :
      hw.cpuFaults = true → t.owed = none →
      TakenVisitsB x code hw c { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q }
        tk evs u tk' rest →
      TakenVisitsB x code hw c t tk ((i, .glitch c t.pc r v h) :: evs) u tk' rest
  | glitchPc {t u : TCtl} {tk tk' : Nat → Option Nat} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {npc : Nat}
      {evs rest : List (Nat × Ev)} :
      hw.cpuFaults = true → t.owed = none → npc < 2 ^ 64 →
      TakenVisitsB x code hw c { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q, pc := npc }
        tk evs u tk' rest →
      TakenVisitsB x code hw c t tk ((i, .glitchPc c t.pc r v h npc) :: evs) u tk' rest
  | stopCrash {t t0 u : TCtl} {tk tk' : Nat → Option Nat} {i k : Nat} {e : Ev}
      {evs rest rest' : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm i t evs →
      e = .crash ∨ e = .crashWarm → RestartTCtlOk code c t0 →
      TakenVisitsB x code hw c t0 (fun _ => none) rest u tk' rest' →
      TakenVisitsB x code hw c t tk ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) ::
        (evs ++ (k, e) :: rest)) u tk' rest'
  | ended {t : TCtl} {tk : Nat → Option Nat} {i : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm i t evs →
      TakenVisitsB x code hw c t tk ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ rest)) t tk rest

/-- Index `j` is the last answer context `c'` took for question `q` before bound `i`, symmetrically
    to A (`takenBy`): a program context's is the `taken` map its visits reach before `i` (every event
    of `c'` before `i` visited, none from `i` on; only the last take per question counts, an empty one leaving none, and
    a domain switch keeps it); an outside context takes nothing, so its last answer is its
    newest receive for `q` before `i`, no crash between (`¬x.CrashBetween j i`): `j` names that receive. -/
def TakenByB (x : Execution) (code : Code) (hw : Hw) (outside : Ctx → Bool) (c' : Ctx) (q j i : Nat) :
    Prop :=
  (outside c' = true ∧ j < i ∧ ∃ msg, x.event j = some (.recv c' msg) ∧ msg.qid = q ∧
    ¬ x.CrashBetween j i ∧ ∀ r msg', r < i → x.event r = some (.recv c' msg') → msg'.qid = q → r ≤ j) ∨
  (outside c' = false ∧ j < i ∧ ∃ evs t0 u rest tk, x.EventsOf c' evs ∧
    RestartTCtlOk code c' t0 ∧ TakenVisitsB x code hw c' t0 (fun _ => none) evs u tk rest ∧
    (∀ p ∈ rest, i ≤ p.1) ∧ (∀ p ∈ evs, p ∉ rest → p.1 < i) ∧ tk q = some j)

open Classical in
/-- The indices of the answers context `ctx` took (and no later take for their question replaced
    before `j`) that arrived for `ctx` before `j`: only taken arrivals, judged by `TakenByB`
    against their receiving context, never every arrival. -/
noncomputable def recvIdxTo (x : Execution) (code : Code) (hw : Hw) (outside : Ctx → Bool) (ctx j : Nat) :
    List Nat :=
  (List.range j).filterMap fun r => match x.event r with
    | some (.recv c' msg) =>
        if c' = ctx ∧ TakenByB x code hw outside c' msg.qid r j then some r else none
    | _ => none

open Classical in
/-- The size of the cell an erasure of handle `h` zeroes: its creation's size, or zero when no creation
    in `x` names that base and generation (then B zeroes nothing there). -/
noncomputable def Execution.eraseSize (x : Execution) (h : Handle) : Nat :=
  if hs : ∃ a size owner label kind purpose, x.Created a h.base size h.gen owner label kind purpose then
    Classical.choose (Classical.choose_spec hs)
  else 0

/-- Forget the answers of the words an instruction zeroes on B: an allocation's range, unless it keeps
    its contents (`KeepsAt`: it creates the durable region exactly and the last cell there, if any, flows into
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
    let prev := ((List.range idx).filter fun a => allocAt base (x.event a)).getLast?.bind fun a => allocKey (x.event a)
    match x.durRegion with
    | some (b, n) => if b = base ∧ sz = n ∧ prev.all fun p => decide (Flows p.1 label ∧ p.2.1 = owner ∧
        p.2.2 = (cellKindOf kind).withExec exec) then sh else sh.clearMem base sz
    | none => sh.clearMem base sz
  | .allocS k st size label kind _ _ exec =>
    let base := (t'.cap k).base
    let sz := t.reg size
    let owner := match x.event idx with
      | some (.alloc _ _ _ _ o _ _ _ _ _ _) => o
      | _ => dm
    let prev := ((List.range idx).filter fun a => allocAt base (x.event a)).getLast?.bind fun a => allocKey (x.event a)
    match x.durRegion with
    | some (b, n) => if b = base ∧ sz = n ∧ prev.all fun p => decide (Flows p.1 label ∧ p.2.1 = owner ∧
        p.2.2 = (cellKindOf kind).withExec exec) then sh else sh.clearMem base sz
    | none => sh.clearMem base sz
  | .allocP k _ _ label use =>
    let base := (t'.cap k).base
    let sz := match x.event idx with
      | some (.alloc _ _ s _ _ _ _ _ _ _ _) => s
      | _ => 0
    let owner := match x.event idx with
      | some (.alloc _ _ _ _ o _ _ _ _ _ _) => o
      | _ => dm
    let prev := ((List.range idx).filter fun a => allocAt base (x.event a)).getLast?.bind fun a => allocKey (x.event a)
    match x.durRegion with
    | some (b, n) => if b = base ∧ sz = n ∧ prev.all fun p => decide (Flows p.1 label ∧ p.2.1 = owner ∧
        p.2.2 = (cellKindOf use.kind).withExec false) then sh else sh.clearMem base sz
    | none => sh.clearMem base sz
  | .erase k => sh.clearMem (t.cap k).base (x.eraseSize (t.cap k))
  | _ => sh

/-- Plant the memory faults at event indices below `upto` that no earlier step has planted, and fold
    every foreign shape-carrying event below `upto` into the shadow's global shape (its own steps fold
    their contributions through `Shadow.step`): a faulted word carries the phantom answer `x.size`
    (past the last event, so no take produced it and no taken index equals it), until a store, an
    allocation or an erasure writes the word again. A foreign event's shape answers are the answers its
    context took before it and no later take of that context replaced. As in A, an outside party's event adds the
    party's answers only when it adds a label (its clearance), and an event of a context of the program always does. -/
noncomputable def Shadow.plantTo (x : Execution) (code : Code) (hw : Hw) (outside : Ctx → Bool) (c : Ctx)
    (upto : Nat) (sh : Shadow Nat) :
    Shadow Nat :=
  ((List.range upto).foldl (fun sh j =>
    if sh.faultsTo ≤ j then
      (match x.event j with
       | some (.fault l _) =>
           { sh with memAns := fun w => if w = l then [x.size] else sh.memAns w, faultsTo := j + 1 }
       | some e =>
           if e.shapeCarrying && decide (e.ctx ≠ c) then
             { sh with faultsTo := j + 1, shape := sh.shape ||| e.shapeContrib,
                       shapeAns := if outside e.ctx = true ∧ e.shapeContrib = 0 then sh.shapeAns
                         else sh.shapeAns ++ recvIdxTo x code hw outside e.ctx j }
           else { sh with faultsTo := j + 1 }
       | none => { sh with faultsTo := j + 1 })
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

/-- `Visits` with the shadow of the context: an instruction moves the shadow as in A (with what came before it
    planted first), a crash starts it anew (what came before the crash planted first, so nothing of it is after). -/
inductive ShadowVisits (x : Execution) (code : Code) (hw : Hw) (outside : Ctx → Bool) (c : Ctx) :
    TCtl → Shadow Nat → List (Nat × Ev) → TCtl → Shadow Nat → List (Nat × Ev) → Prop where
  | here {t : TCtl} {sh : Shadow Nat} {evs : List (Nat × Ev)} :
      Thread x code hw c t evs → ShadowVisits x code hw outside c t sh evs t sh evs
  | silent {t t' u : TCtl} {sh sh' : Shadow Nat} {ins : Instr} {evs rest : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins → Silent x hw.hash c (nextIndex x evs) (t.atJoin code.joinAt) ins t' →
      x.DomainAt c (nextIndex x evs) dm → x.uarchAt (nextIndex x evs) (hw.timingCell dm) = w →
      ShadowVisits x code hw outside c
        { t' with owed := some ⟨ins, t.view x (nextIndex x evs) ins, t.touchOf x (nextIndex x evs) t' ins,
          hw.timingCell dm, w, false⟩ }
        (ShadowVisits.clearFor x (nextIndex x evs) dm
          ((Shadow.plantTo x code hw outside c (nextIndex x evs) sh).step t.pc ins
          (code.joinAt t.pc) t'.lab t'.capLab (fun m => ((t.msg m).map Prod.fst).toList) (tookB t t' ins)
          (ins.memWords (fun r => (t.cap r).base) t.addr)
          (freeLabB x (nextIndex x evs) t ins) (x.size + 1) (2 ^ 64)) ins t t')
        evs u sh' rest →
      ShadowVisits x code hw outside c t sh evs u sh' rest
  | emit {t t' u : TCtl} {sh sh' : Shadow Nat} {ins : Instr} {i : Nat} {e : Ev} {evs rest : List (Nat × Ev)}
      (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins →
      Emits x hw (fun ins' => hw.dur ins' w (t.view x i ins')) c i (t.atJoin code.joinAt) ins e t' → x.DomainAt c i dm →
      x.uarchAt i (hw.timingCell dm) = w →
      ShadowVisits x code hw outside c
        { t' with owed := some ⟨ins, t.view x i ins, t.touchOf x i t' ins, hw.timingCell dm, w, false⟩ }
        (ShadowVisits.clearForEv x i dm ((Shadow.plantTo x code hw outside c i sh).step t.pc ins (code.joinAt t.pc)
          t'.lab t'.capLab (fun m =>
          ((t.msg m).map Prod.fst).toList) (tookB t t' ins)
          (ins.memWords (fun r => (t.cap r).base) t.addr) (freeLabB x i t ins)
          (x.size + 1) (2 ^ 64)) e ins t t')
        evs u sh' rest →
      ShadowVisits x code hw outside c t sh ((i, e) :: evs) u sh' rest
  | tick {t u : TCtl} {sh sh' : Shadow Nat} {p : Pending} {i : Nat} {evs rest : List (Nat × Ev)} :
      t.owed = some p → p.ticked = false →
      ShadowVisits x code hw outside c { t with owed := some { p with ticked := true } } sh evs u sh' rest →
      ShadowVisits x code hw outside c t sh
        ((i, .tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs) u sh' rest
  | touch {t u : TCtl} {sh sh' : Shadow Nat} {p : Pending} {i : Nat} {evs rest : List (Nat × Ev)} :
      t.owed = some p → p.ticked = true → ShadowVisits x code hw outside c { t with owed := none } sh evs u sh' rest →
      ShadowVisits x code hw outside c t sh
        ((i, .touch c p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) u sh'
        rest
  | spec {t u : TCtl} {sh sh' : Shadow Nat} {i pc n w ds : Nat} {sc : List TChoice} {evs rest : List (Nat × Ev)}
      (dm : Nat) :
      t.owed = none → x.DomainAt c i dm → pc = t.pc →
      TransientB x code hw c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc →
      ShadowVisits x code hw outside c t sh evs u sh' rest →
      ShadowVisits x code hw outside c t sh ((i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs) u sh' rest
  | answer {t u : TCtl} {sh sh' : Shadow Nat} {i : Nat} {m : Message} {evs rest : List (Nat × Ev)} :
      ShadowVisits x code hw outside c t sh evs u sh' rest →
        ShadowVisits x code hw outside c t sh ((i, .recv c m) :: evs) u sh' rest
  | crash {t t0 u : TCtl} {sh sh' : Shadow Nat} {i : Nat} {e : Ev} {evs rest : List (Nat × Ev)} :
      e = .crash ∨ e = .crashWarm → RestartTCtlOk code c t0 →
      ShadowVisits x code hw outside c t0 ((Shadow.plantTo x code hw outside c i sh).keepDur
        (fun l => match x.durRegion with
        | some (b, n) => decide (b ≤ l ∧ l < b + n)
        | none => false) t0.lab t0.capLab) evs u sh' rest →
      ShadowVisits x code hw outside c t sh ((i, e) :: evs) u sh' rest
  | glitch {t u : TCtl} {sh sh' : Shadow Nat} {i : Nat} {r : Reg} {v : Nat} {h : Handle}
      {evs rest : List (Nat × Ev)} :
      hw.cpuFaults = true → t.owed = none →
      ShadowVisits x code hw outside c { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q }
        (sh.taintReg x.size r) evs u sh' rest →
      ShadowVisits x code hw outside c t sh ((i, .glitch c t.pc r v h) :: evs) u sh' rest
  | glitchPc {t u : TCtl} {sh sh' : Shadow Nat} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {npc : Nat}
      {evs rest : List (Nat × Ev)} :
      hw.cpuFaults = true → t.owed = none → npc < 2 ^ 64 →
      ShadowVisits x code hw outside c { t.put r v (t.lab r) with
        cap := fun q => if q = r then h else t.cap q, pc := npc }
        (sh.taintReg x.size r) evs u sh' rest →
      ShadowVisits x code hw outside c t sh ((i, .glitchPc c t.pc r v h npc) :: evs) u sh' rest
  | stopCrash {t t0 u : TCtl} {sh sh' : Shadow Nat} {i k : Nat} {e : Ev}
      {evs rest rest' : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm i t evs →
      e = .crash ∨ e = .crashWarm → RestartTCtlOk code c t0 →
      ShadowVisits x code hw outside c t0 ((Shadow.plantTo x code hw outside c k sh).keepDur
        (fun l => match x.durRegion with
        | some (b, n) => decide (b ≤ l ∧ l < b + n)
        | none => false) t0.lab t0.capLab) rest u sh' rest' →
      ShadowVisits x code hw outside c t sh
        ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, e) :: rest)) u sh' rest'

/-- Flows through control in B, as in A: wherever a context of the program executes an effect in an execution in
    `E`, the effect, with what it reads and its open control, stays within the level of those who see it
    (a start, a join, taking and releasing a lock, the end of a context and forcing one out only at level zero
    with a course at level zero, as in A: they decide which contexts can act, and when). -/
def FlowsWithinB (E : Execution → Prop) (code : Code) (hw : Hw) (outside : Ctx → Bool) (level chan : Nat → Nat) :
    Prop :=
  (∀ x, E x → ∀ c evs t0 u sh i e rest ins w t', outside c = false → x.EventsOf c evs → RestartTCtlOk code c t0 →
    ShadowVisits x code hw outside c t0 (.start t0.lab t0.capLab) evs u sh ((i, e) :: rest) → u.owed = none →
    code.instr u.pc = some ins →
    Emits x hw (fun ins' => hw.dur ins' w (u.view x i ins')) c i (u.atJoin code.joinAt) ins e t' →
    match ins with
    | .send qid payload label ch released _ => Flows ((sh.at u.pc).sendLab qid payload label released (u.rel payload))
      (chan ch)
    | .ask _ => ((sh.at u.pc).course ||| (sh.at u.pc).inLab ins) = 0
    | .alloc _ _ label .. => Flows ((sh.at u.pc).inLab ins ||| x.roomAt hw i) label
    | .allocS _ _ _ label .. => Flows ((sh.at u.pc).inLab ins ||| x.roomAt hw i) label
    | .allocP _ _ _ label _ => Flows ((sh.at u.pc).inLab ins ||| x.shapeAt i) label
    | .store h .. | .rmw _ _ h .. =>
      (∀ lb, x.CellLabel i (u.cap h) lb → Flows ((sh.at u.pc).inLab ins) lb ∧
        ins.ExchangeOpen (sh.at u.pc).course lb) ∧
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
    | .const .. | .arith .. | .jump _ | .branch .. | .load .. | .fence _ | .take .. | .pick .. | .clock _ | .ctEq ..
    | .mark _ | .require _ | .assert _ | .msgPayload .. | .msgPresent .. | .hash .. | .flushTiming => True) ∧
  ∀ x, E x → ∀ c evs t0 u sh i rest shp, outside c = false → x.EventsOf c evs → RestartTCtlOk code c t0 →
    ShadowVisits x code hw outside c t0 (.start t0.lab t0.capLab) evs u sh
      ((i, .endCtx c shp) :: rest) → u.owed = none →
    code.instr u.pc = some .stop → ((sh.at u.pc).course ||| (sh.at u.pc).inLab .stop) = 0

/-- The effects of B stay within their levels, and the text writes every register before it reads it, as in A. -/
def FlowsKeptB (E : Execution → Prop) (code : Code) (hw : Hw) (outside : Ctx → Bool) (level chan : Nat → Nat) :
    Prop :=
  code.WritesFirst ∧ FlowsWithinB E code hw outside level chan

/-- Current answers in B, as in A; the clock's timeline phantom (`x.size + 1`) is current itself. An
    answer is current when it is the last answer its receiving context took for its question before the
    effect (`TakenByB`); for a program context that is its `taken` map along its visits, for an outside
    context its newest receive before the effect with no crash between (as in A), or one the text lets it keep. -/
def AnswersCurrentB (E : Execution → Prop) (code : Code) (hw : Hw) (decl : Decl) : Prop :=
  (∀ x, E x → ∀ c evs t0 u sh i e rest ins w t', decl.outside c = false → x.EventsOf c evs → RestartTCtlOk code c t0 →
    ShadowVisits x code hw decl.outside c t0 (.start t0.lab t0.capLab) evs u sh ((i, e) :: rest) → u.owed = none →
    code.instr u.pc = some ins →
    Emits x hw (fun ins' => hw.dur ins' w (u.view x i ins')) c i (u.atJoin code.joinAt) ins e t' →
    ∀ j ∈ (sh.at u.pc).deps ins (fun m => ((u.msg m).map Prod.fst).toList),
      j = x.size + 1 ∨ ∃ c' msg, x.event j = some (.recv c' msg) ∧
        (TakenByB x code hw decl.outside c' msg.qid j i ∨ decl.mayKeep msg.qid)) ∧
  ∀ x, E x → ∀ c evs t0 u sh i rest shp, decl.outside c = false → x.EventsOf c evs → RestartTCtlOk code c t0 →
    ShadowVisits x code hw decl.outside c t0 (.start t0.lab t0.capLab) evs u sh
      ((i, .endCtx c shp) :: rest) → u.owed = none →
    code.instr u.pc = some .stop →
    ∀ j ∈ (sh.at u.pc).deps .stop (fun m => ((u.msg m).map Prod.fst).toList),
      j = x.size + 1 ∨ ∃ c' msg, x.event j = some (.recv c' msg) ∧
        (TakenByB x code hw decl.outside c' msg.qid j i ∨ decl.mayKeep msg.qid)

end Gabbro.Core.Axiomatic
