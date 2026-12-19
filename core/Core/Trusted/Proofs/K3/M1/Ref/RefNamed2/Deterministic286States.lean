module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Deterministic286Text

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The fault trace and its absence for the determinism refuter (NV:286): the states after
  the constant, the store, the fault, the load, the send and the stop, defined by the very
  successor operations their steps take, the steps themselves, and the events read off the
  fault trace.
-/

/-- One acting successor with unit duration, touch `0` and timing cell `0`. -/
noncomputable def r286Succ {M : CodeModel} (u : CSys) (r : Option Step) (l : Ctl) : CSys :=
  { ref := Step.apply (applyOpt u.ref r) (.tick 0 1 false), ctl := upd u.ctl 0 l,
    uarch := upd u.uarch 0 0,
    timeline := u.timeline ++ [(0, (applyOpt u.ref r).dom 0, 1)] }

/-- The state after the constant sets register `0` to `1`. -/
noncomputable def r286U1 {M : CodeModel} : CSys :=
  r286Succ (M := M) (M.init r286) none
    ((((M.init r286).ctl 0).atJoin (M.code r286)).set 0 1
      (((M.init r286).ctl 0).atJoin (M.code r286)).ctlLab).next

/-- The store step from the state after the constant. -/
noncomputable def r286StoreStep {M : CodeModel} : Step :=
  let l := ((r286U1 (M := M)).ctl 0).atJoin (M.code r286)
  .access 0 (l.cap 0)
    ⟨0, .write, l.addr 0 2, .rlx, l.reg 0, none, 8, 0,
      joinLabel (joinLabel (l.lab 0) (l.lab 2)) (joinLabel (l.capLab 0) l.ctlLab)⟩ none 1

/-- The state after the store. -/
noncomputable def r286U2 {M : CodeModel} : CSys :=
  r286Succ (M := M) (r286U1 (M := M)) (some (r286StoreStep (M := M)))
    (((r286U1 (M := M)).ctl 0).atJoin (M.code r286)).next

/-- The state after the environment fault writes `9` to word `0`. -/
noncomputable def r286XF {M : CodeModel} : CSys :=
  { ref := Step.apply (r286U2 (M := M)).ref (.fault 0 9), ctl := (r286U2 (M := M)).ctl,
    uarch := (r286U2 (M := M)).uarch, timeline := (r286U2 (M := M)).timeline }

/-- The load step from a state `u`. -/
noncomputable def r286LoadStep {M : CodeModel} (u : CSys) : Step :=
  let l := (u.ctl 0).atJoin (M.code r286)
  .access 0 (l.cap 0)
    ⟨0, .read, l.addr 0 2, .rlx, u.ref.word (l.addr 0 2),
      readsFrom u.ref (l.addr 0 2), 8, 0, 0⟩ none 1

/-- The control after the load from a state `u`. -/
noncomputable def r286LoadCtl {M : CodeModel} (u : CSys) : Ctl :=
  let l := (u.ctl 0).atJoin (M.code r286)
  (l.set 1 (u.ref.word (l.addr 0 2))
    (joinLabel (joinLabel (cellLabel u.ref (l.cap 0)) (l.lab 2))
      (joinLabel (l.capLab 0) l.ctlLab))).next

/-- The state after the load, on the fault trace. -/
noncomputable def r286XL {M : CodeModel} : CSys :=
  r286Succ (M := M) (r286XF (M := M)) (some (r286LoadStep (M := M) (r286XF (M := M)))) (r286LoadCtl (M := M) (r286XF (M := M)))

/-- The send step from a state `u`. -/
noncomputable def r286SendStep {M : CodeModel} (u : CSys) : Step :=
  let l := (u.ctl 0).atJoin (M.code r286)
  .send 0 ⟨l.reg 0,
      joinLabel (joinLabel (joinLabel 0 (l.lab 0)) (l.lab 1)) l.ctlLab,
      l.reg 1⟩ 0 false none

/-- The state after the send, on the fault trace. -/
noncomputable def r286XS {M : CodeModel} : CSys :=
  r286Succ (M := M) (r286XL (M := M)) (some (r286SendStep (M := M) (r286XL (M := M))))
    (((r286XL (M := M)).ctl 0).atJoin (M.code r286)).next

/-- The state after the stop, on the fault trace. -/
noncomputable def r286XStop {M : CodeModel} : CSys :=
  r286Succ (M := M) (r286XS (M := M)) (some (.endCtx 0 ((((r286XS (M := M)).ctl 0).atJoin (M.code r286)).ctlLab)))
    (((r286XS (M := M)).ctl 0).atJoin (M.code r286))

/-- The constant label of the fault trace. -/
def r286LabConst : Option CEv := some (.act 0 none false 1 0 0 false)

/-- The store label of the fault trace. -/
noncomputable def r286LabStore {M : CodeModel} : Option CEv :=
  some (.act 0 (some (r286StoreStep (M := M))) true 1 0 0 false)

/-- The fault label of the fault trace. -/
def r286LabFault : Option CEv := some (.env (.fault 0 9))

/-- The load label of the fault trace. -/
noncomputable def r286LabLoadX {M : CodeModel} : Option CEv :=
  some (.act 0 (some (r286LoadStep (M := M) (r286XF (M := M)))) true 1 0 0 false)

/-- The send label of the fault trace (a send is visible). -/
noncomputable def r286LabSendX {M : CodeModel} : Option CEv :=
  some (.act 0 (some (r286SendStep (M := M) (r286XL (M := M)))) true 1 0 0 false)

/-- The stop label of the fault trace (an end is visible). -/
noncomputable def r286LabStop {M : CodeModel} : Option CEv :=
  some (.act 0 (some (.endCtx 0 ((((r286XS (M := M)).ctl 0).atJoin (M.code r286)).ctlLab))) true 1 0 0 false)

/-- The labels of the fault trace. -/
noncomputable def r286LabelsX {M : CodeModel} : List (Option CEv) :=
  [r286LabConst, r286LabStore (M := M), r286LabFault, r286LabLoadX (M := M),
    r286LabSendX (M := M), r286LabStop (M := M)]

/-- `r286` declares no durable region. -/
theorem r286_durable_none : durableOfText r286 = none := by
  show durableOfText (printTextOf r286D r286S) = none
  rw [durableOfText_printTextOf r286_declPrintable r286_textOk r286_ne]
  simp only [r286D, List.foldl_cons, List.foldl_nil]

theorem r286_outside {M : CodeModel} : ∀ c, (M.decl r286).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r286D r286S)).outside c = false
  rw [decl_outside_printTextOf r286_declPrintable r286_textOk r286_ne]
  rfl

theorem r286_notFinal {M : CodeModel} (hE : M.elaborate = elaborateText)
    {u : CSys} (hs : u.ref.started 0 = true) (he : u.ref.ended 0 = false) :
    ¬ CodeFinal (M.decl r286) u := by
  intro hfin
  have hcont := hfin 0 hs (r286_outside 0)
  rw [he] at hcont
  cases hcont

theorem r286_pc_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((M.init r286).ctl 0).pc = 2 := by
  show (Ctl.init (M.code r286) 0).pc = 2
  simp only [Ctl.init, r286_entry hE]

theorem r286_step_const {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286) (M.decl r286) h (M.init r286) r286LabConst (r286U1 (M := M)) := by
  have hinstr : (M.code r286).instr ((M.init r286).ctl 0).pc = some (.const 0 1) := by
    rw [r286_pc_init hE, r286_code hE]
    simp only [↓reduceIte]
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h (M.init r286).ref 0
      (((M.init r286).ctl 0).atJoin (M.code r286))
      (h.dur (.const 0 1) ((M.init r286).uarch (h.timingCell ((M.init r286).ref.dom 0)))
        (ctlView ((M.init r286).ctl 0) (.const 0 1)))
      (M.init r286).wallTimeline (.const 0 1) r l :=
    ⟨_, _, Exec.const 0 1⟩
  have hstep0 := CStep.act (r286_notFinal hE rfl rfl) (r286_outside 0) rfl rfl hinstr hexec
  cases hexec with
  | const r v =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0

theorem r286_pc_u1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286U1 (M := M)).ctl 0).pc = 3 := by
  simp only [r286U1, r286Succ, upd, ↓reduceIte, Ctl.next, Ctl.set, Ctl.atJoin,
    r286_pc_init hE]

theorem r286_step_store {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286) (M.decl r286) h (r286U1 (M := M)) (r286LabStore (M := M))
      (r286U2 (M := M)) := by
  have hinstr : (M.code r286).instr ((r286U1 (M := M)).ctl 0).pc =
      some (.store 0 2 0 .rlx 0 8 none) := by
    rw [r286_pc_u1 hE, r286_code hE]
    simp only [show ¬ ((3 : Nat) = 2) by omega, ↓reduceIte]
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h (r286U1 (M := M)).ref 0
      (((r286U1 (M := M)).ctl 0).atJoin (M.code r286))
      (h.dur (.store 0 2 0 .rlx 0 8 none)
        ((r286U1 (M := M)).uarch (h.timingCell ((r286U1 (M := M)).ref.dom 0)))
        (ctlView ((r286U1 (M := M)).ctl 0) (.store 0 2 0 .rlx 0 8 none)))
      (r286U1 (M := M)).wallTimeline (.store 0 2 0 .rlx 0 8 none) r l :=
    ⟨_, _, Exec.store 0 2 0 .rlx 0 8 none⟩
  have hstep0 := CStep.act (r286_notFinal hE rfl rfl) (r286_outside 0) rfl rfl hinstr hexec
  cases hexec with
  | store k off v order ty width auth =>
    have hshared : (r286U1 (M := M)).ref.sharedCells = [] := by
      simp only [r286U1, r286Succ, applyOpt, Step.apply, State.charge, CodeModel.init,
        codeInit, State.empty]
    have hdurnone : (r286U1 (M := M)).ref.durRegion = none := by
      simp only [r286U1, r286Succ, applyOpt, Step.apply, State.charge, CodeModel.init,
        codeInit]
      exact r286_durable_none
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival, authMsg,
      Order.atomic, AccessKind.writes, hshared, hdurnone, State.inDurable,
      List.contains, Bool.true_or, Bool.or_true] at hstep0
    exact hstep0

theorem r286_pc_u2 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286U2 (M := M)).ctl 0).pc = 4 := by
  simp only [r286U2, r286Succ, upd, ↓reduceIte, Ctl.next, Ctl.atJoin, r286_pc_u1 hE]

theorem r286_step_fault {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hfaults : h.faults = true) :
    CStep (M.code r286) (M.decl r286) h (r286U2 (M := M)) r286LabFault (r286XF (M := M)) := by
  have hstep0 := CStep.env (code := M.code r286) (decl := M.decl r286) (hw := h)
    (u := r286U2 (M := M)) (r := .fault 0 9)
    ⟨hfaults, lt_of_lt_of_le (by omega : (9 : Nat) < 64) Nat.lt_two_pow_self.le⟩
  exact hstep0

theorem r286_pc_xf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286XF (M := M)).ctl 0).pc = 4 := by
  simp only [r286XF, r286_pc_u2 hE]

theorem r286_step_loadX {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286) (M.decl r286) h (r286XF (M := M)) (r286LabLoadX (M := M))
      (r286XL (M := M)) := by
  have hinstr : (M.code r286).instr ((r286XF (M := M)).ctl 0).pc =
      some (.load 1 0 2 .rlx 0 8) := by
    rw [r286_pc_xf hE, r286_code hE]
    simp only [show ¬ ((4 : Nat) = 2) by omega, show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte]
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h (r286XF (M := M)).ref 0
      (((r286XF (M := M)).ctl 0).atJoin (M.code r286))
      (h.dur (.load 1 0 2 .rlx 0 8)
        ((r286XF (M := M)).uarch (h.timingCell ((r286XF (M := M)).ref.dom 0)))
        (ctlView ((r286XF (M := M)).ctl 0) (.load 1 0 2 .rlx 0 8)))
      (r286XF (M := M)).wallTimeline (.load 1 0 2 .rlx 0 8) r l :=
    ⟨_, _, Exec.load 1 0 2 .rlx 0 8⟩
  have hstep0 := CStep.act (r286_notFinal hE rfl rfl) (r286_outside 0) rfl rfl hinstr hexec
  cases hexec with
  | load r k off order ty width =>
    have hsharedU1 : (r286U1 (M := M)).ref.sharedCells = [] := by
      simp only [r286U1, r286Succ, applyOpt, Step.apply, State.charge, CodeModel.init,
        codeInit, State.empty]
    have hsharedU2 : (r286U2 (M := M)).ref.sharedCells =
        (r286U1 (M := M)).ref.sharedCells := rfl
    have hsharedXF : (r286XF (M := M)).ref.sharedCells =
        (r286U2 (M := M)).ref.sharedCells := rfl
    have hshared : (r286XF (M := M)).ref.sharedCells = [] := by
      rw [hsharedXF, hsharedU2, hsharedU1]
    have hdurU1 : (r286U1 (M := M)).ref.durRegion = none := by
      simp only [r286U1, r286Succ, applyOpt, Step.apply, State.charge, CodeModel.init,
        codeInit]
      exact r286_durable_none
    have hdurU2 : (r286U2 (M := M)).ref.durRegion =
        (r286U1 (M := M)).ref.durRegion := rfl
    have hdurXF : (r286XF (M := M)).ref.durRegion =
        (r286U2 (M := M)).ref.durRegion := rfl
    have hdurnone : (r286XF (M := M)).ref.durRegion = none := by
      rw [hdurXF, hdurU2, hdurU1]
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival, Order.atomic,
      AccessKind.writes, hshared, hdurnone, State.inDurable, List.contains,
      Bool.true_or, Bool.or_true] at hstep0
    exact hstep0

theorem r286_pc_xl {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286XL (M := M)).ctl 0).pc = 5 := by
  simp only [r286XL, r286Succ, upd, ↓reduceIte, r286LoadCtl, Ctl.next, Ctl.set, Ctl.atJoin,
    r286_pc_xf hE]

theorem r286_step_sendX {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286) (M.decl r286) h (r286XL (M := M)) (r286LabSendX (M := M))
      (r286XS (M := M)) := by
  have hinstr : (M.code r286).instr ((r286XL (M := M)).ctl 0).pc =
      some (.send 0 1 0 0 false none) := by
    rw [r286_pc_xl hE, r286_code hE]
    simp only [show ¬ ((5 : Nat) = 2) by omega, show ¬ ((5 : Nat) = 3) by omega,
      show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h (r286XL (M := M)).ref 0
      (((r286XL (M := M)).ctl 0).atJoin (M.code r286))
      (h.dur (.send 0 1 0 0 false none)
        ((r286XL (M := M)).uarch (h.timingCell ((r286XL (M := M)).ref.dom 0)))
        (ctlView ((r286XL (M := M)).ctl 0) (.send 0 1 0 0 false none)))
      (r286XL (M := M)).wallTimeline (.send 0 1 0 0 false none) r l :=
    ⟨_, _, Exec.send 0 1 0 0 false none⟩
  have hstep0 := CStep.act (r286_notFinal hE rfl rfl) (r286_outside 0) rfl rfl hinstr hexec
  cases hexec with
  | send qid payload label channel released auth =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival, authMsg,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hstep0
    exact hstep0

theorem r286_pc_xs {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r286XS (M := M)).ctl 0).pc = 6 := by
  simp only [r286XS, r286Succ, upd, ↓reduceIte, Ctl.next, Ctl.atJoin, r286_pc_xl hE]

theorem r286_step_stop {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286) (M.decl r286) h (r286XS (M := M)) (r286LabStop (M := M)) (r286XStop (M := M)) := by
  have hinstr : (M.code r286).instr ((r286XS (M := M)).ctl 0).pc = some .stop := by
    rw [r286_pc_xs hE, r286_code hE]
    simp only [show ¬ ((6 : Nat) = 2) by omega, show ¬ ((6 : Nat) = 3) by omega,
      show ¬ ((6 : Nat) = 4) by omega, show ¬ ((6 : Nat) = 5) by omega, ↓reduceIte]
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h (r286XS (M := M)).ref 0
      (((r286XS (M := M)).ctl 0).atJoin (M.code r286))
      (h.dur .stop ((r286XS (M := M)).uarch (h.timingCell ((r286XS (M := M)).ref.dom 0)))
        (ctlView ((r286XS (M := M)).ctl 0) .stop))
      (r286XS (M := M)).wallTimeline .stop r l :=
    ⟨_, _, Exec.stop⟩
  have hstep0 := CStep.act (r286_notFinal hE rfl rfl) (r286_outside 0) rfl rfl hinstr hexec
  cases hexec with
  | stop =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0

/-- The events of the fault trace, read off. -/
noncomputable def r286EvsX {M : CodeModel} : List Ev :=
  [.tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0, .fault 0 9,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 9, some 5, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .send 0 ⟨1, 1 <<< 64, 9⟩ 0 false none,
    .tick 0 1 false, .touch 0 0 0, .endCtx 0 ((((r286XS (M := M)).ctl 0).atJoin (M.code r286)).ctlLab), .tick 0 1 false, .touch 0 0 0]

/-- The starting state of `r286`, read concretely. -/
theorem r286_start {M : CodeModel} :
    M.start r286 = State.empty (fun _ => 0) none := by
  show State.empty (domainsOfText r286) (durableOfText r286) = State.empty (fun _ => 0) none
  congr 1
  · funext c
    show domainsOfText r286 c = 0
    show domainsOfText (printTextOf r286D r286S) c = 0
    rw [domainsOfText_printTextOf r286_declPrintable r286_textOk r286_ne]
    simp only [r286D, List.foldl_cons, List.foldl_nil]
  · show durableOfText r286 = none
    show durableOfText (printTextOf r286D r286S) = none
    rw [durableOfText_printTextOf r286_declPrintable r286_textOk r286_ne]
    simp only [r286D, List.foldl_cons, List.foldl_nil]

/-- The events read off the fault trace are the explicit list. -/
theorem r286_evsX {M : CodeModel} (hE : M.elaborate = elaborateText) :
    AB.readRun (M.start r286) [] (emitted CEv.emit (r286LabelsX (M := M))) = r286EvsX (M := M) := by
  rw [r286_start]
  simp only [r286LabelsX, r286LabConst, r286LabStore, r286LabFault, r286LabLoadX,
    r286LabSendX, r286LabStop, emitted, CEv.emit, AB.readRun, AB.readStep,
    Option.toList_some, Option.toList_none, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, r286StoreStep, r286LoadStep,
    r286SendStep, r286XF, r286U2, r286U1, r286XL, r286Succ, r286LoadCtl, AB.toHandle,
    AB.toMessage, Ctl.atJoin, Ctl.set, Ctl.next, Ctl.addr, upd, joinLabel, cellLabel,
    Step.apply, State.charge, applyOpt, CodeModel.init, codeInit, Ctl.init, State.empty,
    Nat.or_zero, Nat.zero_or, Ctl.ctlLab, List.filter_nil, List.foldl_nil, ↓reduceIte,
    Nat.add_zero, Nat.zero_add, Option.bind_none, r286EvsX]
  exact rfl

end Gabbro.Core.Goal.M1.RefNamed
