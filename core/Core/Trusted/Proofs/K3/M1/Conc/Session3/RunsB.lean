module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.BridgeB
public import Core.Trusted.Proofs.K3.M1.Conc.Session.Rows

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B classification for the session body (assignment K3-W5b, task 2, the
  `thread_f1_class` pattern of W1b): in every execution, context `0` runs the
  ask/take/payload/send/jump body at addresses `1 .. 5` (answers arriving at
  label `0` with a word payload, transient runs at body addresses, crashes,
  faults, noise and write-backs from the hardware), and no other context acts,
  since no spawn occurs. The invariant is over the thread control, with the
  owed tick/touch pending at each body instruction.
-/

/-- The control invariant of a thread of the session body over machine B. -/
def SessBInv (t : TCtl) : Prop :=
  (∀ r, r ≠ 2 → t.reg r = 0) ∧ t.reg 2 < 2 ^ 64 ∧ (∀ r, t.lab r = 0) ∧
  (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧ (∀ r, r ≠ 1 → t.msg r = none) ∧
  (∀ p m, t.msg 1 = some (p, m) → m.qid = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∧
  ((t.owed = none ∧ (t.pc = 1 ∨ t.pc = 2 ∨ t.pc = 3 ∨ t.pc = 4 ∨ t.pc = 5)) ∨
   (∃ p, t.owed = some p ∧ p.ins = .ask 0 ∧ p.ticked = false ∧ t.pc = 2) ∨
   (∃ p, t.owed = some p ∧ p.ins = .ask 0 ∧ p.ticked = true ∧ t.pc = 2) ∨
   (∃ p, t.owed = some p ∧ p.ins = .take 1 0 ∧ p.ticked = false ∧ t.pc = 3) ∨
   (∃ p, t.owed = some p ∧ p.ins = .take 1 0 ∧ p.ticked = true ∧ t.pc = 3) ∨
   (∃ p, t.owed = some p ∧ p.ins = .msgPayload 2 1 ∧ p.ticked = false ∧ t.pc = 4) ∨
   (∃ p, t.owed = some p ∧ p.ins = .msgPayload 2 1 ∧ p.ticked = true ∧ t.pc = 4) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 2 0 0 false none ∧ p.ticked = false ∧
     t.pc = 5) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 2 0 0 false none ∧ p.ticked = true ∧
     t.pc = 5) ∨
   (∃ p, t.owed = some p ∧ p.ins = .jump 2 ∧ p.ticked = false ∧ t.pc = 2) ∨
   ∃ p, t.owed = some p ∧ p.ins = .jump 2 ∧ p.ticked = true ∧ t.pc = 2)

/-- An event of a thread of the session body. -/
def SessAllowedBEv (c : Ctx) (e : Ev) : Prop :=
  e = .ask c 0 ∨ (∃ v, e = .send c ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d rd, e = .tick c d rd) ∨ (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨ e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧
    (pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5)

/-- An event of an execution of the session body. -/
def SessBEventForm (e : Ev) : Prop :=
  e = .ask 0 0 ∨ (∃ v, e = .send 0 ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d rd, e = .tick 0 d rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
  (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧
    (pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5)) ∨
  (∃ l v, e = .fault l v) ∨ (∃ cell w, e = .noise cell w) ∨ ∃ l, e = .writeBack l

/-- The starting control of every context of a session text keeps the invariant. -/
theorem sessBInv_init {M : CodeModel} {txt : String} (F : SessFacts M txt) (c : Ctx) :
    SessBInv (TCtl.init (M.code txt) c) := by
  refine ⟨fun _ _ => rfl, pow_pos (show (0 : Nat) < 2 by omega) 64, fun _ => rfl,
    fun _ => rfl, rfl, fun _ _ => rfl, ?_, Or.inl ⟨rfl, Or.inl (F.entryEq c)⟩⟩
  intro p m hm
  cases hm

/-- The label of the open control at a join of an invariant control is `0`. -/
theorem sessBInv_ctlLab {C : Code} {t : TCtl} (hctl : t.ctl = []) :
    (t.atJoin C.joinAt).ctlLab = 0 := by
  have hctl' : (t.atJoin C.joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  simp only [TCtl.ctlLab, hctl', List.foldl_nil]

/-- Thread classification for the session body (`thread_sess_class`): by induction on the
    thread derivation, every event of a context starting from an invariant control is a
    body event, under hardware whose registers do not fault and answers at label `0`
    with a word payload. The ask and send emit; take, payload read and jump are silent;
    the other instructions never stand at a body address. -/
theorem thread_sess_class {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    (hrecv : ∀ (c : Ctx) (j : Nat) (m : Message), x.event j = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      SessBInv t → ∀ p ∈ evs, SessAllowedBEv c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    have hctlLab := sessBInv_ctlLab (C := M.code txt) hctl
    have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
    have hmsgLab1' : (t.atJoin (M.code txt).joinAt).msgLab 1 = 0 := hmsgLab 1
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) :=
        F.instrCases _ _ hins
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        cases hs with
        | take m q j msg hev hqid _ _ =>
          have hreg0 : t.reg 0 = 0 := hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
          have hqid0 : msg.qid = 0 := hqid.trans hreg0
          obtain ⟨hlabm, hpaym⟩ := hrecv c j msg hev
          refine ih ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)))⟩ q hq
          · intro r
            by_cases hr1 : r = 1
            · subst hr1
              show joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab) = 0
              rw [hlab0', hctlLab]
              exact joinLabel_zero_zero
            · simp only [hr1, ↓reduceIte]
              exact hmsgLab r
          · intro r hr
            simp only [hr, ↓reduceIte]
            exact hmsg r hr
          · intro pp mm h
            have h2 : some (j, msg) = some (pp, mm) := h
            simp only [Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact ⟨hqid0, hlabm, hpaym⟩
          · show t.pc + 1 = 3
            rw [hpc]
        | takeNone m q _ =>
          refine ih ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)))⟩ q hq
          · intro r
            by_cases hr1 : r = 1
            · subst hr1
              show joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab) = 0
              rw [hlab0', hctlLab]
              exact joinLabel_zero_zero
            · simp only [hr1, ↓reduceIte]
              exact hmsgLab r
          · intro r hr
            simp only [hr, ↓reduceIte]
            exact hmsg r hr
          · intro pp mm h
            cases h
          · show t.pc + 1 = 3
            rw [hpc]
      · rw [rins] at hs
        cases hs with
        | msgPayload r m =>
          refine ih ⟨fun r hr => by
              simp only [TCtl.put, TCtl.next, hr, ↓reduceIte]
              exact hreg r hr, by
              simp only [TCtl.put, TCtl.next, ↓reduceIte]
              exact Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64), ?_,
            fun r => hmsgLab r, hctl', fun r hr => hmsg r hr, hmsg1,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)))))⟩
            q hq
          · intro r
            by_cases hr2 : r = 2
            · subst hr2
              simp only [TCtl.put, TCtl.next, ↓reduceIte]
              cases hm1 : (t.atJoin (M.code txt).joinAt).msg 1 with
              | none =>
                simp only [hm1, Option.elim_none, hmsgLab1', hctlLab,
                  joinLabel_zero_zero]
              | some p =>
                obtain ⟨idx, mm⟩ := p
                simp only [hm1, Option.elim_some, (hmsg1 idx mm hm1).2.1, hmsgLab1',
                  hctlLab, joinLabel_zero_zero]
            · simp only [TCtl.put, TCtl.next, hr2, ↓reduceIte]
              exact hlab r
          · show t.pc + 1 = 4
            rw [hpc]
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        cases hs with
        | jump k =>
          exact ih ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))))))))⟩ q hq
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    have hctlLab := sessBInv_ctlLab (C := M.code txt) hctl
    have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
    have hlab2' : (t.atJoin (M.code txt).joinAt).lab 2 = 0 := hlab 2
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) :=
        F.instrCases _ _ hins
      · rw [rins] at hem
        have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 := hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
        cases hem with
        | ask qq =>
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Or.inl (by rw [hreg0])
          · refine ih ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
              Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)⟩ q hq
            show t.pc + 1 = 2
            rw [hpc]
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 := hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
        cases hem with
        | send qq pp lbl ch rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [SessAllowedBEv, hreg0, hlab0', hlab2', hctlLab, hai,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero]
            exact Or.inr (Or.inl ⟨(t.atJoin (M.code txt).joinAt).reg 2, rfl, hreg2⟩)
          · refine ih ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨_, rfl, rins, rfl, ?_⟩)))))))⟩ q hq
            show t.pc + 1 = 5
            rw [hpc]
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht q hq
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨_, rfl, hins, rfl, hpc⟩))))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))))))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk _ ih =>
    intro ht q hq
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, -, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hpc))⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hpc)))⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hpc)))⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessBInv { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    have ht' := ht
    obtain ⟨-, -, -, -, -, -, -, howed⟩ := ht'
    rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, hw.timingCell dm,
          w, sc, ds, rfl, ?_⟩)))))
        rw [hpcEq]
        exact hpc
      · exact ih ht q hq
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))
    · exact ih ht q hq
  | @crash t i evs _ ih =>
    intro _ q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact ih (sessBInv_init F c) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ q _
    rw [hc] at hg
    cases hg

/-- Execution classification for the session body (`sess_b_class`): every event of every
    execution of a session text under hardware satisfying its rows has the classified
    form. A hardware event is a crash, a fault, noise or a write-back; an event of a
    context other than `0` would need a spawn of it since the last crash, and no spawn
    occurs. -/
theorem sess_b_class {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB txt h x) :
    ∀ i e, x.event i = some e → SessBEventForm e := by
  obtain ⟨hexec, -, hrecvB, -, -, -⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hrecv : ∀ (c : Ctx) (j : Nat) (m : Message), x.event j = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro c j m hj
    obtain ⟨h1, h2⟩ := hrecvB j c m hj
    rw [labelOfText_eq_qlabel, F.qlabelF] at h1
    exact ⟨h1, h2⟩
  have hspawn : ∀ (s : Nat) (c₀ c' d : Nat), x.event s ≠ some (.spawn c₀ c' d) := by
    intro s c₀ c' d hs
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c₀
    have hmem : (s, .spawn c₀ c' d) ∈ evs :=
      hevOf.1 s (.spawn c₀ c' d) hs (Or.inl ⟨rfl, rfl⟩)
    have hform := thread_sess_class F hc hrecv (hcInfo.1 (F.outsideF c₀)).1
      (sessBInv_init F c₀) (s, .spawn c₀ c' d) hmem
    rcases hform with hh | ⟨v, hh, -⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
      ⟨pc, n, cell, w, sc, ds, hh, -⟩ <;> cases hh
  intro i e hi
  by_cases hof : e.ofHw = true
  · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨_, rfl⟩))))))))
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
    have hform := thread_sess_class F hc hrecv (hcInfo.1 (F.outsideF e.ctx)).1
      (sessBInv_init F e.ctx) (i, e) hmem
    by_cases hc0 : e.ctx = 0
    · rcases hform with hh | ⟨v, hh, hv⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ |
        hh | ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
      · have hh' : e = .ask e.ctx 0 := hh
        rw [hh', hc0]
        exact Or.inl rfl
      · have hh' : e = .send e.ctx ⟨0, 0, v⟩ 0 false none := hh
        rw [hh', hc0]
        exact Or.inr (Or.inl ⟨v, rfl, hv⟩)
      · have hh' : e = .tick e.ctx dd _rd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inl ⟨dd, _rd, rfl⟩))
      · have hh' : e = .touch e.ctx cell w := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
      · have hh' : e = .recv e.ctx m := hh
        obtain ⟨h1, h2⟩ := hrecvB i e.ctx m (by rw [← hh']; exact hi)
        rw [labelOfText_eq_qlabel, F.qlabelF] at h1
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, h1, h2⟩))))
      · have hh' : e = .crash := hh
        rw [hh']
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩))))))
    · by_cases hcr : e = .crash
      · rw [hcr]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · obtain ⟨s, c₀, d, hs, -, -⟩ :=
          (hcInfo.1 (F.outsideF e.ctx)).2.1 hc0 (i, e) hmem (fun hcontra => hcr hcontra)
        exact absurd hs (hspawn s c₀ e.ctx d)

/-- Execution classification at `p_sessA`. -/
theorem sessB_class_pSessA {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessA h) {x : Execution} (hx : M.execsB p_sessA h x) :
    ∀ i e, x.event i = some e → SessBEventForm e :=
  sess_b_class (sessFacts_p_sessA hE) (pSessA_rowsHold_faultfree hE hr).2 hx

/-- Execution classification at `p_sessB`. -/
theorem sessB_class_pSessB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessB h) {x : Execution} (hx : M.execsB p_sessB h x) :
    ∀ i e, x.event i = some e → SessBEventForm e :=
  sess_b_class (sessFacts_p_sessB hE) (pSessB_rowsHold_faultfree hE hr).2 hx

end Gabbro.Core.Goal.M1.Session
