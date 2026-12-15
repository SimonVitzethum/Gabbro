module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.AppendFormsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-- Ticking an owed instruction of an invariant control keeps the invariant. -/
theorem sessBInv_tick {t : TCtl} {p : Pending} (ht : SessBInv t)
    (hown : t.owed = some p) (htk : p.ticked = false) :
    SessBInv { t with owed := some { p with ticked := true } } := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
  refine ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, ?_⟩
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
    ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
    ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
    ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩)))))
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, rfl, hins, rfl, hpc⟩)))))))
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))))))
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk

/-- Touching a ticked owed instruction of an invariant control keeps the
    invariant, with nothing owed. -/
theorem sessBInv_touch {t : TCtl} {p : Pending} (ht : SessBInv t)
    (hown : t.owed = some p) (htk : p.ticked = true) :
    SessBInv { t with owed := none } := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
  refine ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, ?_⟩
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
    ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
    ⟨qd, h0, -, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
    ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hpc))⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hpc)))⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hpc)))⟩

/-- Closing the branches that join at a point keeps the session invariant. -/
theorem sessBInv_atJoin {t : TCtl} (ht : SessBInv t) (j : Nat → Option Nat) :
    SessBInv (t.atJoin j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ht
  refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8⟩
  simp only [TCtl.atJoin, h5, List.filter_nil]


/-- The send of an invariant control emits the plain sending event. -/
theorem sess_emits_send {C : Code} {y : Execution} {h' : Hw} {tu : TCtl}
    (ht : SessBInv tu) (w i : Nat) :
    Emits y h' (fun ins' => h'.dur ins' w ((tu.atJoin C.joinAt).view ins')) 0 i
      (tu.atJoin C.joinAt) (.send 0 2 0 0 false none)
      (.send 0 ⟨0, 0, (tu.atJoin C.joinAt).reg 2⟩ 0 false none)
      ((tu.atJoin C.joinAt).next) := by
  obtain ⟨hreg, -, hlab, -, hctl, -, -, -⟩ := ht
  have hreg0 : (tu.atJoin C.joinAt).reg 0 = 0 := hreg 0 (by omega)
  have hctl' : (tu.atJoin C.joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  have hctlLab : (tu.atJoin C.joinAt).ctlLab = 0 := sessBInv_ctlLab hctl'
  have hem := Emits.send (x := y) (hw := h')
    (dur := fun ins' => h'.dur ins' w ((tu.atJoin C.joinAt).view ins')) (c := 0)
    (i := i) (t := tu.atJoin C.joinAt) 0 2 0 0 false none none rfl
  simpa only [hreg0, hlab 0, hlab 2, hctlLab, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ite_false, joinLabel, Nat.or_zero, Nat.zero_or] using hem

/-- The successor invariant of a silent `take` of the session body. -/
theorem sessBInv_silent_take {M : CodeModel} {txt : String} {x : Execution} {hw : Hw}
    {c : Ctx} {t t' : TCtl} {n j : Nat} {msg : Message} {dm w : Nat}
    (ht : SessBInv t) (hpc : t.pc = 2)
    (hnow : ∀ j msg, x.event j = some (.recv c msg) →
      msg.label = 0 ∧ msg.payload < 2 ^ 64)
    (hs : Silent x hw.hash c n (t.atJoin (M.code txt).joinAt) (.take 1 0) t') :
    SessBInv { t' with owed := some ⟨.take 1 0, t.view (.take 1 0),
      t.touchOf t' (.take 1 0), hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := ht
  have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  have hctlLab := sessBInv_ctlLab (C := M.code txt) hctl'
  have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
  cases hs with
  | take m q j' msg' hev hqid _ _ =>
    refine ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, ?_⟩)))⟩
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
      have h2 : some (j', msg') = some (pp, mm) := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have hreg0 : t.reg 0 = 0 := hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
      have hqid0 : msg'.qid = 0 := hqid.trans hreg0
      obtain ⟨hlabm, hpaym⟩ := hnow j' msg' hev
      exact ⟨hqid0, hlabm, hpaym⟩
    · show t.pc + 1 = 3
      rw [hpc]

/-- The successor invariant of a silent empty `take` of the session body. -/
theorem sessBInv_silent_takeNone {M : CodeModel} {txt : String} {x : Execution}
    {hw : Hw} {c : Ctx} {t t' : TCtl} {n : Nat} {dm w : Nat}
    (ht : SessBInv t) (hpc : t.pc = 2)
    (hs : Silent x hw.hash c n (t.atJoin (M.code txt).joinAt) (.take 1 0) t') :
    SessBInv { t' with owed := some ⟨.take 1 0, t.view (.take 1 0),
      t.touchOf t' (.take 1 0), hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := ht
  have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  have hctlLab := sessBInv_ctlLab (C := M.code txt) hctl'
  have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
  cases hs with
  | takeNone m q _ =>
    refine ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, ?_⟩)))⟩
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

/-- The successor invariant of a silent payload read of the session body. -/
theorem sessBInv_silent_msgPayload {M : CodeModel} {txt : String} {x : Execution}
    {hw : Hw} {c : Ctx} {t t' : TCtl} {n : Nat} {dm w : Nat}
    (ht : SessBInv t) (hpc : t.pc = 3)
    (hs : Silent x hw.hash c n (t.atJoin (M.code txt).joinAt) (.msgPayload 2 1) t') :
    SessBInv { t' with owed := some ⟨.msgPayload 2 1, t.view (.msgPayload 2 1),
      t.touchOf t' (.msgPayload 2 1), hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := ht
  have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  have hctlLab := sessBInv_ctlLab (C := M.code txt) hctl'
  have hmsgLab1' : (t.atJoin (M.code txt).joinAt).msgLab 1 = 0 := hmsgLab 1
  cases hs with
  | msgPayload r m =>
    refine ⟨fun r hr => by
        simp only [TCtl.put, TCtl.next, hr, ↓reduceIte]
        exact hreg r hr, by
        simp only [TCtl.put, TCtl.next, ↓reduceIte]
        exact Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64), ?_,
      fun r => hmsgLab r, hctl', fun r hr => hmsg r hr, hmsg1,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, ?_⟩))))))⟩
    · intro r
      by_cases hr2 : r = 2
      · subst hr2
        simp only [TCtl.put, TCtl.next, ↓reduceIte]
        cases hm1 : (t.atJoin (M.code txt).joinAt).msg 1 with
        | none =>
          simp only [hm1, Option.elim_none, hmsgLab1', hctlLab, joinLabel_zero_zero]
        | some p =>
          obtain ⟨idx, mm⟩ := p
          simp only [hm1, Option.elim_some, (hmsg1 idx mm hm1).2.1, hmsgLab1',
            hctlLab, joinLabel_zero_zero]
      · simp only [TCtl.put, TCtl.next, hr2, ↓reduceIte]
        exact hlab r
    · show t.pc + 1 = 4
      rw [hpc]

/-- The successor invariant of a silent jump of the session body. -/
theorem sessBInv_silent_jump {M : CodeModel} {txt : String} {x : Execution}
    {hw : Hw} {c : Ctx} {t t' : TCtl} {n : Nat} {dm w : Nat}
    (ht : SessBInv t)
    (hs : Silent x hw.hash c n (t.atJoin (M.code txt).joinAt) (.jump 2) t') :
    SessBInv { t' with owed := some ⟨.jump 2, t.view (.jump 2),
      t.touchOf t' (.jump 2), hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := ht
  have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  cases hs with
  | jump k =>
    exact ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩))))))))⟩

/-- The successor invariant of an emitting ask of the session body. -/
theorem sessBInv_emit_ask {M : CodeModel} {txt : String} {x : Execution} {hw : Hw}
    {c : Ctx} {t t' : TCtl} {i : Nat} {e : Ev} {dm w : Nat} {dur : Instr → Nat}
    (ht : SessBInv t) (hpc : t.pc = 1)
    (hem : Emits x hw dur c i (t.atJoin (M.code txt).joinAt) (.ask 0) e t') :
    SessBInv { t' with owed := some ⟨.ask 0, t.view (.ask 0),
      t.touchOf t' (.ask 0), hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := ht
  have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  cases hem with
  | ask q =>
    exact ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
      Or.inr (Or.inl ⟨_, rfl, rfl, rfl, by show t.pc + 1 = 2; rw [hpc]⟩)⟩

/-- The successor invariant of an emitting send of the session body. -/
theorem sessBInv_emit_send {M : CodeModel} {txt : String} {x : Execution} {hw : Hw}
    {c : Ctx} {t t' : TCtl} {i : Nat} {e : Ev} {dm w : Nat} {dur : Instr → Nat}
    (ht : SessBInv t) (hpc : t.pc = 4)
    (hem : Emits x hw dur c i (t.atJoin (M.code txt).joinAt)
      (.send 0 2 0 0 false none) e t') :
    SessBInv { t' with owed := some ⟨.send 0 2 0 0 false none,
      t.view (.send 0 2 0 0 false none),
      t.touchOf t' (.send 0 2 0 0 false none), hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := ht
  have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  cases hem with
  | send q p lbl ch rel auth ai _ =>
    exact ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, rfl, rfl, rfl, by show t.pc + 1 = 5; rw [hpc]⟩))))))))⟩

end Gabbro.Core.Goal.M1.Session
