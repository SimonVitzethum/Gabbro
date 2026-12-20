module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.RunsBTermStep

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread classification of `p_term` (assignment K3-W8), continued: the emitting
  step (the ask), the tick and touch transfers of the invariant, and the induction
  over `Thread` giving the allowed events and the tick bound of `RunsBTerm.lean`.
-/

/-- An emitting step of a `p_term` thread is the ask: it preserves the invariant (in
    the pending phase of the ask) and does not increase the potential. -/
theorem termInv_emit {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = pTermD.length ∧ i = .ask 0) ∨ (pc = pTermD.length + 1 ∧ i = .const 3 0) ∨
      (pc = pTermD.length + 2 ∧ i = .const 4 10) ∨ (pc = pTermD.length + 3 ∧ i = .const 5 1) ∨
      (pc = pTermD.length + 4 ∧ i = .take 1 0) ∨ (pc = pTermD.length + 5 ∧ i = .msgPayload 2 1) ∨
      (pc = pTermD.length + 6 ∧ i = .branch 2 (pTermD.length + 10)) ∨ (pc = pTermD.length + 7 ∧ i = .arith .add 3 3 5) ∨
      (pc = pTermD.length + 8 ∧ i = .arith .sub 6 4 3) ∨ (pc = pTermD.length + 9 ∧ i = .branch 6 (pTermD.length + 4)) ∨
      (pc = pTermD.length + 10 ∧ i = .stop))
    {x : Execution} {hw : Hw} {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev}
    {cell w : Nat}
    (ht : termInv t) (hown : t.owed = none) (hins : C.instr t.pc = some ins)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i
      (t.atJoin C.joinAt) ins e t') :
    e = .ask 0 0 ∧
    termInv { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, cell, w, false⟩ } ∧
    termPot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, cell, w, false⟩ }
      ≤ termPot t := by
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, _, hph⟩ := ht
  have hins' : ∀ pc, t.pc = pc → C.instr pc = some ins := fun pc hpc => hpc ▸ hins
  rcases hph with (⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, -, -, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -, -, -, -⟩ | ⟨p, ho, -, hpc, -, -, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -, -, -⟩ | ⟨p, ho, -, hpc, -, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -, -, -⟩ | ⟨p, ho, -, hpc, -, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -, -, -⟩ | ⟨p, ho, -, hpc, -, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -, -, -⟩ | ⟨p, ho, -, hpc, -, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -, -, -⟩ | ⟨p, ho, -, hpc, -, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -, -, -⟩ | ⟨p, ho, -, hpc, -, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -, -, -⟩ | ⟨p, ho, -, hpc, -, -, -, -, -, -⟩ |
    ⟨p, ho, -, hpc, -, -, -, -, -, -⟩ | ⟨ho, hpc, -, -, -, -, -⟩)
  · -- pc = pTermD.length, the ask.
    have hie : ins = .ask 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 7 ins (hins' 7 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem
    cases hem with
    | ask q =>
      refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [TCtl.atJoin, hreg 0]
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6; exact hregout r h2 h3 h4 h5 h6
      · exact Or.inr (by simp only [TCtl.next, TCtl.atJoin, hpc]; omega)
      · refine Or.inr (Or.inl ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, ?_, ?_⟩)
        · simp only [TCtl.next, TCtl.atJoin, hpc]
        · intro r; exact hreg r
        · exact hmsg1
      · simp only [termPot, termPot0, TCtl.next, TCtl.atJoin, hpc, hreg 3, hown,
          Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl _
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .const 3 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 8 ins (hins' 8 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .const 4 10 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 9 ins (hins' 9 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .const 5 1 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 10 ins (hins' 10 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 11 ins (hins' 11 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .msgPayload 2 1 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 12 ins (hins' 12 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .branch 2 (pTermD.length + 10) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 13 ins (hins' 13 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .arith .add 3 3 5 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 14 ins (hins' 14 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .stop := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 17 ins (hins' 17 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .arith .sub 6 4 3 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 15 ins (hins' 15 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .branch 6 (pTermD.length + 4) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 16 ins (hins' 16 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .stop := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 17 ins (hins' 17 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem


/-- Ticking a pending instruction of a `p_term` thread keeps the invariant in the
    same phase. The control is destructured first so that the owed field is a
    variable the phase substitution can eliminate. -/
theorem termInv_ticked {t : TCtl} {p : Pending} (ht : termInv t)
    (hown : t.owed = some p) :
    termInv { t with owed := some { p with ticked := true } } := by
  obtain ⟨pc, reg, cap, msg, lab, capLab, msgLab, ctl, rel, owed⟩ := t
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, hreg4, hph⟩ := ht
  refine ⟨fun r => hcap r, fun r => hcapLab r, fun r => hrel r,
    fun r hr => hmsg r hr, hregout, hreg4, ?_⟩
  rcases hph with (⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hreg, hmsg1⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, hinsq, hpc, hr3, hr4, hr2, hr5, hr6, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hr3, hr4, hr5, hr2, hr6, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hr2, hr3, hr4, hr5, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hr6ne, hr3lt, hr6eq2, hr4, hr5, hr2, hmsg1⟩ |
    ⟨q, ho, hinsq, hpc, hr6z, hr3z, hr4, hr5, hr2, hmsg1⟩ | ⟨ho, hpc⟩)
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    refine Or.inr ?_
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hr3, hr4, hr2, hr5, hr6,
      hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hr3, hr4, hr5, hr2, hr6,
      hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hr3, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hr3, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hr3, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hr2, hr3, hr4, hr5, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hr3, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, hr6, hr3, hr4, hr5, hr2,
      hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, by assumption, by assumption,
      by assumption, hr4, hr5, hr2, hmsg1⟩
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    rw [hqp] at hinsq
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨{p with ticked := true}, rfl, hinsq, hpc, by assumption, by assumption,
      hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim

end Gabbro.Core.Goal.M1.ProbB
