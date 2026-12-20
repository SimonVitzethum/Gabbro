module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.RunsBTerm

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The silent step of a `p_term` thread (assignment K3-W8): `termInv_silent` from
  `RunsBTerm.lean`, split out for file size.
-/


/-- A silent step of a `p_term` thread preserves the invariant (in the pending phase
    of the step) and does not increase the potential. -/
theorem termInv_silent {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = pTermD.length ∧ i = .ask 0) ∨ (pc = pTermD.length + 1 ∧ i = .const 3 0) ∨
      (pc = pTermD.length + 2 ∧ i = .const 4 10) ∨ (pc = pTermD.length + 3 ∧ i = .const 5 1) ∨
      (pc = pTermD.length + 4 ∧ i = .take 1 0) ∨ (pc = pTermD.length + 5 ∧ i = .msgPayload 2 1) ∨
      (pc = pTermD.length + 6 ∧ i = .branch 2 (pTermD.length + 10)) ∨ (pc = pTermD.length + 7 ∧ i = .arith .add 3 3 5) ∨
      (pc = pTermD.length + 8 ∧ i = .arith .sub 6 4 3) ∨ (pc = pTermD.length + 9 ∧ i = .branch 6 (pTermD.length + 4)) ∨
      (pc = pTermD.length + 10 ∧ i = .stop))
    {x : Execution} {hashf : Nat → Nat → Nat} {n : Nat} {t t' : TCtl} {ins : Instr}
    {cell w : Nat}
    (ht : termInv t) (hown : t.owed = none) (hins : C.instr t.pc = some ins)
    (hs : Silent x hashf 0 n (t.atJoin C.joinAt) ins t') :
    termInv { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, cell, w, false⟩ } ∧
    termPot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, cell, w, false⟩ }
      ≤ termPot t := by
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, _, hph⟩ := ht
  have hins' : ∀ pc, t.pc = pc → C.instr pc = some ins := fun pc hpc => hpc ▸ hins
  rcases hph with (⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hr3, hr4, hr2, hr5, hr6, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr2, hr5, hr6, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hr6, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ | ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ | ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ | ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ | ⟨p, ho, -, hpc, hr2, hr3, hr4, hr5, hmsg1⟩ |
    ⟨ho, hpc, hr2, hr3, hr4, hr5, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr6, hr3, hr6eq, hr4, hr5, hr2, hmsg1⟩ |
    ⟨p, ho, -, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩)
  · -- pc = pTermD.length, ins = ask: no silent constructor.
    have hie : ins = .ask 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 7 ins (hins' 7 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 1, const 3 0.
    have hie : ins = .const 3 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 8 ins (hins' 8 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | const r v =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r
        by_cases hr : r = 3
        · subst hr
          simp only [TCtl.put, TCtl.next, ↓reduceIte]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, hr, ↓reduceIte]
          exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, h3, ↓reduceIte]
        exact hregout r h2 h3 h4 h5 h6
      · exact Or.inr (by simp only [TCtl.next, TCtl.put, TCtl.atJoin, hpc]; omega)
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_,
          ?_, ?_⟩)))
        · simp only [TCtl.next, TCtl.put, TCtl.atJoin, hpc]
        · intro r
          by_cases hr : r = 3
          · subst hr
            simp only [TCtl.put, TCtl.next, ↓reduceIte]
          · simp only [TCtl.put, TCtl.next, TCtl.atJoin, hr, ↓reduceIte]
            exact hreg r
        · exact hmsg1
      · simp only [termPot, termPot0, TCtl.next, TCtl.put, TCtl.atJoin, hpc, hreg 3,
          hown, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl _
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 2, const 4 10.
    have hie : ins = .const 4 10 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 9 ins (hins' 9 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | const r v =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r
        by_cases hr : r = 4
        · subst hr
          simp only [TCtl.put, TCtl.next, ↓reduceIte]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, hr, ↓reduceIte]
          exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, h4, ↓reduceIte]
        exact hregout r h2 h3 h4 h5 h6
      · exact Or.inr (by simp only [TCtl.next, TCtl.put, TCtl.atJoin, hpc]; omega)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))
        · simp only [TCtl.next, TCtl.put, TCtl.atJoin, hpc]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, ↓reduceIte]
          exact hreg 3
        · simp only [TCtl.put, TCtl.next, ↓reduceIte]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, ↓reduceIte]
          exact hreg 2
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, ↓reduceIte]
          exact hreg 5
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, ↓reduceIte]
          exact hreg 6
        · exact hmsg1
      · simp only [termPot, termPot0, TCtl.next, TCtl.put, TCtl.atJoin, hpc, hreg 3,
          hown, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl _
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 3, const 5 1.
    have hie : ins = .const 5 1 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 10 ins (hins' 10 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | const r v =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r
        by_cases hr : r = 5
        · subst hr
          simp only [TCtl.put, TCtl.next, ↓reduceIte]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, hr, ↓reduceIte]
          exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, h5, ↓reduceIte]
        exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, ↓reduceIte]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))
        · simp only [TCtl.next, TCtl.put, TCtl.atJoin, hpc]
        · exact hr3
        · exact hr4
        · simp only [TCtl.put, TCtl.next, ↓reduceIte]
        · exact hr2
        · exact hr6
        · exact hmsg1
      · simp only [termPot, termPot0, TCtl.next, TCtl.put, TCtl.atJoin, hpc, hr3,
          hown, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl _
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 4, take 1 0.
    have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 11 ins (hins' 11 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    have hreg0 : t.reg 0 = 0 :=
      hregout 0 (fun h => Nat.succ_ne_zero 1 h.symm) (fun h => Nat.succ_ne_zero 2 h.symm)
        (fun h => Nat.succ_ne_zero 3 h.symm) (fun h => Nat.succ_ne_zero 4 h.symm)
        (fun h => Nat.succ_ne_zero 5 h.symm)
    cases hs with
    | @take m q j msg hev hqid _ _ _ =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr
        by_cases hr1 : r = 1
        · subst hr1
          exact (hr rfl).elim
        · simp only [hr1, ↓reduceIte]
          exact hmsg r hr
      · intro r h2 h3 h4 h5 h6; exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.branched, TCtl.atJoin]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hr3, hr4, hr5, hr2, ?_⟩)))))))))
        · simp only [TCtl.atJoin, hpc]
        · exact Or.inr ⟨j, msg, rfl, by rw [hqid]; exact hreg0⟩
      · simp only [termPot, termPot0, TCtl.atJoin, hpc, hr3, hown, Bool.false_eq_true,
          ↓reduceIte]
        exact Nat.le_refl _
    | @takeNone m q _ =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr
        by_cases hr1 : r = 1
        · subst hr1
          exact (hr rfl).elim
        · simp only [hr1, ↓reduceIte]
          exact hmsg r hr
      · intro r h2 h3 h4 h5 h6; exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.branched, TCtl.atJoin]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hr3, hr4, hr5, hr2,
          Or.inl rfl⟩)))))))))
        simp only [TCtl.atJoin, hpc]
      · simp only [termPot, termPot0, TCtl.atJoin, hpc, hr3, hown, Bool.false_eq_true,
          ↓reduceIte]
        exact Nat.le_refl _
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 5, msgPayload 2 1.
    have hie : ins = .msgPayload 2 1 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 12 ins (hins' 12 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | msgPayload r m =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r
        by_cases hr : r = 2
        · subst hr
          simp only [TCtl.put, TCtl.next, ↓reduceIte]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, hr, ↓reduceIte]
          exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, h2, ↓reduceIte]
        exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, ↓reduceIte]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, ?_, hr4,
          hr5, ?_, hmsg1⟩)))))))))))
        · simp only [TCtl.next, TCtl.put, TCtl.atJoin, hpc]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, ↓reduceIte]
          exact hr3
        · simp only [termPayload, TCtl.put, TCtl.next, ↓reduceIte]
      · simp only [termPot, termPot0, TCtl.next, TCtl.put, TCtl.atJoin, hpc, hr3,
          hown, Bool.false_eq_true, show ¬ ((3 : Nat) = 2) from (by intro h; cases h), ↓reduceIte]
        exact sub1_add_one_le (six_le_mul_sub hr3)
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 6, branch on the payload.
    have hie : ins = .branch 2 (pTermD.length + 10) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 13 ins (hins' 13 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | branchTaken r k hr0 =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6; exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.branched, TCtl.atJoin]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hr0, hr3, hr4, hr5,
          hmsg1⟩)))))))))))))))
        simp only [TCtl.branched, TCtl.atJoin, hpc]
      · simp only [termPot, termPot0, TCtl.branched, TCtl.atJoin, hpc, hr3, hown,
          Bool.false_eq_true, ↓reduceIte]
        exact two_le_sub_one (six_le_mul_sub hr3)
    | branchNext r k hr0 =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6; exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.branched, TCtl.atJoin]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hr3, hr4, hr5, hr0,
          hmsg1⟩)))))))))))))
        simp only [TCtl.branched, TCtl.atJoin, hpc]
      · simp only [termPot, termPot0, TCtl.branched, TCtl.atJoin, hpc, hr3, hown,
          Bool.false_eq_true, ↓reduceIte]
        exact sub_two_add_one_le (six_le_mul_sub hr3)
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 7, add 3 3 5.
    have hie : ins = .arith .add 3 3 5 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 14 ins (hins' 14 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | arith o r a b =>
      have hreg3c : ({ ((t.atJoin C.joinAt).put 3 (ArithOp.eval .add
            ((t.atJoin C.joinAt).reg 3) ((t.atJoin C.joinAt).reg 5))
          (joinLabel (joinLabel ((t.atJoin C.joinAt).lab 3)
            ((t.atJoin C.joinAt).lab 5)) (t.atJoin C.joinAt).ctlLab)).next with
          owed := some ⟨ins, t.view ins, t.touchOf
            ((t.atJoin C.joinAt).put 3 (ArithOp.eval .add
              ((t.atJoin C.joinAt).reg 3) ((t.atJoin C.joinAt).reg 5))
            (joinLabel (joinLabel ((t.atJoin C.joinAt).lab 3)
              ((t.atJoin C.joinAt).lab 5)) (t.atJoin C.joinAt).ctlLab)).next ins, cell, w,
            false⟩ } : TCtl).reg 3 = t.reg 3 + 1 := by
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, ArithOp.eval, hr5, ↓reduceIte]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hr3 ten_lt_two_pow)
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r
        by_cases hr : r = 3
        · subst hr
          simp only [TCtl.put, TCtl.next, ↓reduceIte]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, hr, ↓reduceIte]
          exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, h3, ↓reduceIte]
        exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, ↓reduceIte]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, ?_, hr4, hr5, hr2, hmsg1⟩)))))))))))))))))
        · simp only [TCtl.next, TCtl.put, TCtl.atJoin, hpc]
        · rw [hreg3c]; exact hr3
      · simp only [termPot, termPot0, TCtl.next, TCtl.put, TCtl.atJoin, hpc,
          hown, ArithOp.eval, hr5, Bool.false_eq_true, ↓reduceIte]
        have hmod : (t.reg 3 + 1) % 2 ^ 64 = t.reg 3 + 1 :=
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hr3 ten_lt_two_pow)
        rw [hmod]
        exact add_pot_aux hr3
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 10 (taken stop): no silent constructor for stop.
    have hie : ins = .stop := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 17 ins (hins' 17 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 8, sub 6 4 3.
    have hie : ins = .arith .sub 6 4 3 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 15 ins (hins' 15 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | arith o r a b =>
      have hreg3lt : t.reg 3 < 2 ^ 64 := Nat.lt_of_le_of_lt hr3 ten_lt_two_pow
      have hreg6c : ({ ((t.atJoin C.joinAt).put 6 (ArithOp.eval .sub
            ((t.atJoin C.joinAt).reg 4) ((t.atJoin C.joinAt).reg 3))
          (joinLabel (joinLabel ((t.atJoin C.joinAt).lab 4)
            ((t.atJoin C.joinAt).lab 3)) (t.atJoin C.joinAt).ctlLab)).next with
          owed := some ⟨ins, t.view ins, t.touchOf
            ((t.atJoin C.joinAt).put 6 (ArithOp.eval .sub
              ((t.atJoin C.joinAt).reg 4) ((t.atJoin C.joinAt).reg 3))
            (joinLabel (joinLabel ((t.atJoin C.joinAt).lab 4)
              ((t.atJoin C.joinAt).lab 3)) (t.atJoin C.joinAt).ctlLab)).next ins, cell, w,
            false⟩ } : TCtl).reg 6 = 10 - t.reg 3 := by
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, ArithOp.eval, hr4, ↓reduceIte,
          Nat.mod_eq_of_lt hreg3lt]
        rw [show (10 : Nat) + 2 ^ 64 - t.reg 3 = (10 - t.reg 3) + 2 ^ 64 from by
          rw [Nat.add_comm (10 : Nat) (2 ^ 64), Nat.add_sub_assoc hr3 (2 ^ 64),
            Nat.add_comm (2 ^ 64) (10 - t.reg 3)], Nat.add_mod_right]
        exact Nat.mod_eq_of_lt
          (Nat.lt_of_le_of_lt (Nat.sub_le 10 (t.reg 3)) ten_lt_two_pow)
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r
        by_cases hr : r = 6
        · subst hr
          simp only [TCtl.put, TCtl.next, ↓reduceIte]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, hr, ↓reduceIte]
          exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, h6, ↓reduceIte]
        exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, ↓reduceIte]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, ?_, hr3, hr4, hr5,
          hr2, hmsg1⟩)))))))))))))))))))
        · simp only [TCtl.next, TCtl.put, TCtl.atJoin, hpc]
        · rw [hreg6c]
          simp only [TCtl.put, TCtl.next, TCtl.atJoin,
            show ¬ ((3 : Nat) = 6) from (by intro h; cases h), ↓reduceIte]
      · simp only [termPot, termPot0, TCtl.next, TCtl.put, TCtl.atJoin, hpc,
          hown, Bool.false_eq_true, show ¬ ((3 : Nat) = 6) from (by intro h; cases h), ↓reduceIte]
        exact Nat.le_refl _
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 9, branch on the counter difference.
    have hie : ins = .branch 6 (pTermD.length + 4) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 16 ins (hins' 16 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | branchTaken r k hr0 =>
      have hr0' : t.reg 6 ≠ 0 := hr0
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6; exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.branched, TCtl.atJoin]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hr0, ?_, hr6, hr4, hr5, hr2,
          hmsg1⟩)))))))))))))))))))))
        · simp only [TCtl.branched, TCtl.atJoin, hpc]
        · show t.reg 3 < 10
          exact Nat.lt_of_le_of_ne hr3 (fun hh => hr0' (by rw [hr6, hh]))
      · show termPot0 11 (t.reg 3) + 1 ≤ termPot t
        simp only [termPot, termPot0, hpc, hown, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl _
    | branchNext r k hr0 =>
      have hr0' : t.reg 6 = 0 := hr0
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r h2 h3 h4 h5 h6; exact hregout r h2 h3 h4 h5 h6
      · refine Or.inl ?_
        simp only [TCtl.branched, TCtl.atJoin]
        exact hr4
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hr0, ?_, hr4, hr5, hr2,
          hmsg1⟩))))))))))))))))))))))
        · simp only [TCtl.branched, TCtl.atJoin, hpc]
        · show t.reg 3 = 10
          exact le_antisymm hr3 (Nat.sub_eq_zero_iff_le.mp (hr6.symm.trans hr0'))
      · show termPot0 (t.pc + 1) (t.reg 3) + 1 ≤ termPot t
        rw [hpc]
        show termPot0 17 (t.reg 3) + 1 ≤ termPot t
        simp only [termPot, termPot0, hpc, hown, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_add_left 2 _
  · rw [ho] at hown; cases hown
  · rw [ho] at hown; cases hown
  · -- pc = pTermD.length + 10 (next stop): no silent constructor for stop.
    have hie : ins = .stop := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 17 ins (hins' 17 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs

end Gabbro.Core.Goal.M1.ProbB
