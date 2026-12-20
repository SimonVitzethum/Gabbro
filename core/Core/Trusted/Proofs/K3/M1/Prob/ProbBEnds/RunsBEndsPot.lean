module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.RunsBEndsClass2

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The potential steps of a `p_ends` thread (assignment K3-W8, continuation r4): a
  silent or emitting step does not increase the path potential, except into the loop,
  where the remembered nonzero answer carries the tick bound instead.
-/

/-- A silent step of a `p_ends` thread does not increase the potential, or lands in
    the loop with its remembered nonzero answer. -/
theorem endsPot_silent {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = pEndsD.length ∧ i = .ask 0) ∨ (pc = pEndsD.length + 1 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 2 ∧ i = .msgPayload 2 1) ∨ (pc = pEndsD.length + 3 ∧ i = .branch 2 (pEndsD.length + 5)) ∨
      (pc = pEndsD.length + 4 ∧ i = .stop) ∨ (pc = pEndsD.length + 5 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 6 ∧ i = .send 0 0 0 0 false none)
      ∨ (pc = pEndsD.length + 7 ∧ i = .jump (pEndsD.length + 5)))
    {x : Execution} {hashf : Nat → Nat → Nat} {n : Nat} {t t' : TCtl} {ins : Instr}
    {cell w : Nat}
    (ht : endsInvX x t) (hown : t.owed = none) (hins : C.instr t.pc = some ins)
    (hs : Silent x hashf 0 n (t.atJoin C.joinAt) ins t') :
    endsPot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, cell, w, false⟩ }
      ≤ endsPot t ∨ endsBadRecv x := by
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, hlink, hph⟩ := ht
  have hins' : ∀ pc, t.pc = pc → C.instr pc = some ins := fun pc hpc => hpc ▸ hins
  rcases hph with (⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hregpay, hmsg1, hbad⟩ |
    ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1⟩ | ⟨ho, hpc, hreg, hmsg1⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩)
  · have hie : ins = .ask 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 6 ins (hins' 6 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs
  · rw [ho] at hown; cases hown
  · have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 7 ins (hins' 7 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | take m q j msg hev hqid _ _ _ =>
      refine Or.inl ?_
      simp only [endsPot, endsPot0, hown, hpc, TCtl.atJoin, Bool.false_eq_true, ↓reduceIte]; omega
    | takeNone m q _ =>
      refine Or.inl ?_
      simp only [endsPot, endsPot0, hown, hpc, TCtl.atJoin, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [ho] at hown; cases hown
  · have hie : ins = .msgPayload 2 1 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 8 ins (hins' 8 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | msgPayload r m =>
      refine Or.inl ?_
      simp only [endsPot, endsPot0, hown, hpc, TCtl.atJoin, TCtl.next, TCtl.put,
        Bool.false_eq_true, ↓reduceIte]; omega
  · rw [ho] at hown; cases hown
  · have hie : ins = .branch 2 (pEndsD.length + 5) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 9 ins (hins' 9 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | branchTaken r k hr0 =>
      refine Or.inr ?_
      rcases hmsg1 with hnone | ⟨j, m, hjm, hqid⟩
      · have hz : (t.atJoin C.joinAt).reg 2 = 0 := by
          show t.reg 2 = 0
          rw [hreg]
          simp only [endsPayload, hnone, Option.elim_none, Nat.zero_mod]
        exact absurd hz hr0
      · have hpay : m.payload ≠ 0 := by
          intro hp
          apply hr0
          show t.reg 2 = 0
          rw [hreg]
          simp only [endsPayload, hjm, Option.elim_some, hp, Nat.zero_mod]
        obtain ⟨_, hlinkj⟩ := hlink j m hjm
        exact ⟨j, m, hlinkj, hqid, hpay⟩
    | branchNext r k hr0 =>
      refine Or.inl ?_
      simp only [endsPot, endsPot0, hown, hpc, TCtl.branched, TCtl.atJoin, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [ho] at hown; cases hown
  · exact Or.inr hbad
  · rw [ho] at hown; cases hown
  · have hie : ins = .stop := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 10 ins (hins' 10 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs
  · rw [ho] at hown; cases hown
  · exact Or.inr hbad
  · rw [ho] at hown; cases hown
  · exact Or.inr hbad
  · rw [ho] at hown; cases hown

/-- An emitting step of a `p_ends` thread does not increase the potential, or lands in
    the loop with its remembered nonzero answer. -/
theorem endsPot_emit {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = pEndsD.length ∧ i = .ask 0) ∨ (pc = pEndsD.length + 1 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 2 ∧ i = .msgPayload 2 1) ∨ (pc = pEndsD.length + 3 ∧ i = .branch 2 (pEndsD.length + 5)) ∨
      (pc = pEndsD.length + 4 ∧ i = .stop) ∨ (pc = pEndsD.length + 5 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 6 ∧ i = .send 0 0 0 0 false none)
      ∨ (pc = pEndsD.length + 7 ∧ i = .jump (pEndsD.length + 5)))
    {x : Execution} {hw : Hw} {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev}
    {cell w : Nat}
    (ht : endsInvX x t) (hown : t.owed = none) (hins : C.instr t.pc = some ins)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i
      (t.atJoin C.joinAt) ins e t') :
    endsPot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, cell, w, false⟩ }
      ≤ endsPot t ∨ endsBadRecv x := by
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, hlink, hph⟩ := ht
  have hins' : ∀ pc, t.pc = pc → C.instr pc = some ins := fun pc hpc => hpc ▸ hins
  rcases hph with (⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hregpay, hmsg1, hbad⟩ |
    ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1⟩ | ⟨ho, hpc, hreg, hmsg1⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩)
  · have hie : ins = .ask 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 6 ins (hins' 6 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem
    cases hem with
    | ask q =>
      refine Or.inl ?_
      simp only [endsPot, endsPot0, hown, hpc, TCtl.atJoin, TCtl.next, Bool.false_eq_true, ↓reduceIte]; omega
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 7 ins (hins' 7 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .msgPayload 2 1 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 8 ins (hins' 8 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .branch 2 (pEndsD.length + 5) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 9 ins (hins' 9 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 11 ins (hins' 11 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .stop := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 10 ins (hins' 10 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · exact Or.inr hbad
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .jump (pEndsD.length + 5) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 13 ins (hins' 13 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim

end Gabbro.Core.Goal.M1.ProbB
