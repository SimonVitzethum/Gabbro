module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.RunsBEnds

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The silent step of a `p_ends` thread (assignment K3-W8, continuation r4): a take
  (to its answer or to none), the payload read, the branch on the payload and the
  loop jump preserve `endsInvX` in the pending phase of the step.
-/

/-- The instruction table of `p_ends` in the form the step lemmas read. -/
theorem ends_instr_cases_form {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = pEndsD.length ∧ i = .ask 0) ∨ (pc = pEndsD.length + 1 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 2 ∧ i = .msgPayload 2 1) ∨ (pc = pEndsD.length + 3 ∧ i = .branch 2 (pEndsD.length + 5)) ∨
      (pc = pEndsD.length + 4 ∧ i = .stop) ∨ (pc = pEndsD.length + 5 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 6 ∧ i = .send 0 0 0 0 false none)
      ∨ (pc = pEndsD.length + 7 ∧ i = .jump (pEndsD.length + 5))) :
    ∀ pc i, C.instr pc = some i →
      (pc = pEndsD.length ∧ i = .ask 0) ∨ (pc = pEndsD.length + 1 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 2 ∧ i = .msgPayload 2 1) ∨ (pc = pEndsD.length + 3 ∧ i = .branch 2 (pEndsD.length + 5)) ∨
      (pc = pEndsD.length + 4 ∧ i = .stop) ∨ (pc = pEndsD.length + 5 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 6 ∧ i = .send 0 0 0 0 false none)
      ∨ (pc = pEndsD.length + 7 ∧ i = .jump (pEndsD.length + 5)) :=
  hInstr

/-- A silent step of a `p_ends` thread preserves the invariant (in the pending phase
    of the step). -/
theorem endsInvX_silent {C : Code}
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
    endsInvX x { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, cell, w, false⟩ } := by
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
  · -- pc = pEndsD.length, ins = ask: no silent constructor.
    have hie : ins = .ask 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 6 ins (hins' 6 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs
  · rw [ho] at hown; cases hown
  · -- pc = pEndsD.length + 1, take 1 0 (first take).
    have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 7 ins (hins' 7 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    have hreg0 : t.reg 0 = 0 :=
      hregout 0 (fun h => Nat.succ_ne_zero 1 h.symm)
    cases hs with
    | @take m q j msg hev hqid _ _ _ =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr
        by_cases hr1 : r = 1
        · subst hr1
          exact (hr rfl).elim
        · simp only [hr1, ↓reduceIte]
          exact hmsg r hr
      · intro r hr; exact hregout r hr
      · intro j' m' hjm'
        simp only [↓reduceIte] at hjm'
        have hj : j' = j := (congrArg Prod.fst (Option.some.inj hjm')).symm
        have hm : m' = msg := (congrArg Prod.snd (Option.some.inj hjm')).symm
        subst hj
        subst hm
        exact ⟨by rw [hqid]; exact hreg0, hev⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hreg, ?_⟩)))
        · simp only [TCtl.atJoin, hpc]
        · exact Or.inr ⟨j, msg, rfl, by rw [hqid]; exact hreg0⟩
    | @takeNone m q _ =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr
        by_cases hr1 : r = 1
        · subst hr1
          exact (hr rfl).elim
        · simp only [hr1, ↓reduceIte]
          exact hmsg r hr
      · intro r hr; exact hregout r hr
      · intro j' m' hjm'
        simp only [↓reduceIte] at hjm'
        cases hjm'
      · refine Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hreg, Or.inl rfl⟩)))
        simp only [TCtl.atJoin, hpc]
  · rw [ho] at hown; cases hown
  · -- pc = pEndsD.length + 2, msgPayload 2 1.
    have hie : ins = .msgPayload 2 1 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 8 ins (hins' 8 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | msgPayload r m =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r
        by_cases hr : r = 2
        · subst hr
          simp only [TCtl.put, TCtl.next, ↓reduceIte]
        · simp only [TCtl.put, TCtl.next, TCtl.atJoin, hr, ↓reduceIte]
          exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r hr
        simp only [TCtl.put, TCtl.next, TCtl.atJoin, hr, ↓reduceIte]
        exact hregout r hr
      · intro j m' hjm'
        exact hlink j m' hjm'
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, ?_, hmsg1⟩)))))
        · simp only [TCtl.next, TCtl.put, TCtl.atJoin, hpc]
        · simp only [endsPayload, TCtl.put, TCtl.next, ↓reduceIte]
  · rw [ho] at hown; cases hown
  · -- pc = pEndsD.length + 3, branch on the payload.
    have hie : ins = .branch 2 (pEndsD.length + 5) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 9 ins (hins' 9 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | branchTaken r k hr0 =>
      have hbad : endsBadRecv x := by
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
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r hr; exact hregout r hr
      · intro j m' hjm'
        exact hlink j m' hjm'
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inl
        refine ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hr0, hreg, hmsg1, hbad⟩
        rfl
    | branchNext r k hr0 =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r hr; exact hregout r hr
      · intro j m' hjm'
        exact hlink j m' hjm'
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hr0, hmsg1⟩)))))))))
        show t.pc + 1 = pEndsD.length + 4
        rw [hpc]
  · rw [ho] at hown; cases hown
  · -- pc = pEndsD.length + 5, take 1 0 (loop take).
    have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 11 ins (hins' 11 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    have hreg0 : t.reg 0 = 0 :=
      hregout 0 (fun h => Nat.succ_ne_zero 1 h.symm)
    cases hs with
    | @take m q j msg hev hqid _ _ _ =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr
        by_cases hr1 : r = 1
        · subst hr1
          exact (hr rfl).elim
        · simp only [hr1, ↓reduceIte]
          exact hmsg r hr
      · intro r hr; exact hregout r hr
      · intro j' m' hjm'
        simp only [↓reduceIte] at hjm'
        have hj : j' = j := (congrArg Prod.fst (Option.some.inj hjm')).symm
        have hm : m' = msg := (congrArg Prod.snd (Option.some.inj hjm')).symm
        subst hj
        subst hm
        exact ⟨by rw [hqid]; exact hreg0, hev⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hreg,
          ?_, hbad⟩)))))))))))
        · simp only [TCtl.atJoin, hpc]
        · exact Or.inr ⟨j, msg, rfl, by rw [hqid]; exact hreg0⟩
    | @takeNone m q _ =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr
        by_cases hr1 : r = 1
        · subst hr1
          exact (hr rfl).elim
        · simp only [hr1, ↓reduceIte]
          exact hmsg r hr
      · intro r hr; exact hregout r hr
      · intro j' m' hjm'
        simp only [↓reduceIte] at hjm'
        cases hjm'
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hreg,
          Or.inl rfl, hbad⟩)))))))))))
        simp only [TCtl.atJoin, hpc]
  · rw [ho] at hown; cases hown
  · -- pc = pEndsD.length + 4, ins = stop: no silent constructor.
    have hie : ins = .stop := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 10 ins (hins' 10 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs
  · rw [ho] at hown; cases hown
  · -- pc = pEndsD.length + 6, ins = send: no silent constructor.
    have hie : ins = .send 0 0 0 0 false none := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 12 ins (hins' 12 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs
  · rw [ho] at hown; cases hown
  · -- pc = pEndsD.length + 7, jump 11.
    have hie : ins = .jump (pEndsD.length + 5) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 13 ins (hins' 13 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hs
    cases hs with
    | jump k =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r hr; exact hregout r hr
      · intro j m' hjm'
        exact hlink j m' hjm'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, rfl, hreg, hmsg1, hbad⟩))))))))))))))
  · rw [ho] at hown; cases hown

end Gabbro.Core.Goal.M1.ProbB
