module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.RunsBEndsStep

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emitting step of a `p_ends` thread (assignment K3-W8, continuation r4): the ask
  and the loop send preserve `endsInvX` in the pending phase of the step, and no other
  instruction emits.
-/

/-- An emitting step of a `p_ends` thread is the ask or the send: it preserves the
    invariant (in the pending phase of the step). -/
theorem endsInvX_emit {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = 2 ∧ i = .ask 0) ∨ (pc = 3 ∧ i = .take 1 0) ∨
      (pc = 4 ∧ i = .msgPayload 2 1) ∨ (pc = 5 ∧ i = .branch 2 7) ∨
      (pc = 6 ∧ i = .stop) ∨ (pc = 7 ∧ i = .take 1 0) ∨
      (pc = 8 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 9 ∧ i = .jump 7))
    {x : Execution} {hw : Hw} {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev}
    {cell w : Nat}
    (ht : endsInvX x t) (hown : t.owed = none) (hins : C.instr t.pc = some ins)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i
      (t.atJoin C.joinAt) ins e t') :
    (e = .ask 0 0 ∨ ∃ m, e = .send 0 m 0 false none ∧ m.qid = 0 ∧ m.payload = 0) ∧
    endsInvX x { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, cell, w, false⟩ } := by
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, hlink, hph⟩ := ht
  have hins' : ∀ pc, t.pc = pc → C.instr pc = some ins := fun pc hpc => hpc ▸ hins
  have hreg0 : t.reg 0 = 0 := hregout 0 (fun h => Nat.succ_ne_zero 1 h.symm)
  rcases hph with (⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hregpay, hmsg1, hbad⟩ |
    ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1⟩ | ⟨ho, hpc, hreg, hmsg1⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
    ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩)
  · -- pc = 2, the ask.
    have hie : ins = .ask 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 2 ins (hins' 2 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem
    cases hem with
    | ask q =>
      refine ⟨Or.inl ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (t.atJoin C.joinAt).reg 0 = 0
        exact hreg0
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r hr; exact hregout r hr
      · intro j m hjm
        have hnone : t.msg 1 = none := hmsg1
        change t.msg 1 = some (j, m) at hjm
        rw [hnone] at hjm
        cases hjm
      · apply Or.inr
        apply Or.inl
        refine ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hreg, hmsg1⟩
        show t.pc + 1 = 3
        rw [hpc]
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 3 ins (hins' 3 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .msgPayload 2 1 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 4 ins (hins' 4 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .branch 2 7 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 5 ins (hins' 5 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 7 ins (hins' 7 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .stop := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 6 ins (hins' 6 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · -- pc = 8, the send.
    have hie : ins = .send 0 0 0 0 false none := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 8 ins (hins' 8 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem
    cases hem with
    | @send q p label channel released auth ai hAuth =>
      have hai : ai = none := hAuth
      refine ⟨Or.inr ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hai]
        exact ⟨_, rfl, hreg0, hreg0⟩
      · intro r; exact hcap r
      · intro r; exact hcapLab r
      · intro r; exact hrel r
      · intro r hr; exact hmsg r hr
      · intro r hr; exact hregout r hr
      · intro j m hjm
        exact hlink j m hjm
      · apply Or.inr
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
        apply Or.inl
        refine ⟨⟨ins, _, _, cell, w, false⟩, rfl, hie, ?_, hreg, hmsg1, hbad⟩
        show t.pc + 1 = 9
        rw [hpc]
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .jump 7 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 9 ins (hins' 9 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim

end Gabbro.Core.Goal.M1.ProbB
