module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenProbStepB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  The emit step of transient determinacy for the generalised session body
  (assignment K3-W5 r6, extracted from the induction of `GenTransientDetB`
  so each declaration elaborates within its heartbeat budget): a transient
  emit step (the head ask, the head send or the loop send) is determined by
  its script, up to the labels the step leaves.
-/

/-- The six instruction cases of the generalised session body, with the head
    instruction made concrete by the parameter. -/
theorem instrCases_sessGen_six {C : Code} {outFirst : Bool}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = 1 ∧ i = (if outFirst then .send 0 2 0 0 false none else .ask 0)) ∨
      (pc = 2 ∧ i = .take 1 0) ∨ (pc = 3 ∧ i = .msgPayload 2 1) ∨
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 5 ∧ i = .jump 2))
    {pc : Nat} {i : Instr} (h : C.instr pc = some i) :
    (pc = 1 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 1 ∧ i = .ask 0) ∨
    (pc = 2 ∧ i = .take 1 0) ∨ (pc = 3 ∧ i = .msgPayload 2 1) ∨
    (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 5 ∧ i = .jump 2) := by
  rcases hInstr pc i h with ⟨hpc, rins⟩ | h | h | h | h
  · by_cases ho : outFirst = true
    · subst ho
      simp only [↓reduceIte] at rins
      exact Or.inl ⟨hpc, rins⟩
    · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
      subst hf
      have rins' : i = .ask 0 := rins
      exact Or.inr (Or.inl ⟨hpc, rins'⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- Emit step case of transient determinacy for the generalised session
    body: a generic transient emit step is determined by its script, up to
    the labels. -/
theorem transientB_det_sessGen_emit_step {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = 1 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 1 ∧ i = .ask 0) ∨
      (pc = 2 ∧ i = .take 1 0) ∨ (pc = 3 ∧ i = .msgPayload 2 1) ∨
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 5 ∧ i = .jump 2))
    {x x' : Execution} {hw : Hw} {c i : Nat}
    {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl}
    {w w' ds : Nat} {sc : List TChoice} {ins : Instr} {e : Ev} {lab : Reg → Nat}
    (hinstr : C.instr t.pc = some ins)
    (htrans : ins.transient hw.specBarrier hw.specFollowsCode = true)
    (hpass : ins.passable = false)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i t ins e t.next)
    (ih : ∀ {n2 : Nat} {t2 : TCtl} {w2 ds2 : Nat},
      TransientB x' C hw c i (done ++ [(c, hw.dur ins w (t.view ins))]) (e.stores ++ fw) n2
        t2 (hw.touch w ins (t.touchOf t.next ins)) w2 ds2 sc →
      t.next.pc = t2.pc → (∀ r, t.next.reg r = 0) → (∀ r, t2.reg r = 0) →
      (∀ r, t.next.msg r = none) → (∀ r, t2.msg r = none) →
      t.next.ctl = [] → t2.ctl = [] → n = n2 ∧ w' = w2 ∧ ds = ds2)
    {n2 : Nat} {t2 : TCtl} {w2 ds2 : Nat}
    (h2 : TransientB x' C hw c i done fw n2 t2 w w2 ds2 (.step :: sc))
    (hpc : t.pc = t2.pc) (hreg1 : ∀ r, t.reg r = 0) (hreg2 : ∀ r, t2.reg r = 0)
    (hmsg1 : ∀ r, t.msg r = none) (hmsg2 : ∀ r, t2.msg r = none)
    (hctl1 : t.ctl = []) (hctl2 : t2.ctl = []) :
    n + 1 = n2 ∧ w' = w2 ∧ hw.dur ins w (t.view ins) + ds = ds2 := by
  obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ |
    ⟨hpc1, rins⟩) := hInstr t.pc ins hinstr
  · subst rins
    have hestores : e.stores = [] := by
      cases hem with
      | send q p label channel released auth ai hAuth => rfl
    rw [hestores] at ih
    cases h2 with
    | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 _ _ hsil2 _ =>
        obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
          ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr t2.pc ins2 hinstr2
        · rw [rins2] at hsil2
          cases hsil2
        · rw [rins2] at hsil2
          cases hsil2
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
    | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
        hpass2 _ hem2 _ _ htail2 =>
        obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
          ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr t2.pc ins2 hinstr2
        · subst rins2
          cases hem2 with
          | send q2 p2 label2 channel2 released2 auth2 ai2 hAuth2 =>
              simp only [AuthIdx] at hAuth2
              subst hAuth2
              have hdureq : hw.dur (.send 0 2 0 0 false none) w
                    (t.view (.send 0 2 0 0 false none)) =
                  hw.dur (.send 0 2 0 0 false none) w
                    (t2.view (.send 0 2 0 0 false none)) := by
                rw [view_eq_of_reg_zero_sessGen hpc hreg1 hreg2
                  (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
              have hpc' : t.next.pc = t2.next.pc := by
                show t.pc + 1 = t2.pc + 1
                rw [hpc]
              have htouch : t.touchOf t.next (.send 0 2 0 0 false none) =
                  t2.touchOf t2.next (.send 0 2 0 0 false none) :=
                touchOf_eq_of_reg_zero_sessGen hpc hpc'
                  hreg1 hreg2 hreg1 hreg2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                  (by rw [takenPayload_sessGen (Or.inr (Or.inr (Or.inl rfl))),
                    takenPayload_sessGen (Or.inr (Or.inr (Or.inl rfl)))])
              rw [← hdureq, ← htouch] at htail2
              simp only [Ev.stores] at htail2
              obtain ⟨hn, hw', hd⟩ := ih htail2 hpc' hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
              exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
        · have hinstr2' : C.instr t.pc = some (.ask 0) := by
            rw [hpc]
            rw [rins2] at hinstr2
            exact hinstr2
          have hcontra := hinstr.symm.trans hinstr2'
          cases hcontra
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
    | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
        obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
          ⟨-, rins2⟩) := hInstr t2.pc _ hinstr2 <;> cases rins2
    | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
        obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
          ⟨-, rins2⟩) := hInstr t2.pc _ hinstr2 <;> cases rins2
    | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
        have hinstr2 : C.instr t2.pc = some (.send 0 2 0 0 false none) := by
          rw [← hpc]
          exact hinstr
        exact (hnotfits2 ⟨.send 0 2 0 0 false none, hinstr2, htrans, hpass⟩).elim
  · subst rins
    have hestores : e.stores = [] := by
      cases hem with
      | ask qq => rfl
    rw [hestores] at ih
    cases h2 with
    | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 _ _ hsil2 _ =>
        obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
          ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr t2.pc ins2 hinstr2
        · rw [rins2] at hsil2
          cases hsil2
        · rw [rins2] at hsil2
          cases hsil2
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
    | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
        hpass2 _ hem2 _ _ htail2 =>
        obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
          ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr t2.pc ins2 hinstr2
        · have hinstr2' : C.instr t.pc = some (.send 0 2 0 0 false none) := by
            rw [hpc]
            rw [rins2] at hinstr2
            exact hinstr2
          have hcontra := hinstr.symm.trans hinstr2'
          cases hcontra
        · subst rins2
          cases hem2 with
          | ask qq2 =>
              have hdureq : hw.dur (.ask 0) w (t.view (.ask 0)) =
                  hw.dur (.ask 0) w (t2.view (.ask 0)) := by
                rw [view_eq_of_reg_zero_sessGen hpc hreg1 hreg2 (Or.inl rfl)]
              have hpc' : t.next.pc = t2.next.pc := by
                show t.pc + 1 = t2.pc + 1
                rw [hpc]
              have htouch : t.touchOf t.next (.ask 0) =
                  t2.touchOf t2.next (.ask 0) :=
                touchOf_eq_of_reg_zero_sessGen hpc hpc'
                  hreg1 hreg2 hreg1 hreg2 (Or.inl rfl)
                  (by rw [takenPayload_sessGen (Or.inl rfl),
                    takenPayload_sessGen (Or.inl rfl)])
              rw [← hdureq, ← htouch] at htail2
              simp only [Ev.stores] at htail2
              obtain ⟨hn, hw', hd⟩ := ih htail2 hpc' hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
              exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
    | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
        obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
          ⟨-, rins2⟩) := hInstr t2.pc _ hinstr2 <;> cases rins2
    | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
        obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
          ⟨-, rins2⟩) := hInstr t2.pc _ hinstr2 <;> cases rins2
    | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
        have hinstr2 : C.instr t2.pc = some (.ask 0) := by
          rw [← hpc]
          exact hinstr
        exact (hnotfits2 ⟨.ask 0, hinstr2, htrans, hpass⟩).elim
  · rw [rins] at hem
    cases hem
  · rw [rins] at hem
    cases hem
  · subst rins
    have hestores : e.stores = [] := by
      cases hem with
      | send q p label channel released auth ai hAuth => rfl
    rw [hestores] at ih
    cases h2 with
    | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 _ _ hsil2 _ =>
        obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
          ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr t2.pc ins2 hinstr2
        · rw [rins2] at hsil2
          cases hsil2
        · rw [rins2] at hsil2
          cases hsil2
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · rw [rins2] at hsil2
          cases hsil2
        · exact absurd hpc (by omega)
    | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
        hpass2 _ hem2 _ _ htail2 =>
        obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
          ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr t2.pc ins2 hinstr2
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · exact absurd hpc (by omega)
        · subst rins2
          cases hem2 with
          | send q2 p2 label2 channel2 released2 auth2 ai2 hAuth2 =>
              simp only [AuthIdx] at hAuth2
              subst hAuth2
              have hdureq : hw.dur (.send 0 2 0 0 false none) w
                    (t.view (.send 0 2 0 0 false none)) =
                  hw.dur (.send 0 2 0 0 false none) w
                    (t2.view (.send 0 2 0 0 false none)) := by
                rw [view_eq_of_reg_zero_sessGen hpc hreg1 hreg2
                  (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
              have hpc' : t.next.pc = t2.next.pc := by
                show t.pc + 1 = t2.pc + 1
                rw [hpc]
              have htouch : t.touchOf t.next (.send 0 2 0 0 false none) =
                  t2.touchOf t2.next (.send 0 2 0 0 false none) :=
                touchOf_eq_of_reg_zero_sessGen hpc hpc'
                  hreg1 hreg2 hreg1 hreg2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                  (by rw [takenPayload_sessGen (Or.inr (Or.inr (Or.inl rfl))),
                    takenPayload_sessGen (Or.inr (Or.inr (Or.inl rfl)))])
              rw [← hdureq, ← htouch] at htail2
              simp only [Ev.stores] at htail2
              obtain ⟨hn, hw', hd⟩ := ih htail2 hpc' hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
              exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
        · exact absurd hpc (by omega)
    | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
        obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
          ⟨-, rins2⟩) := hInstr t2.pc _ hinstr2 <;> cases rins2
    | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
        obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
          ⟨-, rins2⟩) := hInstr t2.pc _ hinstr2 <;> cases rins2
    | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
        have hinstr2 : C.instr t2.pc = some (.send 0 2 0 0 false none) := by
          rw [← hpc]
          exact hinstr
        exact (hnotfits2 ⟨.send 0 2 0 0 false none, hinstr2, htrans, hpass⟩).elim
  · rw [rins] at hem
    cases hem

end Gabbro.Core.Goal.M1.Session4
