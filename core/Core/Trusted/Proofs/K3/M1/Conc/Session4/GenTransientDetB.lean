module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenTransientStepB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  Determinacy of transient runs of the generalised session body
  (`transientB_det_sessGen`, the `F1/FamB3` pattern of `transientB_det_f1`):
  a transient run from an all-zero control holding no answer is determined by
  its script, since the only instructions it can meet are the five body
  instructions, whose executions are unique, the take is always take-none in
  an answer-free execution, a run the script cannot take ends where it stands,
  and the labels a step leaves are irrelevant to the duration sum and the
  final timing state. The emit step is extracted in `GenTransientStepB`.
-/

/-- The control after the silent payload read at address `3`: register `2`
    holds the payload of the held answer (none here, so `0`), at the next
    address. -/
def sessPostMsgPayload (t : TCtl) : TCtl :=
  (t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
    (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
      t.ctlLab)).next

/-- A transient run of the generalised session body is determined by its
    script: two runs from all-zero answer-free controls at one address, with
    the same script and starting timing state, end in the same state after
    the same total duration, in the same number of steps. -/
theorem transientB_det_sessGen {C : Code} {outFirst : Bool}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = 4 ∧ i = (if outFirst then .send 0 2 0 0 false none else .ask 0)) ∨
      (pc = 5 ∧ i = .take 1 0) ∨ (pc = 6 ∧ i = .msgPayload 2 1) ∨
      (pc = 7 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 8 ∧ i = .jump 5))
    {x x' : Execution} {hw : Hw} {c i : Nat}
    (hxnr : ∀ j c' m, x.event j ≠ some (.recv c' m))
    (hx'nr : ∀ j c' m, x'.event j ≠ some (.recv c' m))
    {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} :
    ∀ {n : Nat} {t : TCtl} {w w1 ds1 : Nat} {sc : List TChoice},
      TransientB x C hw c i done fw n t w w1 ds1 sc →
      ∀ {n2 : Nat} {t2 : TCtl} {w2 ds2 : Nat},
        TransientB x' C hw c i done fw n2 t2 w w2 ds2 sc →
        t.pc = t2.pc → (∀ r, t.reg r = 0) → (∀ r, t2.reg r = 0) →
        (∀ r, t.msg r = none) → (∀ r, t2.msg r = none) →
        t.ctl = [] → t2.ctl = [] → n = n2 ∧ w1 = w2 ∧ ds1 = ds2 := by
  have hInstr6 : ∀ pc i, C.instr pc = some i →
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 4 ∧ i = .ask 0) ∨
      (pc = 5 ∧ i = .take 1 0) ∨ (pc = 6 ∧ i = .msgPayload 2 1) ∨
      (pc = 7 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 8 ∧ i = .jump 5) :=
    fun pc i h => instrCases_sessGen_six hInstr h
  intro n t w w1 ds1 sc h1
  induction h1 with
  | @done done fw t w =>
      intro n2 t2 w2 ds2 h2 _ _ _ _ _ _ _
      cases h2
      exact ⟨rfl, rfl, rfl⟩
  | @silent done fw n t t' ins w w' ds sc lab hinstr htrans hpass hsil htail ih =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ |
        ⟨hpc1, rins⟩) := hInstr6 t.pc ins hinstr
      · rw [rins] at hsil
        cases hsil
      · rw [rins] at hsil
        cases hsil
      · subst rins
        cases hsil with
        | take m q j msg hev hqid _ _ =>
            exact (hxnr j c msg hev).elim
        | takeNone m q _ =>
            cases h2 with
            | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 hsil2 htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                  ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hinstr2
                · rw [rins2] at hsil2
                  cases hsil2
                · rw [rins2] at hsil2
                  cases hsil2
                · subst rins2
                  cases hsil2 with
                  | take m2 q2 j2 msg2 hev2 hqid2 _ _ =>
                      exact (hx'nr j2 c msg2 hev2).elim
                  | takeNone m2 q2 _ =>
                      have hdureq : hw.dur (.take 1 0) w (t.view (.take 1 0)) =
                          hw.dur (.take 1 0) w (t2.view (.take 1 0)) := by
                        rw [view_eq_of_reg_zero_sessGen hpc hreg1 hreg2
                          (Or.inr (Or.inl rfl))]
                      have ht1 : (sessPostTake t).takenPayload (.take 1 0) = 0 := rfl
                      have ht2 : (sessPostTake t2).takenPayload (.take 1 0) = 0 := rfl
                      have hregpost1 : ∀ r, (sessPostTake t).reg r = 0 := hreg1
                      have hregpost2' : ∀ r, (sessPostTake t2).reg r = 0 := hreg2
                      have htouch : t.touchOf (sessPostTake t) (.take 1 0) =
                          t2.touchOf (sessPostTake t2) (.take 1 0) :=
                        touchOf_eq_of_reg_zero_sessGen hpc (by show t.pc + 1 = t2.pc + 1; rw [hpc])
                          hreg1 hreg2 hregpost1 hregpost2' (Or.inr (Or.inl rfl))
                          (by rw [ht1, ht2])
                      rw [← hdureq] at htail2
                      change TransientB x' C hw c i
                        (done ++ [(c, hw.dur (.take 1 0) w (t.view (.take 1 0)))]) fw n2
                        { sessPostTake t2 with lab := lab2 }
                        (hw.touch w (.take 1 0) (t2.touchOf (sessPostTake t2) (.take 1 0)))
                        w2 ds2 sc at htail2
                      rw [← htouch] at htail2
                      have hpc' : (sessPostTake t).pc = (sessPostTake t2).pc := by
                        show t.pc + 1 = t2.pc + 1
                        rw [hpc]
                      have hmsgpost1 : ∀ r, (sessPostTake t).msg r = none := by
                        intro r
                        by_cases hr1 : r = 1
                        · subst hr1
                          rfl
                        · show (if r = 1 then none else t.msg r) = none
                          simp only [hr1, ↓reduceIte]
                          exact hmsg1 r
                      have hmsgpost2 : ∀ r, (sessPostTake t2).msg r = none := by
                        intro r
                        by_cases hr1 : r = 1
                        · subst hr1
                          rfl
                        · show (if r = 1 then none else t2.msg r) = none
                          simp only [hr1, ↓reduceIte]
                          exact hmsg2 r
                      obtain ⟨hn, hw', hd⟩ := ih htail2 hpc' hregpost1 hregpost2'
                        hmsgpost1 hmsgpost2 hctl1 hctl2
                      exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
            | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 _ hem2 _ _ htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                  ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hinstr2
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · rw [rins2] at hem2
                  cases hem2
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
            | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
                  ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
            | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
                  ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
            | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
                have hinstr2 : C.instr t2.pc = some (.take 1 0) := by
                  rw [← hpc]
                  exact hinstr
                exact (hnotfits2 ⟨.take 1 0, hinstr2, htrans, hpass⟩).elim
      · subst rins
        cases hsil with
        | msgPayload r m =>
            have hmsg11 : t.msg 1 = none := hmsg1 1
            have hregpost1 : ∀ r, (sessPostMsgPayload t).reg r = 0 := by
              intro r
              by_cases hr2' : r = 2
              · subst hr2'
                simp only [sessPostMsgPayload, TCtl.next, TCtl.put, hmsg11, Option.elim_none,
                  ↓reduceIte]
              · simp only [sessPostMsgPayload, TCtl.next, TCtl.put, hr2', ↓reduceIte]
                exact hreg1 r
            cases h2 with
            | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 _ _ hsil2
                htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                  ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hinstr2
                · rw [rins2] at hsil2
                  cases hsil2
                · rw [rins2] at hsil2
                  cases hsil2
                · exact absurd hpc (by omega)
                · subst rins2
                  cases hsil2 with
                  | msgPayload r2 m2 =>
                      have hmsg21 : t2.msg 1 = none := hmsg2 1
                      have hregpost2 : ∀ r, (sessPostMsgPayload t2).reg r = 0 := by
                        intro r
                        by_cases hr2' : r = 2
                        · subst hr2'
                          simp only [sessPostMsgPayload, TCtl.next, TCtl.put, hmsg21,
                            Option.elim_none, ↓reduceIte]
                        · simp only [sessPostMsgPayload, TCtl.next, TCtl.put, hr2',
                            ↓reduceIte]
                          exact hreg2 r
                      have hdureq : hw.dur (.msgPayload 2 1) w (t.view (.msgPayload 2 1)) =
                          hw.dur (.msgPayload 2 1) w (t2.view (.msgPayload 2 1)) := by
                        rw [view_eq_of_reg_zero_sessGen hpc hreg1 hreg2
                          (Or.inr (Or.inr (Or.inl rfl)))]
                      have htouch : t.touchOf (sessPostMsgPayload t) (.msgPayload 2 1) =
                          t2.touchOf (sessPostMsgPayload t2) (.msgPayload 2 1) :=
                        touchOf_eq_of_reg_zero_sessGen hpc (by show t.pc + 1 = t2.pc + 1; rw [hpc])
                          hreg1 hreg2 hregpost1 hregpost2
                          (Or.inr (Or.inr (Or.inl rfl)))
                          (by rw [takenPayload_sessGen (Or.inr (Or.inl rfl)),
                            takenPayload_sessGen (Or.inr (Or.inl rfl))])
                      rw [← hdureq] at htail2
                      change TransientB x' C hw c i
                        (done ++ [(c, hw.dur (.msgPayload 2 1) w (t.view (.msgPayload 2 1)))])
                        fw n2 { sessPostMsgPayload t2 with lab := lab2 }
                        (hw.touch w (.msgPayload 2 1)
                          (t2.touchOf (sessPostMsgPayload t2) (.msgPayload 2 1)))
                        w2 ds2 sc at htail2
                      rw [← htouch] at htail2
                      have hpc' : (sessPostMsgPayload t).pc = (sessPostMsgPayload t2).pc := by
                        show t.pc + 1 = t2.pc + 1
                        rw [hpc]
                      obtain ⟨hn, hw', hd⟩ := ih htail2 hpc' hregpost1 hregpost2
                        hmsg1 hmsg2 hctl1 hctl2
                      exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
            | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 _ hem2 _ _ htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                  ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hinstr2
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · rw [rins2] at hem2
                  cases hem2
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
            | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
                  ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
            | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
                  ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
            | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
                have hinstr2 : C.instr t2.pc = some (.msgPayload 2 1) := by
                  rw [← hpc]
                  exact hinstr
                exact (hnotfits2 ⟨.msgPayload 2 1, hinstr2, htrans, hpass⟩).elim
      · rw [rins] at hsil
        cases hsil
      · subst rins
        cases hsil with
        | jump k =>
            cases h2 with
            | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 hsil2 htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                  ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hinstr2
                · rw [rins2] at hsil2
                  cases hsil2
                · rw [rins2] at hsil2
                  cases hsil2
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · subst rins2
                  cases hsil2 with
                  | jump k2 =>
                      have hdureq : hw.dur (.jump 5) w (t.view (.jump 5)) =
                          hw.dur (.jump 5) w (t2.view (.jump 5)) := by
                        rw [view_eq_of_reg_zero_sessGen hpc hreg1 hreg2
                          (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
                      have htouch : t.touchOf { t with pc := 5 } (.jump 5) =
                          t2.touchOf { t2 with pc := 5 } (.jump 5) :=
                        touchOf_eq_of_reg_zero_sessGen hpc rfl
                          hreg1 hreg2 hreg1 hreg2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                          (by rw [takenPayload_sessGen (Or.inr (Or.inr (Or.inr rfl))),
                            takenPayload_sessGen (Or.inr (Or.inr (Or.inr rfl)))])
                      rw [← hdureq, ← htouch] at htail2
                      obtain ⟨hn, hw', hd⟩ := ih htail2 rfl hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
                      exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
            | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 _ hem2 _ _ htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                  ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hinstr2
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · exact absurd hpc (by omega)
                · rw [rins2] at hem2
                  cases hem2
            | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
                  ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
            | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
                  ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
            | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
                have hinstr2 : C.instr t2.pc = some (.jump 5) := by
                  rw [← hpc]
                  exact hinstr
                exact (hnotfits2 ⟨.jump 5, hinstr2, htrans, hpass⟩).elim
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpass _ hem _ _ htail ih =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ |
        ⟨hpc1, rins⟩) := hInstr6 t.pc ins hinstr
      · subst rins
        have ht'eq : t' = t.next := by
          cases hem with
          | send q p label channel released auth ai hAuth => rfl
        rw [ht'eq] at ih hem
        exact transientB_det_sessGen_emit_step hInstr6 hinstr htrans hpass hem ih h2 hpc
          hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
      · subst rins
        have ht'eq : t' = t.next := by
          cases hem with
          | ask qq => rfl
        rw [ht'eq] at ih hem
        exact transientB_det_sessGen_emit_step hInstr6 hinstr htrans hpass hem ih h2 hpc
          hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · subst rins
        have ht'eq : t' = t.next := by
          cases hem with
          | send q p label channel released auth ai hAuth => rfl
        rw [ht'eq] at ih hem
        exact transientB_det_sessGen_emit_step hInstr6 hinstr htrans hpass hem ih h2 hpc
          hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
      · rw [rins] at hem
        cases hem
  | @clock done fw n t w w' ds cr v sc lab hinstr _ _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
        hInstr6 t.pc _ hinstr <;> cases rins
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr _ _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
        hInstr6 t.pc _ hinstr <;> cases rins
  | @halt done fw n t w w' ds sc hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
        hInstr6 t.pc _ hinstr <;> cases rins
  | @redirect done fw n t w w' ds sc pc' hcond htail ih =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
      cases h2 with
      | @redirect done2 fw2 n2 t2 w2 w2' ds2 sc2 pc2 hcond2 htail2 =>
          exact ih htail2 rfl hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
      | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
          have hfits : TChoice.FitsB x' C hw c i fw t2 (.redirect pc') := by
            intro hsf
            rcases hcond hsf with ⟨r, tg, hi, hk⟩ | ⟨tg, hi, hk⟩
            · refine Or.inl ⟨r, tg, ?_, ?_⟩
              · rw [← hpc]
                exact hi
              · rcases hk with hk | hk
                · exact Or.inl hk
                · exact Or.inr (by rw [← hpc]; exact hk)
            · refine Or.inr ⟨tg, ?_, ?_⟩
              · rw [← hpc]
                exact hi
              · rw [← hpc]
                exact hk
          exact (hnotfits2 hfits).elim
  | @forward done fw n t w w' ds r k off order ty width v lb a' sc idx hinstr _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
        hInstr6 t.pc _ hinstr <;> cases rins
  | @pass done fw n t w w' ds ins sc hinstr hpass _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
        hInstr6 t.pc ins hinstr <;> subst rins <;>
        simp only [Instr.passable] at hpass <;> cases hpass
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
        hInstr6 t.pc _ hinstr <;> cases rins
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
        hInstr6 t.pc _ hinstr <;> cases rins
  | @allocP done fw n t w w' ds k st pages label purpose sc base hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
        hInstr6 t.pc _ hinstr <;> cases rins
  | @squash done fw t w ch sc hnotfits =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hmsg1 hmsg2 hctl1 hctl2
      cases h2 with
      | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
          hpass2 _ _ =>
          have hinstrt : C.instr t.pc = some ins2 := by
            rw [hpc]
            exact hinstr2
          exact (hnotfits ⟨ins2, hinstrt, htrans2, hpass2⟩).elim
      | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
          hpass2 _ _ _ _ _ =>
          have hinstrt : C.instr t.pc = some ins2 := by
            rw [hpc]
            exact hinstr2
          exact (hnotfits ⟨ins2, hinstrt, htrans2, hpass2⟩).elim
      | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
            ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
      | @stale done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb j f c' l' sc2
          idx hinstr2 _ _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
            ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
      | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
            ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
      | @forward done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb a' sc idx hinstr2 _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
            ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
      | @pass done2 fw2 n2 t2 w2 w2' ds2 ins2 sc2 hinstr2 hpass2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
            ⟨-, rins2⟩) := hInstr6 t2.pc ins2 hinstr2 <;> subst rins2 <;>
            simp only [Instr.passable] at hpass2 <;> cases hpass2
      | @alloc done2 fw2 n2 t2 w2 w2' ds2 k size label kind purpose layout exec sc2
          base hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
            ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
      | @allocS done2 fw2 n2 t2 w2 w2' ds2 k st size label kind purpose layout exec sc2
          base hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
            ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
      | @allocP done2 fw2 n2 t2 w2 w2' ds2 k st pages label purpose sc2 base hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
            ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
      | @redirect done2 fw2 n2 t2 w2 w2' ds2 sc2 pc2 hcond2 _ =>
          have hfits : TChoice.FitsB x C hw c i fw t (.redirect pc2) := by
            intro hsf
            rcases hcond2 hsf with ⟨r, tg, hi, hk⟩ | ⟨tg, hi, hk⟩
            · refine Or.inl ⟨r, tg, ?_, ?_⟩
              · rw [hpc]
                exact hi
              · rcases hk with hk | hk
                · exact Or.inl hk
                · exact Or.inr (by rw [hpc]; exact hk)
            · refine Or.inr ⟨tg, ?_, ?_⟩
              · rw [hpc]
                exact hi
              · rw [hpc]
                exact hk
          exact (hnotfits hfits).elim
      | @squash done2 fw2 t2 w2 ch2 sc2 _ =>
          exact ⟨rfl, rfl, rfl⟩
      | @current done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb sc2 a
          hinstr2 _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩ |
            ⟨-, rins2⟩) := hInstr6 t2.pc _ hinstr2 <;> cases rins2
  | @current done fw n t w w' ds r k off order ty width v lb sc a hinstr _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
        hInstr6 t.pc _ hinstr <;> cases rins

end Gabbro.Core.Goal.M1.Session4
