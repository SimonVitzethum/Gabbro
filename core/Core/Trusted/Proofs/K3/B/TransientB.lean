module

public import Core.Trusted.Proofs.K3.B.DetB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Determinacy of transient runs at `p0` (assignment K3-B4): a transient run from an all-zero
  control is determined by its script, since the only instructions it can meet are the send and
  the jump, whose executions are unique, a run the script cannot take ends where it stands, and
  the labels a step leaves are irrelevant to the duration sum and the final timing state.
-/

/-- A transient run of `p0` is determined by its script: two runs from all-zero controls at one
    address, with the same script and starting timing state, end in the same state after the
    same total duration, in the same number of steps. -/
theorem transientB_det_p0 {x x' : Execution} {hw : Hw} {c i : Nat}
    {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} :
    ∀ {n : Nat} {t : TCtl} {w w1 ds1 : Nat} {sc : List TChoice},
      TransientB x (M0.code p0) hw c i done fw n t w w1 ds1 sc →
      ∀ {n2 : Nat} {t2 : TCtl} {w2 ds2 : Nat},
        TransientB x' (M0.code p0) hw c i done fw n2 t2 w w2 ds2 sc →
        t.pc = t2.pc → (∀ r, t.reg r = 0) → (∀ r, t2.reg r = 0) →
        t.ctl = [] → t2.ctl = [] → n = n2 ∧ w1 = w2 ∧ ds1 = ds2 := by
  intro n t w w1 ds1 sc h1
  induction h1 with
  | @done done fw t w =>
      intro n2 t2 w2 ds2 h2 _ _ _ _ _
      cases h2
      exact ⟨rfl, rfl, rfl⟩
  | @silent done fw n t t' ins w w' ds sc lab hinstr htrans hpass hsil htail ih =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hctl1 hctl2
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hinstr
      · rw [rins] at hsil
        cases hsil
      · subst rins
        cases hsil with
        | jump k =>
            cases h2 with
            | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 hsil2 htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                  p0_code_instr_cases t2.pc ins2 hinstr2
                · have hcontra : False := by omega
                  cases hcontra
                · subst rins2
                  cases hsil2 with
                  | jump k2 =>
                      have hdureq : hw.dur (.jump 0) w (t.view (.jump 0)) =
                          hw.dur (.jump 0) w (t2.view (.jump 0)) := by
                        rw [view_eq_of_reg_zero hpc hreg1 hreg2 (Or.inr rfl)]
                      have htouch : t.touchOf t' (.jump 0) = t2.touchOf t2' (.jump 0) :=
                        touchOf_eq_of_reg_zero hpc rfl hreg1 hreg2 hreg1 hreg2 (Or.inr rfl)
                      rw [← hdureq, ← htouch] at htail2
                      obtain ⟨hn, hw', hd⟩ := ih htail2 rfl hreg1 hreg2 hctl1 hctl2
                      exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
            | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 _ hem2 _ _ htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                  p0_code_instr_cases t2.pc ins2 hinstr2
                · have hcontra : False := by omega
                  cases hcontra
                · rw [rins2] at hem2
                  cases hem2
            | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
                  cases rins2
            | @stale done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb j f c' l' sc2
                idx hinstr2 _ _ _ _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
                  cases rins2
            | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
                  cases rins2
            | @forward done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb a' sc2
                idx hinstr2 _ _ _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
                  cases rins2
            | @pass done2 fw2 n2 t2 w2 w2' ds2 ins2 sc2 hinstr2 hpass2 _ =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                  p0_code_instr_cases t2.pc ins2 hinstr2
                · have hcontra : False := by omega
                  cases hcontra
                · subst rins2
                  simp only [Instr.passable] at hpass2
                  cases hpass2
            | @alloc done2 fw2 n2 t2 w2 w2' ds2 k size label kind purpose layout exec sc2
                base hinstr2 _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
                  cases rins2
            | @allocS done2 fw2 n2 t2 w2 w2' ds2 k st size label kind purpose layout exec sc2
                base hinstr2 _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
                  cases rins2
            | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
                have hinstr2 : (M0.code p0).instr t2.pc = some (.jump 0) := by
                  rw [← hpc]
                  exact hinstr
                exact (hnotfits2 ⟨.jump 0, hinstr2, htrans, hpass⟩).elim
            | @current done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb sc2 a
                hinstr2 _ _ _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
                  cases rins2
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpass _ hem _ _ htail ih =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hctl1 hctl2
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hinstr
      · subst rins
        have ht'eq : t' = t.next := by
          cases hem with
          | send q p label channel released auth ai hAuth => rfl
        rw [ht'eq] at ih
        cases h2 with
        | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 _ _ hsil2 _ =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hinstr2
            · have hcontra : False := by omega
              cases hcontra
            · rw [rins2] at hsil2
              cases hsil2
        | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
            hpass2 _ hem2 _ _ htail2 =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hinstr2
            · subst rins2
              cases hem2 with
              | send q p label channel released auth ai hAuth =>
                  simp only [AuthIdx] at hAuth
                  subst hAuth
                  have hdureq : hw.dur (.send 0 0 0 0 false none) w
                        (t.view (.send 0 0 0 0 false none)) =
                      hw.dur (.send 0 0 0 0 false none) w
                        (t2.view (.send 0 0 0 0 false none)) := by
                    rw [view_eq_of_reg_zero hpc hreg1 hreg2 (Or.inl rfl)]
                  have hpc' : t.next.pc = t2.next.pc := by
                    show t.pc + 1 = t2.pc + 1
                    rw [hpc]
                  have htouch : t.touchOf t.next (.send 0 0 0 0 false none) =
                      t2.touchOf t2.next (.send 0 0 0 0 false none) :=
                    touchOf_eq_of_reg_zero hpc hpc' hreg1 hreg2 hreg1 hreg2 (Or.inl rfl)
                  rw [← hdureq, ← htouch] at htail2
                  simp only [Ev.stores] at htail2
                  obtain ⟨hn, hw', hd⟩ := ih htail2 rfl hreg1 hreg2 hctl1 hctl2
                  exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
            · have hcontra : False := by omega
              cases hcontra
        | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
            obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
              cases rins2
        | @stale done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb j f c' l' sc2
            idx hinstr2 _ _ _ _ =>
            obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
              cases rins2
        | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
            obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
              cases rins2
        | @forward done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb a' sc2
            idx hinstr2 _ _ _ =>
            obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
              cases rins2
        | @pass done2 fw2 n2 t2 w2 w2' ds2 ins2 sc2 hinstr2 hpass2 _ =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hinstr2
            · subst rins2
              simp only [Instr.passable] at hpass2
              cases hpass2
            · have hcontra : False := by omega
              cases hcontra
        | @alloc done2 fw2 n2 t2 w2 w2' ds2 k size label kind purpose layout exec sc2
            base hinstr2 _ =>
            obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
              cases rins2
        | @allocS done2 fw2 n2 t2 w2 w2' ds2 k st size label kind purpose layout exec sc2
            base hinstr2 _ =>
            obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
              cases rins2
        | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
            have hinstr2 : (M0.code p0).instr t2.pc = some (.send 0 0 0 0 false none) := by
              rw [← hpc]
              exact hinstr
            exact (hnotfits2 ⟨.send 0 0 0 0 false none, hinstr2, htrans, hpass⟩).elim
        | @current done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb sc2 a
            hinstr2 _ _ _ =>
            obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
              cases rins2
      · rw [rins] at hem
        cases hem
  | @clock done fw n t w w' ds cr v sc lab hinstr _ _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr _ _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @halt done fw n t w w' ds sc hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @redirect done fw n t w w' ds sc pc' hcond htail ih =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hctl1 hctl2
      cases h2 with
      | @redirect done2 fw2 n2 t2 w2' ds2 sc2 pc2 hcond2 htail2 =>
          exact ih htail2 rfl hreg1 hreg2 hctl1 hctl2
      | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
          have hfits : TChoice.FitsB x' (M0.code p0) hw c i fw t2 (.redirect pc') := by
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
      obtain (⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @pass done fw n t w w' ds ins sc hinstr hpass _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc ins hinstr
      · subst rins
        simp only [Instr.passable] at hpass
        cases hpass
      · subst rins
        simp only [Instr.passable] at hpass
        cases hpass
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @squash done fw t w ch sc hnotfits =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hctl1 hctl2
      cases h2 with
      | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
          hpass2 _ _ =>
          exact (hnotfits ⟨ins2, hinstr2, htrans2, hpass2⟩).elim
      | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
          hpass2 _ _ _ _ _ =>
          exact (hnotfits ⟨ins2, hinstr2, htrans2, hpass2⟩).elim
      | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @stale done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb j f c' l' sc2
          idx hinstr2 _ _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @forward done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb a' sc2
          idx hinstr2 _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @pass done2 fw2 n2 t2 w2 w2' ds2 ins2 sc2 hinstr2 hpass2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc ins2 hinstr2
          · subst rins2
            simp only [Instr.passable] at hpass2
            cases hpass2
          · subst rins2
            simp only [Instr.passable] at hpass2
            cases hpass2
      | @alloc done2 fw2 n2 t2 w2 w2' ds2 k size label kind purpose layout exec sc2
          base hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @allocS done2 fw2 n2 t2 w2 w2' ds2 k st size label kind purpose layout exec sc2
          base hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @redirect done2 fw2 n2 t2 w2' ds2 sc2 pc2 hcond2 _ =>
          have hfits : TChoice.FitsB x (M0.code p0) hw c i fw t (.redirect pc2) := by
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
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
  | @current done fw n t w w' ds r k off order ty width v lb sc a hinstr _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins

end Gabbro.Core.Goal
