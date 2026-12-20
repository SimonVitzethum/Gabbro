module

public import Core.Trusted.Proofs.K3.BP.DetB
public import Core.Trusted.Proofs.K3.BP.DetBStep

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
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hinstr
      · subst rins
        cases hsil with
        | const r v =>
            cases h2 with
            | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 hsil2 htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                  p0_code_instr_cases t2.pc ins2 hinstr2
                · rw [rins2] at hsil2 htail2 ⊢
                  cases hsil2 with
                  | const r2 v2 =>
                      have hdureq : hw.dur (.const 0 0) w (t.view (.const 0 0)) =
                          hw.dur (.const 0 0) w (t2.view (.const 0 0)) := by
                        rw [view_eq_of_reg_zero hpc hreg1 hreg2 (Or.inr (Or.inr rfl))]
                      have hpc' : (t.put 0 0 t.ctlLab).next.pc =
                          (t2.put 0 0 t2.ctlLab).next.pc := by
                        show t.pc + 1 = t2.pc + 1
                        rw [hpc]
                      have hreg1' : ∀ r, ((t.put 0 0 t.ctlLab).next).reg r = 0 :=
                        fun r => by
                          by_cases hr : r = 0
                          · subst hr
                            simp only [TCtl.next, TCtl.put, ↓reduceIte, Nat.zero_mod]
                          · simp only [TCtl.next, TCtl.put, hr, ↓reduceIte]
                            exact hreg1 r
                      have hreg2' : ∀ r, ((t2.put 0 0 t2.ctlLab).next).reg r = 0 :=
                        fun r => by
                          by_cases hr : r = 0
                          · subst hr
                            simp only [TCtl.next, TCtl.put, ↓reduceIte, Nat.zero_mod]
                          · simp only [TCtl.next, TCtl.put, hr, ↓reduceIte]
                            exact hreg2 r
                      have htouch : t.touchOf (t.put 0 0 t.ctlLab).next (.const 0 0) =
                          t2.touchOf (t2.put 0 0 t2.ctlLab).next (.const 0 0) :=
                        touchOf_eq_of_reg_zero hpc hpc' hreg1 hreg2 hreg1' hreg2' (Or.inr (Or.inr rfl))
                      rw [← hdureq, ← htouch] at htail2
                      obtain ⟨hn, hw', hd⟩ := ih htail2 hpc' hreg1' hreg2' hctl1 hctl2
                      exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
                · have hcontra : False := by omega
                  cases hcontra
                · have hcontra : False := by omega
                  cases hcontra
            | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 _ hem2 _ _ htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                  p0_code_instr_cases t2.pc ins2 hinstr2
                · rw [rins2] at hem2
                  cases hem2
                · have hcontra : False := by omega
                  cases hcontra
                · rw [rins2] at hem2
                  cases hem2
            | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) :=
                  p0_code_instr_cases t2.pc _ hinstr2 <;> cases rins2
            | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) :=
                  p0_code_instr_cases t2.pc _ hinstr2 <;> cases rins2
            | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
                have hinstr2 : (M0.code p0).instr t2.pc = some (.const 0 0) := by
                  rw [← hpc]
                  exact hinstr
                exact (hnotfits2 ⟨.const 0 0, hinstr2, htrans, hpass⟩).elim
      · rw [rins] at hsil
        cases hsil
      · subst rins
        cases hsil with
        | jump k =>
            cases h2 with
            | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 hsil2 htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                  p0_code_instr_cases t2.pc ins2 hinstr2
                · have hcontra : False := by omega
                  cases hcontra
                · have hcontra : False := by omega
                  cases hcontra
                · subst rins2
                  cases hsil2 with
                  | jump k2 =>
                      have hdureq : hw.dur (.jump 3) w (t.view (.jump 3)) =
                          hw.dur (.jump 3) w (t2.view (.jump 3)) := by
                        rw [view_eq_of_reg_zero hpc hreg1 hreg2 (Or.inr (Or.inl rfl))]
                      have htouch : t.touchOf { t with pc := 3 } (.jump 3) =
                          t2.touchOf { t2 with pc := 3 } (.jump 3) :=
                        touchOf_eq_of_reg_zero hpc rfl hreg1 hreg2 hreg1 hreg2 (Or.inr (Or.inl rfl))
                      rw [← hdureq, ← htouch] at htail2
                      obtain ⟨hn, hw', hd⟩ := ih htail2 rfl hreg1 hreg2 hctl1 hctl2
                      exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
            | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
                hpass2 _ hem2 _ _ htail2 =>
                obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                  p0_code_instr_cases t2.pc ins2 hinstr2
                · have hcontra : False := by omega
                  cases hcontra
                · have hcontra : False := by omega
                  cases hcontra
                · rw [rins2] at hem2
                  cases hem2
            | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
                  cases rins2
            | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
                obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
                  cases rins2
            | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
                have hinstr2 : (M0.code p0).instr t2.pc = some (.jump 3) := by
                  rw [← hpc]
                  exact hinstr
                exact (hnotfits2 ⟨.jump 3, hinstr2, htrans, hpass⟩).elim
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpass _ hem _ _ htail ih =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hctl1 hctl2
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hinstr
      · subst rins
        cases hem
      · subst rins
        have ht'eq : t' = t.next := by
          cases hem with
          | send q p label channel released auth ai hAuth => rfl
        rw [ht'eq] at ih
        have hestores : e.stores = [] := by
          cases hem with
          | send q p label channel released auth ai hAuth => rfl
        rw [hestores] at ih
        cases h2 with
        | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 _ _ hsil2 _ =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hinstr2
            · have hcontra : False := by omega
              cases hcontra
            · rw [rins2] at hsil2
              cases hsil2
            · have hcontra : False := by omega
              cases hcontra
        | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
            hpass2 _ hem2 _ _ htail2 =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hinstr2
            · have hcontra : False := by omega
              cases hcontra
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
                  obtain ⟨hn, hw', hd⟩ := ih htail2 hpc' hreg1 hreg2 hctl1 hctl2
                  exact ⟨by rw [hn], hw', by rw [hdureq, hd]⟩
            · have hcontra : False := by omega
              cases hcontra
        | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
            obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
              cases rins2
        | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
            obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
              cases rins2
        | @squash done2 fw2 t2 w2 ch sc2 hnotfits2 =>
            have hinstr2 : (M0.code p0).instr t2.pc = some (.send 0 0 0 0 false none) := by
              rw [← hpc]
              exact hinstr
            exact (hnotfits2 ⟨.send 0 0 0 0 false none, hinstr2, htrans, hpass⟩).elim
      · rw [rins] at hem
        cases hem
  | @clock done fw n t w w' ds cr v sc lab hinstr _ _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr _ _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @halt done fw n t w w' ds sc hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @redirect done fw n t w w' ds sc pc' hcond htail ih =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hctl1 hctl2
      cases h2 with
      | @redirect done2 fw2 n2 t2 w2 w2' ds2 sc2 pc2 hcond2 htail2 =>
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
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @pass done fw n t w w' ds ins sc hinstr hpass _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc ins hinstr
      · subst rins
        simp only [Instr.passable] at hpass
        cases hpass
      · subst rins
        simp only [Instr.passable] at hpass
        cases hpass
      · subst rins
        simp only [Instr.passable] at hpass
        cases hpass
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @allocP done fw n t w w' ds k st pages label purpose sc base hinstr _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins
  | @squash done fw t w ch sc hnotfits =>
      intro n2 t2 w2 ds2 h2 hpc hreg1 hreg2 hctl1 hctl2
      cases h2 with
      | @silent done2 fw2 n2 t2 t2' ins2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
          hpass2 _ _ =>
          have hinstrt : (M0.code p0).instr t.pc = some ins2 := by
            rw [hpc]
            exact hinstr2
          exact (hnotfits ⟨ins2, hinstrt, htrans2, hpass2⟩).elim
      | @emit done2 fw2 n2 t2 t2' ins2 e2 w2 w2' ds2 sc2 lab2 hinstr2 htrans2
          hpass2 _ _ _ _ _ =>
          have hinstrt : (M0.code p0).instr t.pc = some ins2 := by
            rw [hpc]
            exact hinstr2
          exact (hnotfits ⟨ins2, hinstrt, htrans2, hpass2⟩).elim
      | @clock done2 fw2 n2 t2 w2 w2' ds2 cr v sc2 lab2 hinstr2 _ _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @stale done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb j f c' l' sc2
          idx hinstr2 _ _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @halt done2 fw2 n2 t2 w2 w2' ds2 sc2 hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @forward done2 fw2 n2 t2 w2 w2' ds2 r k off order ty width v lb a' sc2
          idx hinstr2 _ _ _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @pass done2 fw2 n2 t2 w2 w2' ds2 ins2 sc2 hinstr2 hpass2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc ins2 hinstr2
          · subst rins2
            simp only [Instr.passable] at hpass2
            cases hpass2
          · subst rins2
            simp only [Instr.passable] at hpass2
            cases hpass2
          · subst rins2
            simp only [Instr.passable] at hpass2
            cases hpass2
      | @alloc done2 fw2 n2 t2 w2 w2' ds2 k size label kind purpose layout exec sc2
          base hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @allocS done2 fw2 n2 t2 w2 w2' ds2 k st size label kind purpose layout exec sc2
          base hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @allocP done2 fw2 n2 t2 w2 w2' ds2 k st pages label purpose sc2
          base hinstr2 _ =>
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
      | @redirect done2 fw2 n2 t2 w2 w2' ds2 sc2 pc2 hcond2 _ =>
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
          obtain (⟨-, rins2⟩ | ⟨-, rins2⟩ | ⟨-, rins2⟩) := p0_code_instr_cases t2.pc _ hinstr2 <;>
            cases rins2
  | @current done fw n t w w' ds r k off order ty width v lb sc a hinstr _ _ _ =>
      obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc _ hinstr <;> cases rins

/-- The phase of a control owing an unticked instruction: the write's at `1`, the send's
    at `4`, the jump's at `7`. -/
theorem bPhase_tick_pre {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = false) :
    (bPhase t = 1 ∧ t.pc = 4) ∨ (bPhase t = 4 ∧ t.pc = 5) ∨ (bPhase t = 7 ∧ t.pc = 3) := by
  rcases bInvD_phase ht with h | h | h | h | h | h | h | h | h
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inl ⟨hph, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inl ⟨hph, hpc⟩)
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr ⟨hph, hpc⟩)
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'

/-- The phase of a control owing a ticked instruction: the write's at `2`, the send's at `5`,
    the jump's at `8`. -/
theorem bPhase_touch_pre {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = true) :
    (bPhase t = 2 ∧ t.pc = 4) ∨ (bPhase t = 5 ∧ t.pc = 5) ∨ (bPhase t = 8 ∧ t.pc = 3) := by
  rcases bInvD_phase ht with h | h | h | h | h | h | h | h | h
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inl ⟨hph, hpc⟩
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inl ⟨hph, hpc⟩)
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr ⟨hph, hpc⟩)

/-- The phase of a control owing nothing: the write's at `0`, the send's at `3`, the jump's
    at `6`. -/
theorem bPhase_none_pre {hw : Hw} {t : TCtl} (ht : BInvD hw t) (h0 : t.owed = none) :
    (bPhase t = 0 ∧ t.pc = 3) ∨ (bPhase t = 3 ∧ t.pc = 4) ∨ (bPhase t = 6 ∧ t.pc = 5) := by
  rcases bInvD_phase ht with h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h.1, h.2.1⟩
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · exact Or.inr (Or.inr ⟨h.1, h.2.1⟩)
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'

/-- Closing branches that join at a point keeps the strengthened invariant. -/
theorem bInvD_atJoin {hw : Hw} {t : TCtl} (ht : BInvD hw t) (j : Nat → Option Nat) :
    BInvD hw (t.atJoin j) :=
  ⟨bInv_atJoin ht.1 j, ht.2⟩

/-- Every index of a pairwise-increasing list starting at or after `N` is at least `N`. -/
theorem mem_ge_cons {N i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hi : N ≤ i) (hpair : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1)) :
    ∀ p ∈ (i, e) :: evs, N ≤ p.1 := by
  rw [List.pairwise_cons] at hpair
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hi
  · have hlt : i < p.1 := hpair.1 p hp
    omega

/-- Agreement below `N` transfers the lower bound on remaining indices to the other list. -/
theorem mem_ge_trans {N : Nat} {evs evs' : List (Nat × Ev)}
    (h1 : ∀ p ∈ evs, N ≤ p.1) (hmem2 : ∀ p ∈ evs', p.1 < N → p ∈ evs) :
    ∀ p ∈ evs', N ≤ p.1 := by
  intro p hp
  by_contra hlt
  have hlt' : p.1 < N := by omega
  have hge := h1 p (hmem2 p hp hlt')
  omega

/-- An element of a pairwise-increasing list after its head lies in its tail. -/
theorem mem_tail_of_pairwise {i : Nat} {e : Ev} {evs : List (Nat × Ev)} {p : Nat × Ev}
    (hp : p ∈ (i, e) :: evs) (hlt : i < p.1) : p ∈ evs := by
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · have hlt' : i < i := hlt
    omega
  · exact hp

/-- An element of a consumed list at or after `N` lies in its tail, since the head is below `N`. -/
theorem mem_tail_of_cons_ge {N i : Nat} {e : Ev} {evs : List (Nat × Ev)} {p : Nat × Ev}
    (hp : p ∈ (i, e) :: evs) (hge : N ≤ p.1) (hi : i < N) : p ∈ evs := by
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact False.elim (by omega)
  · exact hp

/-- Agreement below `N` bounds the other list's indices below by a consumed head index. -/
theorem head_min_of_pairwise {N i : Nat} {e : Ev} {evs evs' : List (Nat × Ev)}
    (hiN : i < N) (hpair1 : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hmem2 : ∀ p ∈ evs', p.1 < N → p ∈ (i, e) :: evs) : ∀ q ∈ evs', i ≤ q.1 := by
  intro q hq
  by_contra hlt
  have hqe : q ∈ (i, e) :: evs := hmem2 q hq (by omega)
  rw [List.pairwise_cons] at hpair1
  simp only [List.mem_cons] at hqe
  rcases hqe with heq | hmemq
  · have hqi : q.1 = i := congrArg Prod.fst heq
    omega
  · have hqi : i < q.1 := hpair1.1 q hmemq
    omega

/-- Lifting a coupled remainder below `N` to the lists with their consumed heads. -/
theorem couple_lift {hw : Hw} {z z' : Execution} {N i : Nat} {e : Ev}
    {evs evs2 : List (Nat × Ev)} (hiN : i < N)
    {th th2 : TCtl} {eh eh' : List (Nat × Ev)}
    (hth1 : Thread z (M0.code p0) hw 0 th eh) (hth2 : Thread z' (M0.code p0) hw 0 th2 eh')
    (hB1 : BInvD hw th) (hB2 : BInvD hw th2) (hrel' : BRel th th2)
    (hb1 : ∀ p ∈ eh, N ≤ p.1) (hb2 : ∀ p ∈ eh', N ≤ p.1)
    (hm1 : ∀ p ∈ evs, N ≤ p.1 → p ∈ eh) (hm2 : ∀ p ∈ evs2, N ≤ p.1 → p ∈ eh')
    (hsub1 : List.Sublist eh evs) (hsub2 : List.Sublist eh' evs2) :
    ∃ th th2 eh eh', Thread z (M0.code p0) hw 0 th eh ∧ Thread z' (M0.code p0) hw 0 th2 eh' ∧
      BInvD hw th ∧ BInvD hw th2 ∧ BRel th th2 ∧
      (∀ p ∈ eh, N ≤ p.1) ∧ (∀ p ∈ eh', N ≤ p.1) ∧
      (∀ p ∈ (i, e) :: evs, N ≤ p.1 → p ∈ eh) ∧
      (∀ p ∈ (i, e) :: evs2, N ≤ p.1 → p ∈ eh') ∧ List.Sublist eh ((i, e) :: evs) ∧ List.Sublist eh' ((i, e) :: evs2) := by
  refine ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_,
    List.Sublist.cons _ hsub1, List.Sublist.cons _ hsub2⟩
  · intro p hp hge
    exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
  · intro p hp hge
    exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge

/-- At or after the bound, coupled derivations stop where they are. -/
theorem couple_stop {hw : Hw} {z z' : Execution} {N i : Nat} {e : Ev}
    {evs : List (Nat × Ev)} (hi : ¬ i < N)
    {t t2 : TCtl} {evs' : List (Nat × Ev)}
    (hth : Thread z (M0.code p0) hw 0 t ((i, e) :: evs))
    (h2 : Thread z' (M0.code p0) hw 0 t2 evs') (ht : BInvD hw t) (ht2 : BInvD hw t2)
    (hrel : BRel t t2) (hpair1 : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hmem2 : ∀ p ∈ evs', p.1 < N → p ∈ (i, e) :: evs) :
    ∃ th th2 eh eh', Thread z (M0.code p0) hw 0 th eh ∧ Thread z' (M0.code p0) hw 0 th2 eh' ∧
      BInvD hw th ∧ BInvD hw th2 ∧ BRel th th2 ∧
      (∀ p ∈ eh, N ≤ p.1) ∧ (∀ p ∈ eh', N ≤ p.1) ∧
      (∀ p ∈ (i, e) :: evs, N ≤ p.1 → p ∈ eh) ∧
      (∀ p ∈ evs', N ≤ p.1 → p ∈ eh') ∧ List.Sublist eh ((i, e) :: evs) ∧ List.Sublist eh' evs' := by
  have hb1 : ∀ p ∈ (i, e) :: evs, N ≤ p.1 := mem_ge_cons (by omega) hpair1
  refine ⟨t, t2, (i, e) :: evs, evs', hth, h2, ht, ht2, hrel, hb1,
    mem_ge_trans hb1 hmem2, ?_, ?_, List.Sublist.refl _, List.Sublist.refl _⟩
  · intro p hp _
    exact hp
  · intro p hp _
    exact hp

/-- Agreement below `N` restricts to the tails after a consumed head. -/
theorem mem_tail_map1 {N i : Nat} {e : Ev} {evs evs' : List (Nat × Ev)}
    {rest' : List (Nat × Ev)}
    (hmem1 : ∀ p ∈ (i, e) :: evs, p.1 < N → p ∈ evs') (hev' : evs' = (i, e) :: rest')
    (hpair1 : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1)) :
    ∀ p ∈ evs, p.1 < N → p ∈ rest' :=
  fun p hp hpN => mem_tail_of_pairwise (hev' ▸ hmem1 p (List.mem_cons_of_mem _ hp) hpN)
    ((List.pairwise_cons.mp hpair1).1 p hp)

/-- Agreement below `N` restricts to the tails after a consumed head, other side. -/
theorem mem_tail_map2 {N i : Nat} {e : Ev} {evs evs' : List (Nat × Ev)}
    {rest' : List (Nat × Ev)}
    (hmem2 : ∀ p ∈ evs', p.1 < N → p ∈ (i, e) :: evs) (hev' : evs' = (i, e) :: rest')
    (hpair2 : evs'.Pairwise (fun p q => p.1 < q.1)) :
    ∀ p ∈ rest', p.1 < N → p ∈ evs :=
  fun p hp hpN => mem_tail_of_pairwise
    (hmem2 p (hev'.symm ▸ List.mem_cons_of_mem _ hp) hpN)
    ((List.pairwise_cons.mp (hev' ▸ hpair2)).1 p hp)

end Gabbro.Core.Goal
