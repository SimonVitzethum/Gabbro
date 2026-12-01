module

public import Core.Trusted.Proofs.Model.Views
public import Core.Trusted.Proofs.Model.Bridge

/-
  Progress of accepted programs. From a state whose executed run keeps every rule (`Good`), every step
  of the model machine is the one the run takes (or a crash that changes nothing), so it is no error and
  leads to a `Good` state again, and a state that is not final has a step. An accepted program starts in
  a `Good` state, so no reachable state of it makes an error step or gets stuck. With this the model
  machine and `Accepted` form `coreRealization`.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- A state from which the executed run keeps every rule, with records that cover it. -/
def Good (p : Program) (s : Sys) : Prop :=
  ∃ n k, runOk p n s k = true ∧ BookInv p.budget s.ref k

theorem eq_false_of_not {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

theorem right_of_imp {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  subst ha
  cases b
  · cases h
  · rfl

theorem crash_guard {a b c : Bool} (h : (!a || (b && c)) = true) (ha : a = true) : b = true := by
  have h2 := right_of_imp h ha
  simp only [Bool.and_eq_true] at h2
  exact h2.1

theorem crash_adm {a b c : Bool} (h : (!a || (b && c)) = true) (ha : a = true) : c = true := by
  have h2 := right_of_imp h ha
  simp only [Bool.and_eq_true] at h2
  exact h2.2

/-- A crash in a state whose words equal their durable images changes nothing. -/
theorem crash_apply_eq {st : State} (hw : ∀ l, st.word l = st.durable l) : Step.apply st .crash = st := by
  rcases st with ⟨cells, word, held, dom, ended, events, answered, elapsed, nonces, locks, lockQueue, asked,
    status, coreOf, durable, devPhase, declared, members, arrived, passed, unpersisted⟩
  have hw' : word = durable := funext hw
  subst hw'
  rfl

theorem good_step {p : Program} {s t : Sys} {e : Option Ev} (hg : Good p s) (h : MStep p s e t) :
    Good p t ∧ ∀ ev, e = some ev → ¬ ev.IsError := by
  obtain ⟨n, k, hrun, hinv⟩ := hg
  cases n with
  | zero => cases hrun
  | succ n =>
      have hrun0 := hrun
      simp only [runOk, Bool.and_eq_true] at hrun
      obtain ⟨⟨⟨_, h2⟩, h3⟩, hmatch⟩ := hrun
      have unique : ∀ c e' t', ctxView p s c = .acts e' t' → c < s.next →
          eventOk p k s e' = true ∧ runOk p n t' (k.after e') = true := by
        intro c e' t' hv hc
        have hmem := actors_mem (by rw [← hv]; exact mem_views hc : (c, View.acts e' t') ∈ views p s)
        split at hmatch
        · next heq =>
            rw [heq] at hmem
            cases hmem
        · next c0 e0 t0 heq =>
            rw [heq] at hmem
            simp only [List.mem_singleton, Prod.mk.injEq] at hmem
            obtain ⟨-, rfl, rfl⟩ := hmem
            simp only [Bool.and_eq_true] at hmatch
            exact hmatch
        · cases hmatch
      have notBad : ∀ c, ctxView p s c = .bad → c < s.next → False := by
        intro c hv hc
        have hb := anyBad_of_mem (by rw [← hv]; exact mem_views hc : (c, View.bad) ∈ views p s)
        rw [hb] at h3
        cases h3
      cases h with
      | internal hr hi hl =>
          obtain ⟨_, hrun'⟩ := unique _ _ _ (view_internal hr hi hl) hr.2.2.2
          exact ⟨⟨n, _, hrun', hinv⟩, fun ev he => by cases he⟩
      | visible hr hi ho hgu =>
          obtain ⟨_, hrun'⟩ := unique _ _ _ (view_go hr hi ho) hr.2.2.2
          exact ⟨⟨n, _, hrun', bookInv_step hinv hgu⟩, fun ev he => by
            cases he
            exact fun hx => hx⟩
      | refused hr hi ho hng =>
          obtain ⟨hev, _⟩ := unique _ _ _ (view_go hr hi ho) hr.2.2.2
          exact absurd (guardB_sound hinv (eventOk_guard hev)) hng
      | failed hr hi ho => exact (notBad _ (view_fail hr hi ho) hr.2.2.2).elim
      | fellOff hr hi => exact (notBad _ (view_fellOff hr hi) hr.2.2.2).elim
      | crash _ _ hgc =>
          have href := crash_apply_eq hgc.2.2.2.2.2.2.2.2.2.2.2.1.1
          refine ⟨?_, fun ev he => by
            cases he
            exact fun hx => hx⟩
          rw [href]
          exact ⟨n + 1, k, hrun0, hinv⟩
      | crashRefused hp _ hng =>
          exact absurd (guardB_sound hinv (crash_guard h2 hp)) hng

theorem good_progress {p : Program} {s : Sys} (hg : Good p s) (hnf : ¬ s.Final) :
    ∃ e t, MStep p s e t := by
  obtain ⟨n, k, hrun, hinv⟩ := hg
  cases n with
  | zero => cases hrun
  | succ n =>
      simp only [runOk, Bool.and_eq_true] at hrun
      obtain ⟨⟨⟨h1, _⟩, _⟩, hmatch⟩ := hrun
      have hh : s.halted = false := eq_false_of_not h1
      split at hmatch
      · exfalso
        apply hnf
        right
        intro c hc cs hcs
        cases hd : cs.done
        · exact absurd (idle_of_allIdle hmatch (mem_views hc)) (view_not_idle hcs hd)
        · rfl
      · next c0 e0 t0 heq =>
          have hmem : (c0, View.acts e0 t0) ∈ views p s := actors_sound (by rw [heq]; exact List.Mem.head _)
          obtain ⟨c, hcr, hceq⟩ := List.mem_map.mp hmem
          simp only [Prod.mk.injEq] at hceq
          obtain ⟨rfl, hv⟩ := hceq
          simp only [Bool.and_eq_true] at hmatch
          refine ⟨e0, t0, step_of_view hh (List.mem_range.mp hcr) hv ?_⟩
          intro r hr
          subst hr
          exact guardB_sound hinv (eventOk_guard hmatch.1)
      · cases hmatch

/-- The records of the start state cover it. -/
theorem bookInv_init (p : Program) : BookInv p.budget (Sys.init p).ref Book.empty :=
  ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h,
    (model_startClean p).1, (model_startClean p).2⟩

theorem good_reaches {p : Program} {s u : Sys} (hg : Good p s) (h : Reaches (MStep p) s u) : Good p u := by
  revert hg
  induction h with
  | refl => exact id
  | cons e hstep _ ih =>
      intro hg
      exact ih (good_step hg hstep).1

/-- No reachable state of an accepted program makes an error step or gets stuck before it is final. -/
theorem accepted_progress : ∀ p, Accepted p → ∀ s, Reaches (MStep p) (Sys.init p) s →
    (∀ e t, MStep p s e t → ∀ ev, e = some ev → ¬ ev.IsError) ∧ (¬ s.Final → ∃ e t, MStep p s e t) := by
  intro p hp s hs
  have hg := good_reaches ⟨p.fuel, Book.empty, hp, bookInv_init p⟩ hs
  exact ⟨fun _ _ h => (good_step hg h).2, good_progress hg⟩

/-- The model machine with its acceptance, as the realization of `Ref` that judges all of `Core`. -/
def coreRealization : Realization := realizationWith Accepted accepted_progress

end Gabbro.Core.Model
