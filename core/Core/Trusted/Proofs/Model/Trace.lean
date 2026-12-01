module

public import Core.Trusted.Proofs.Model.Progress

/-
  The reference steps of an executed run are steps of the model machine: every step in the trace of a
  run that keeps every rule is emitted by a step from a state the program reaches.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- The reference steps the executed run of `p` from `s` emits, in order. -/
def trace (p : Program) : Nat → Sys → Book → List Step
  | 0, _, _ => []
  | n + 1, s, k =>
      match actors (views p s) with
      | [(_, e, t)] => (emit e).toList ++ trace p n t (k.after e)
      | _ => []

/-- An acting view leaves the reference state alone or applies the reference step it emits. -/
theorem view_acts_ref {p : Program} {s : Sys} {c : Ctx} {e : Option Ev} {t : Sys}
    (hv : ctxView p s c = .acts e t) :
    (e = none ∧ t.ref = s.ref) ∨ (∃ r, e = some (.visible r) ∧ t.ref = Step.apply s.ref r) := by
  unfold ctxView at hv
  split at hv
  · cases hv
  · split at hv
    · cases hv
    · split at hv
      · cases hv
      · split at hv
        · cases hv
          exact Or.inr ⟨_, rfl, rfl⟩
        · cases hv
        · cases hv
      · split at hv
        · cases hv
          exact Or.inl ⟨rfl, rfl⟩
        · cases hv

/-- Every reference step in the trace of a run that keeps every rule is emitted by a step of the model
    machine from a state reachable from the start of the run. -/
theorem trace_reach {p : Program} : ∀ n s k, runOk p n s k = true → BookInv p.budget s.ref k →
    ∀ r ∈ trace p n s k, ∃ s' e t, Reaches (MStep p) s s' ∧ MStep p s' e t ∧ emit e = some r
  | 0, _, _, h, _ => by cases h
  | n + 1, s, k, hrun, hinv => by
      intro r hr
      simp only [runOk, Bool.and_eq_true] at hrun
      obtain ⟨⟨⟨h1, _⟩, _⟩, hmatch⟩ := hrun
      have hh := eq_false_of_not h1
      simp only [trace] at hr
      split at hmatch
      · next heq =>
          simp only [heq] at hr
          cases hr
      · next c0 e0 t0 heq =>
          simp only [heq] at hr
          simp only [Bool.and_eq_true] at hmatch
          obtain ⟨hev, hrun'⟩ := hmatch
          have hmem : (c0, View.acts e0 t0) ∈ views p s :=
            actors_sound (by rw [heq]; exact List.Mem.head _)
          obtain ⟨c, hcr, hceq⟩ := List.mem_map.mp hmem
          simp only [Prod.mk.injEq] at hceq
          obtain ⟨rfl, hv⟩ := hceq
          have hg : ∀ r, e0 = some (.visible r) → stepGuarantees p.ctDuration p.budget s.ref r := by
            intro r hr
            subst hr
            exact guardB_sound hinv (eventOk_guard hev)
          have hstep := step_of_view hh (List.mem_range.mp hcr) hv hg
          rcases List.mem_append.mp hr with hr1 | hr2
          · exact ⟨s, e0, t0, .refl s, hstep, Option.mem_toList.mp hr1⟩
          · have hinv' : BookInv p.budget t0.ref (k.after e0) := by
              rcases view_acts_ref hv with ⟨rfl, href⟩ | ⟨r', rfl, href⟩
              · rw [href]
                exact hinv
              · rw [href]
                exact bookInv_step hinv (hg r' rfl)
            obtain ⟨s', e, t, hreach, hst, hem⟩ := trace_reach n t0 (k.after e0) hrun' hinv' r hr2
            exact ⟨s', e, t, .cons e0 hstep hreach, hst, hem⟩
      · cases hmatch

end Gabbro.Core.Model
