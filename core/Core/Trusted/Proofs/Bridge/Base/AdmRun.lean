module

public import Core.Trusted.Proofs.Bridge.Base.OfList
public import Core.Trusted.Proofs.Model.Progress

/-
  Every run of an accepted program emits an admitted reference run: at each of its steps the per-step
  guarantees and the rules of `admitted` hold on a state that the records of the step cover.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Model

/-- A reference run whose every step keeps the per-step guarantees and the rules of `admitted`, on a
    state covered by the records of the step. -/
inductive AdmRun (d : Nat) (budget : Domain → Option Nat) : State → Book → Run → Prop where
  | nil (s : State) (k : Book) : AdmRun d budget s k []
  | cons {s : State} {k : Book} {r : Step} {rest : Run} :
      BookInv budget s k → stepGuarantees d budget s r → admitted k s r = true →
      AdmRun d budget (Step.apply s r) (k.update r) rest → AdmRun d budget s k (r :: rest)

/-- A `Good` state with the records `k` that its executed run keeps. -/
def GoodK (p : Program) (s : Sys) (k : Book) : Prop :=
  (∃ n, runOk p n s k = true) ∧ BookInv p.budget s.ref k

theorem admitted_of_eventOk {p : Program} {k : Book} {s : Sys} {r : Step}
    (h : eventOk p k s (some (.visible r)) = true) : admitted k s.ref r = true := by
  simp only [eventOk, Bool.and_eq_true] at h
  exact h.2

/-- A step from a `GoodK` state: the successor is `GoodK` with the updated records, and an emitted
    reference step keeps the guarantees and the rules and is what the reference state does. -/
theorem goodK_step {p : Program} {s t : Sys} {k : Book} {e : Option Ev} (hg : GoodK p s k)
    (h : MStep p s e t) :
    GoodK p t (k.after e) ∧ ∀ r, emit e = some r →
      stepGuarantees p.ctDuration p.budget s.ref r ∧ admitted k s.ref r = true ∧
      t.ref = Step.apply s.ref r := by
  obtain ⟨⟨n, hrun⟩, hinv⟩ := hg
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
          exact ⟨⟨⟨n, hrun'⟩, hinv⟩, fun r hr => by cases hr⟩
      | visible hr hi ho hgu =>
          obtain ⟨hev, hrun'⟩ := unique _ _ _ (view_go hr hi ho) hr.2.2.2
          refine ⟨⟨⟨n, hrun'⟩, bookInv_step hinv hgu⟩, fun r' hr' => ?_⟩
          cases hr'
          exact ⟨hgu, admitted_of_eventOk hev, rfl⟩
      | refused hr hi ho hng =>
          obtain ⟨hev, _⟩ := unique _ _ _ (view_go hr hi ho) hr.2.2.2
          exact absurd (guardB_sound hinv (eventOk_guard hev)) hng
      | failed hr hi ho => exact (notBad _ (view_fail hr hi ho) hr.2.2.2).elim
      | fellOff hr hi => exact (notBad _ (view_fellOff hr hi) hr.2.2.2).elim
      | crash hp _ hgc =>
          have href := crash_apply_eq hgc.2.2.2.2.2.2.2.2.2.2.2.1.1
          refine ⟨?_, fun r' hr' => ?_⟩
          · show GoodK p { s with ref := Step.apply s.ref .crash } k
            rw [href]
            exact ⟨⟨n + 1, hrun0⟩, hinv⟩
          · cases hr'
            exact ⟨hgc, crash_adm h2 hp, rfl⟩
      | crashRefused hp _ hng =>
          exact absurd (guardB_sound hinv (crash_guard h2 hp)) hng

/-- Every run from a `GoodK` state emits an admitted reference run. -/
theorem admRun_of_reaches {p : Program} {s u : Sys} {k : Book} {es : List (Option Ev)}
    (hg : GoodK p s k) (h : ReachesBy (MStep p) s es u) :
    AdmRun p.ctDuration p.budget s.ref k (emitted emit es) := by
  induction h generalizing k with
  | refl => exact .nil _ _
  | @cons s t u e es hstep _ ih =>
      obtain ⟨hgt, hr⟩ := goodK_step hg hstep
      have ht := ih hgt
      cases he : emit e with
      | none =>
          have hemit : emitted emit (e :: es) = emitted emit es := by
            simp only [emitted, List.filterMap_cons, he]
          rw [hemit]
          have href : t.ref = s.ref := by
            rcases model_simulates p |>.follows s e t hstep with ⟨r, hr', _⟩ | ⟨_, htr⟩
            · rw [he] at hr'
              cases hr'
            · exact htr
          have hk : k.after e = k := by
            cases e with
            | none => rfl
            | some ev =>
                cases ev with
                | visible r => cases he
                | error => rfl
          rw [href, hk] at ht
          exact ht
      | some r =>
          have hemit : emitted emit (e :: es) = r :: emitted emit es := by
            simp only [emitted, List.filterMap_cons, he]
          rw [hemit]
          obtain ⟨hgu, hadm, htr⟩ := hr r he
          have hk : k.after e = k.update r := by
            cases e with
            | none => cases he
            | some ev =>
                cases ev with
                | visible r' =>
                    cases he
                    rfl
                | error => cases he
          rw [htr, hk] at ht
          exact .cons hg.2 hgu hadm ht

/-- Every run of an accepted program emits an admitted reference run from the start. -/
theorem admRun_of_accepted {p : Program} (hp : Accepted p) {es : List (Option Ev)} {u : Sys}
    (h : ReachesBy (MStep p) (Sys.init p) es u) :
    AdmRun p.ctDuration p.budget (Sys.init p).ref Book.empty (emitted emit es) :=
  admRun_of_reaches ⟨⟨p.fuel, hp⟩, bookInv_init p⟩ h

end Gabbro.Core.Bridge
