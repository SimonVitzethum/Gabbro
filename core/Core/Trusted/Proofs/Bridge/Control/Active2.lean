module

public import Core.Trusted.Proofs.Bridge.Control.Active

/-
  `ActInv` across admitted steps, and only active contexts act in the reading of every admitted run.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem event_eq_suspend {rd : Reader} {r : Step} {c : Nat} (h : rd.event r = Ev.suspend c) : r = .suspend c := by
  cases r with
  | suspend a =>
      simp only [Reader.event, Ev.suspend.injEq] at h
      subst h
      rfl
  | _ => cases h

theorem event_eq_stopCore {rd : Reader} {r : Step} {c kk : Nat} (h : rd.event r = Ev.stopCore c kk) :
    r = .stopCore c kk := by
  cases r with
  | stopCore a b =>
      simp only [Reader.event, Ev.stopCore.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem adm_access {k : Book} {s : State} {r : Step} (hadm : admitted k s r = true) :
    ∀ c via ev a dur, r = .access c via ev a dur → ev.ctx = c := by
  intro c via ev a dur hr
  subst hr
  have hs := adm_step hadm
  simp only [admittedStep, Bool.and_eq_true] at hs
  exact holds_of_decide hs.2

theorem actInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    Kept d0 m0 d budget ActInv := by
  intro P rd k r _ ha _ hg hadm
  have hacc := adm_access hadm
  refine ⟨?_, ?_⟩
  · intro c hia
    obtain ⟨a, hal, hev, hres⟩ := hia
    rw [len_append_one] at hal
    rcases lt_succ_cases hal with hlt | rfl
    · have hold : IA P c P.length := by
        refine ⟨a, hlt, ?_, ?_⟩
        · rw [get_append_lt hlt] at hev
          exact hev
        · intro t hat htn kk
          have h := hres t hat (by rw [len_append_one]; exact Nat.lt_succ_of_lt htn) kk
          rw [get_append_lt htn] at h
          exact h
      apply status_apply_not_running (ha.inactive c hold)
      intro kk hr
      subst hr
      exact hres P.length hlt (by rw [len_append_one]; exact Nat.lt_succ_self _) kk get_append_len
    · rw [get_append_len] at hev
      rcases hev with hs | ⟨kk, hs⟩
      · have hr := event_eq_suspend (Option.some.inj hs)
        subst hr
        exact status_suspend
      · have hr := event_eq_stopCore (Option.some.inj hs)
        subst hr
        exact status_stop
  · intro i e hi hia
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · exact ha.rule i e hi' ((ia_append (Nat.le_of_lt hil)).mp hia)
    · subst heq
      have hnr : rd.state.status (rd.event r).ctx ≠ .running :=
        ha.inactive _ ((ia_append (Nat.le_refl _)).mp hia)
      rw [event_ctx hacc] at hnr
      have hact := hg.2.2.2.2.2.2.2.2.2.2.1
      cases r with
      | suspend c => exact event_statusEv (Or.inr (Or.inl ⟨c, rfl⟩))
      | resume c kk => exact event_statusEv (Or.inr (Or.inr (Or.inl ⟨c, kk, rfl⟩)))
      | stopCore c kk => exact event_statusEv (Or.inr (Or.inr (Or.inr ⟨c, kk, rfl⟩)))
      | crash => exact event_statusEv (Or.inl rfl)
      | _ => exact absurd hact hnr

theorem actInv_start (p : Program) : ActInv [] (startReader p) Book.empty := by
  refine ⟨?_, ?_⟩
  · intro c hia
    obtain ⟨a, ha, _⟩ := hia
    exact absurd ha (Nat.not_lt_zero _)
  · intro i e hi
    cases hi

/-- Only active contexts act in the reading of every admitted run. -/
theorem activeOnly_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : ActiveOnly (readB p run) := by
  obtain ⟨_, _, ha⟩ := kept_readB actInv_kept (actInv_start p) h
  intro i e hi hin
  apply ha.rule i e hi
  obtain ⟨s, hpo, hev, hres⟩ := hin
  obtain ⟨hsi, a, b, hsa, hib, hab⟩ := hpo
  have hbe := Option.some.inj (hib.symm.trans hi)
  subst hbe
  refine ⟨s, hsi, hev, ?_⟩
  intro t hst hti kk heq
  refine hres t ⟨hst, a, _, hsa, heq, ?_⟩ ⟨hti, _, b, heq, hib, ?_⟩ kk heq
  · rcases hev with hs | ⟨kk', hs⟩
    · rw [Option.some.inj (hsa.symm.trans hs)]
      rfl
    · rw [Option.some.inj (hsa.symm.trans hs)]
      rfl
  · show (Ev.resume b.ctx kk).ctx = b.ctx
    rfl

end Gabbro.Core.Bridge
