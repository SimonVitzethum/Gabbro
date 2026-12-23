module

public import Core.Trusted.Axiomatic.FlowB

/-
  The legs of B that speak of where a context comes (`Visits`, `ShadowVisits`) miss no step of its thread: on
  hardware with rows 24, 29 and no partial reset of the context, every thread is visited from its own start control
  to its last event, or to the stop that ends it for good. So no premise "the context comes to `u`" is empty where the
  execution does come there, whatever the entry control, the restart or a branch closed at its join.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

/-- What a visited thread leaves over: nothing, or the stop that ends the context. -/
def LeftOver (code : Code) (c : Ctx) (u : TCtl) (rest : List (Nat × Ev)) : Prop :=
  rest = [] ∨ ∃ i shp tl, rest = (i, .endCtx c shp) :: tl ∧ u.owed = none ∧ code.instr u.pc = some .stop

/-- Every thread is visited from its own start to its end, or to the stop that ends it. -/
theorem thread_visited (hs : hw.stableHw = true) (hu : hw.noUndeclaredAccess = true) {t : TCtl}
    {evs : List (Nat × Ev)} (h : Thread x code hw c t evs) :
    (∀ p ∈ evs, p.2 ≠ .resetDev c) → ∃ u rest, Visits x code hw c t evs u rest ∧ LeftOver code c u rest := by
  induction h with
  | done t => exact fun _ => ⟨t, [], .here (.done t), Or.inl rfl⟩
  | silent dm w ho hi hs' hd hw' _ _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih hr
    exact ⟨u, rest, .silent dm w ho hi hs' hd hw' hv, hl⟩
  | emit dm w ho hi he hd hw' _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    exact ⟨u, rest, .emit dm w ho hi he hd hw' hv, hl⟩
  | tick ho ht _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    exact ⟨u, rest, .tick ho ht hv, hl⟩
  | touch ho ht _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    exact ⟨u, rest, .touch ho ht hv, hl⟩
  | spec dm ho hd hp hn ht _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    rcases ht with ht | ⟨hf, -⟩
    · exact ⟨u, rest, .spec dm ho hd hp hn ht hv, hl⟩
    · rw [hs] at hf
      cases hf
  | stop dm ho hi hd he => exact fun _ => ⟨_, _, .here (.stop dm ho hi hd he), Or.inr ⟨_, _, _, rfl, ho, hi⟩⟩
  | stopCrash dm ho hi hd he hk _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
    exact ⟨u, rest, .stopCrash dm ho hi hd he (Or.inl rfl) hk.1 hv, hl⟩
  | answer _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    exact ⟨u, rest, .answer hv, hl⟩
  | crash hk _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    exact ⟨u, rest, .crash (Or.inl rfl) hk.1 hv, hl⟩
  | glitch hg ho _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    rcases hg with hg | hf
    · exact ⟨u, rest, .glitch hg ho hv, hl⟩
    · rw [hs] at hf
      cases hf
  | undSet hf _ _ _ =>
    rw [hu] at hf
    cases hf
  | stopResetDev dm ho hi hd he _ _ =>
    exact fun hr => absurd rfl (hr _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
  | resetDev _ _ => exact fun hr => absurd rfl (hr _ List.mem_cons_self)
  | crashWarm hk _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    exact ⟨u, rest, .crash (Or.inr rfl) hk.1 hv, hl⟩
  | stopCrashWarm dm ho hi hd he hk _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
    exact ⟨u, rest, .stopCrash dm ho hi hd he (Or.inr rfl) hk.1 hv, hl⟩
  | glitchPc hg ho hn _ ih =>
    intro hr
    obtain ⟨u, rest, hv, hl⟩ := ih fun p hp => hr p (List.mem_cons_of_mem _ hp)
    rcases hg with hg | hf
    · exact ⟨u, rest, .glitchPc hg ho hn hv, hl⟩
    · rw [hs] at hf
      cases hf

/-- Whatever control a visit comes to, the shadow comes there too: the flow legs cover every visited step. -/
theorem visits_shadow (outside : Ctx → Bool) {t u : TCtl} {evs rest : List (Nat × Ev)}
    (h : Visits x code hw c t evs u rest) :
    ∀ sh, ∃ sh', ShadowVisits x code hw outside c t sh evs u sh' rest := by
  induction h with
  | here h => exact fun sh => ⟨sh, .here h⟩
  | silent dm w ho hi hs hd hw' _ ih =>
    exact fun sh => (ih _).imp fun _ h => .silent dm w ho hi hs hd hw' h
  | emit dm w ho hi he hd hw' _ ih =>
    exact fun sh => (ih _).imp fun _ h => .emit dm w ho hi he hd hw' h
  | tick ho ht _ ih => exact fun sh => (ih sh).imp fun _ h => .tick ho ht h
  | touch ho ht _ ih => exact fun sh => (ih sh).imp fun _ h => .touch ho ht h
  | spec dm ho hd hp _ ht _ ih => exact fun sh => (ih sh).imp fun _ h => .spec dm ho hd hp ht h
  | answer _ ih => exact fun sh => (ih sh).imp fun _ h => .answer h
  | crash hc hk _ ih => exact fun sh => (ih _).imp fun _ h => .crash hc hk h
  | glitch hg ho _ ih => exact fun sh => (ih _).imp fun _ h => .glitch hg ho h
  | glitchPc hg ho hn _ ih => exact fun sh => (ih _).imp fun _ h => .glitchPc hg ho hn h
  | stopCrash dm ho hi hd he hc hk _ ih =>
    exact fun sh => (ih _).imp fun _ h => .stopCrash dm ho hi hd he hc hk h

end Gabbro.Core.Axiomatic
