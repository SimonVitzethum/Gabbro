module

public import Core.Trusted.Proofs.AB.Sim.Emit

/-
  Facts about a whole code run of A that keeps A's guarantees, for its simulation in B: the first
  event of a context from a point on, where started and ended contexts come from, and the facts the silent and
  the event-producing steps of a context need at a point (`TakeFacts`, held handles, `EmitCtx`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The first event `c` follows from `τ` on: no event of `c` and no crash lies before it from `τ` on. -/
theorem evsFrom_head {x : Execution} {c : Ctx} (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) :
    ∀ d τ, x.size - τ = d → ∀ p rest, evsFrom x c τ = p :: rest →
      τ ≤ p.1 ∧ x.event p.1 = some p.2 ∧ Mine c p.2 ∧
        ∀ k e, τ ≤ k → k < p.1 → x.event k = some e → ¬ Mine c e := by
  intro d
  induction d with
  | zero =>
    intro τ hd p rest h
    rw [evsFrom_ge (by omega)] at h
    cases h
  | succ d ih =>
    intro τ hd p rest h
    have hτ : τ < x.size := by omega
    cases he : x.event τ with
    | none =>
      rw [evsFrom_other (fun e h' => by rw [he] at h'; cases h')] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (τ + 1) (by omega) p rest h
      refine ⟨by omega, h2, h3, fun k e hk1 hk2 hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk1 with heq | hlt
      · rw [← heq, he] at hk
        cases hk
      · exact h4 k e hlt hk2 hk
    | some e =>
      by_cases hc : Mine c e
      · rw [evsFrom_cons hτ he hc] at h
        cases h
        exact ⟨Nat.le_refl _, he, hc, fun k e' hk1 hk2 _ => absurd hk2 (by omega)⟩
      · rw [evsFrom_other (fun e' h' => by rw [he] at h'; cases h'; exact hc)] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih (τ + 1) (by omega) p rest h
        refine ⟨by omega, h2, h3, fun k e' hk1 hk2 hk => ?_⟩
        rcases Nat.eq_or_lt_of_le hk1 with heq | hlt
        · rw [← heq, he] at hk
          cases hk
          exact hc
        · exact h4 k e' hlt hk2 hk

/-- A started context other than `0` was spawned by an earlier step, with no crash since. -/
theorem started_origin (dom : Ctx → Domain) (run : Run) (c : Ctx) (hc : c ≠ 0)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).started c = true →
      ∃ k c0 d, k < n ∧ run[k]? = some (.spawn c0 c d) ∧ ∀ m, k < m → m < n → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm := by
  intro n
  induction n with
  | zero =>
    intro _ h
    have : decide (c = 0) = true := h
    exact absurd (decide_eq_true_iff.mp this) hc
  | succ n ih =>
    intro hn h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    have hext : ∀ k, (∀ m, k < m → m < n → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm) →
        run[n] ≠ .crash → run[n] ≠ .crashWarm →
        ∀ m, k < m → m < n + 1 → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm := by
      intro k hk hnc hncw m h1 h2
      rcases Nat.lt_or_ge m n with hlt | hge
      · exact hk m h1 hlt
      · have hmn : m = n := by omega
        subst hmn
        rw [List.getElem?_eq_getElem hnl]
        exact ⟨fun h => hnc (Option.some.inj h), fun h => hncw (Option.some.inj h)⟩
    cases hr : run[n] with
    | spawn c0 c' d =>
      by_cases hcc : c = c'
      · subst hcc
        exact ⟨n, c0, d, by omega, by rw [List.getElem?_eq_getElem hnl, hr], fun m h1 h2 => absurd h2 (by omega)⟩
      · rw [hr] at h
        have h' : (if c = c' then true else ((State.empty dom dR).after (run.take n)).started c) = true := h
        rw [if_neg hcc] at h'
        obtain ⟨k, c1, d1, hk, hrk, hnk⟩ := ih (by omega) h'
        exact ⟨k, c1, d1, by omega, hrk, hext k hnk (by rw [hr]; intro h; cases h) (by rw [hr]; intro h; cases h)⟩
    | crash =>
      rw [hr] at h
      have : decide (c = 0) = true := h
      exact absurd (decide_eq_true_iff.mp this) hc
    | crashWarm =>
      rw [hr] at h
      have : decide (c = 0) = true := h
      exact absurd (decide_eq_true_iff.mp this) hc
    | restore snap => exact absurd (hr ▸ List.getElem_mem hnl) (hres snap)
    | _ =>
      rw [hr] at h
      obtain ⟨k, c1, d1, hk, hrk, hnk⟩ := ih (by omega) h
      exact ⟨k, c1, d1, by omega, hrk, hext k hnk (by rw [hr]; intro h; cases h) (by rw [hr]; intro h; cases h)⟩

/-- A context other than `0` that no earlier step spawns is not started: machine A starts a context
    other than `0` only by a spawn, so without a spawn it has no program steps (an acting step of a
    context requires it started) and every step of it is an outside step. -/
theorem not_started_of_no_spawn (dom : Ctx → Domain) (run : Run) (c : Ctx) (hc : c ≠ 0)
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    {n : Nat} (hn : n ≤ run.length)
    (hno : ∀ k, k < n → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d)) :
    ((State.empty dom dR).after (run.take n)).started c = false := by
  cases hst : ((State.empty dom dR).after (run.take n)).started c with
  | false => rfl
  | true =>
    obtain ⟨k, c₀, d, hk, hrk, -⟩ := started_origin dom run c hc hres n hn hst
    exact absurd hrk (hno k hk c₀ d)

/-- A context not ended at `n` whose end step lies before `n` was crashed since that step: only a crash
    resets `ended`, an end of the context sets it, and every other step keeps it. -/
theorem ended_of_endStep {s : State} {c c' : Ctx} (hcc : c = c') (shp : Nat) :
    (Step.apply s (.endCtx c' shp)).ended c = true ∧ (Step.apply s (.preempt c c' shp)).ended c = true := by
  subst hcc
  exact ⟨if_pos rfl, if_pos rfl⟩

theorem ended_crash_origin (dom : Ctx → Domain) (run : Run) (c : Ctx)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).ended c = false →
      ∀ e shp, e < n → (run[e]? = some (.endCtx c shp) ∨ ∃ c0 shp, run[e]? = some (.preempt c0 c shp)) →
        ∃ k, e ≤ k ∧ k < n ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm) := by
  intro n
  induction n with
  | zero =>
    intro _ _ e shp he _
    exact absurd he (Nat.not_lt_zero e)
  | succ n ih =>
    intro hn hended e shpE he hstep
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at hended
    rcases Nat.lt_or_ge e n with hen | hen
    · cases hr : run[n] with
      | crash =>
          exact ⟨n, by omega, by omega, Or.inl (by rw [List.getElem?_eq_getElem hnl, hr])⟩
      | crashWarm =>
          exact ⟨n, by omega, by omega, Or.inr (by rw [List.getElem?_eq_getElem hnl, hr])⟩
      | endCtx c' shp =>
          by_cases hcc : c = c'
          · subst hcc
            rw [hr] at hended
            have ht : (Step.apply ((State.empty dom dR).after (run.take n)) (.endCtx c shp)).ended c = true :=
              (ended_of_endStep rfl shp).1
            rw [ht] at hended
            cases hended
          · have hprev : ((State.empty dom dR).after (run.take n)).ended c = false := by
              have h2 : (if c = c' then true else ((State.empty dom dR).after (run.take n)).ended c) = false := by
                rw [hr] at hended
                exact hended
              rw [if_neg hcc] at h2
              exact h2
            obtain ⟨k, hk1, hk2, hk3⟩ := ih (by omega) hprev e shpE hen hstep
            exact ⟨k, hk1, by omega, hk3⟩
      | preempt c0 c' shp =>
          by_cases hcc : c = c'
          · subst hcc
            rw [hr] at hended
            have ht : (Step.apply ((State.empty dom dR).after (run.take n)) (.preempt c0 c shp)).ended c = true :=
              (ended_of_endStep rfl shp).2
            rw [ht] at hended
            cases hended
          · have hprev : ((State.empty dom dR).after (run.take n)).ended c = false := by
              have h2 : (if c = c' then true else ((State.empty dom dR).after (run.take n)).ended c) = false := by
                rw [hr] at hended
                exact hended
              rw [if_neg hcc] at h2
              exact h2
            obtain ⟨k, hk1, hk2, hk3⟩ := ih (by omega) hprev e shpE hen hstep
            exact ⟨k, hk1, by omega, hk3⟩
      | restore snap => exact absurd (hr ▸ List.getElem_mem hnl) (hres snap)
      | _ =>
          rw [hr] at hended
          obtain ⟨k, hk1, hk2, hk3⟩ := ih (by omega) hended e shpE hen hstep
          exact ⟨k, hk1, by omega, hk3⟩
    · have hen2 : e = n := by omega
      rw [hen2] at hstep
      rw [List.getElem?_eq_getElem hnl] at hstep
      rcases hstep with hstep | ⟨c0, shp, hstep⟩
      · have hr : run[n] = .endCtx c shpE := Option.some.inj hstep
        have htrue : (Step.apply ((State.empty dom dR).after (run.take n)) run[n]).ended c = true := by
          rw [hr]
          exact (ended_of_endStep rfl shpE).1
        rw [htrue] at hended
        cases hended
      · have hr : run[n] = .preempt c0 c shp := Option.some.inj hstep
        have htrue : (Step.apply ((State.empty dom dR).after (run.take n)) run[n]).ended c = true := by
          rw [hr]
          exact (ended_of_endStep rfl shp).2
        rw [htrue] at hended
        cases hended

/-- The context A records as the spawner of `c'` spawned it, with no crash since. -/
theorem spawner_origin (dom : Ctx → Domain) (run : Run) (c c' : Ctx)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).spawner c' = some c →
      ∃ k d, k < n ∧ run[k]? = some (.spawn c c' d) ∧ ∀ m, k < m → m < n → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm := by
  intro n
  induction n with
  | zero =>
    intro _ h
    have h0 : (none : Option Ctx) = some c := h
    cases h0
  | succ n ih =>
    intro hn h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    have hext : ∀ k, (∀ m, k < m → m < n → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm) →
        run[n] ≠ .crash → run[n] ≠ .crashWarm →
        ∀ m, k < m → m < n + 1 → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm := by
      intro k hk hnc hncw m h1 h2
      rcases Nat.lt_or_ge m n with hlt | hge
      · exact hk m h1 hlt
      · have hmn : m = n := by omega
        subst hmn
        rw [List.getElem?_eq_getElem hnl]
        exact ⟨fun h => hnc (Option.some.inj h), fun h => hncw (Option.some.inj h)⟩
    cases hr : run[n] with
    | spawn c0 c'' d =>
      rw [hr] at h
      have h' : (if c' = c'' then some c0 else ((State.empty dom dR).after (run.take n)).spawner c') = some c := h
      by_cases hcc : c' = c''
      · subst hcc
        rw [if_pos rfl] at h'
        cases h'
        exact ⟨n, d, by omega, by rw [List.getElem?_eq_getElem hnl, hr], fun m h1 h2 => absurd h2 (by omega)⟩
      · rw [if_neg hcc] at h'
        obtain ⟨k, d1, hk, hrk, hnk⟩ := ih (by omega) h'
        exact ⟨k, d1, by omega, hrk, hext k hnk (by rw [hr]; intro h; cases h) (by rw [hr]; intro h; cases h)⟩
    | crash =>
      rw [hr] at h
      have h0 : (none : Option Ctx) = some c := h
      cases h0
    | crashWarm =>
      rw [hr] at h
      have h0 : (none : Option Ctx) = some c := h
      cases h0
    | restore snap => exact absurd (hr ▸ List.getElem_mem hnl) (hres snap)
    | _ =>
      rw [hr] at h
      obtain ⟨k, d1, hk, hrk, hnk⟩ := ih (by omega) h
      exact ⟨k, d1, by omega, hrk, hext k hnk (by rw [hr]; intro h; cases h) (by rw [hr]; intro h; cases h)⟩

end Gabbro.Core.AB
