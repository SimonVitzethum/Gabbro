module

public import Core.Trusted.Proofs.Runs.Flow.Same.Events

/-
  An invariant of one context of machine B along its events. `ThreadSteps.walk`: what holds at the start, stays while
  the context has no event and survives each of its steps holds before every event of the context.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

theorem Execution.WellFormed.lt_size (h : x.WellFormed) {i : Nat} {e : Ev} (he : x.event i = some e) : i < x.size :=
  (h.domain i).mp (by rw [he]; rfl)

/-- Two events of one context lie in the order of their indices. -/
theorem Execution.WellFormed.hbSame (h : x.WellFormed) {i j : Nat} {e e' : Ev} (hi : x.event i = some e)
    (hj : x.event j = some e') (hc : e.ctx = e'.ctx) (h1 : e.ofHw = false) (h2 : e'.ofHw = false) (hij : i < j) :
    Hb x i j := by
  rcases h.poTotal i j e e' (Nat.ne_of_lt hij) hi hj hc h1 h2 with h' | h'
  · exact .po h'
  · exact absurd (h.hbForward _ _ (.po h')) (Nat.not_lt.mpr (Nat.le_of_lt hij))

theorem Execution.WellFormed.hbDown (h : x.WellFormed) {i k : Nat} (hk : x.event k = some .crash ∨
    x.event k = some .crashWarm) (hik : i < k) : Hb x i k := h.crashIn k i hk hik

theorem Execution.WellFormed.downHb (h : x.WellFormed) {j k : Nat} {e : Ev} (hk : x.event k = some .crash ∨
    x.event k = some .crashWarm) (hj : x.event j = some e) (hkj : k < j) : Hb x k j := h.crashOut k j hk ⟨e, hj⟩ hkj

/-- A crash between two events in happens-before is one between their indices. -/
theorem Execution.WellFormed.crash_iff (h : x.WellFormed) {i j : Nat} {e : Ev} (hj : x.event j = some e) :
    x.CrashBetween i j ↔ ∃ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ i < k ∧ k < j :=
  ⟨fun ⟨k, hk, h1, h2⟩ => ⟨k, hk, h.hbForward _ _ h1, h.hbForward _ _ h2⟩,
    fun ⟨k, hk, h1, h2⟩ => ⟨k, hk, h.hbDown hk h1, h.downHb hk hj h2⟩⟩

/-- The events of a context in the order of their indices. -/
theorem Execution.EventsOf.sorted {evs : List (Nat × Ev)} (hw : x.WellFormed) (h : x.EventsOf c evs) :
    evs.Pairwise fun p q => p.1 < q.1 := h.2.2.imp fun h => hw.hbForward _ _ h

theorem ThreadSteps.walk {P : Nat → ThreadStage → Prop} (hwf : x.WellFormed)
    (idle : ∀ n m s, n ≤ m → m ≤ x.size → (∀ k e, n ≤ k → k < m → x.event k = some e → ¬ e.Of c) → P n s → P m s)
    (ran : ∀ m t t₁, m ≤ x.size → P m (.run t) → ThreadRan x code hw c m t t₁ → P m (.run t₁))
    (go : ∀ i e s s', x.event i = some e → e.Of c → P i s → ThreadGo x code hw c i s e s' → P (i + 1) s')
    {s : ThreadStage} {evs : List (Nat × Ev)} (h : ThreadSteps x code hw c s evs) : ∀ n, n ≤ x.size →
    (∀ p ∈ evs, n ≤ p.1 ∧ x.event p.1 = some p.2 ∧ p.2.Of c) → evs.Pairwise (fun p q => p.1 < q.1) →
    (∀ i e, n ≤ i → x.event i = some e → e.Of c → (i, e) ∈ evs) → P n s →
    ∀ p ∈ evs, ∃ s₁ s₂, P p.1 s₁ ∧ ThreadGo x code hw c p.1 s₁ p.2 s₂ := by
  induction h with
  | done => intro _ _ _ _ _ _ p hp; cases hp
  | ran t t₁ evs h1 _ _ ih =>
    intro n hn hev hs hall hP
    have hm : n ≤ nextIndex x evs ∧ nextIndex x evs ≤ x.size ∧ ∀ p ∈ evs, nextIndex x evs ≤ p.1 := by
      cases evs with
      | nil => exact ⟨hn, Nat.le_refl _, fun p hp => by cases hp⟩
      | cons p evs =>
        obtain ⟨h2, h3, -⟩ := hev p List.mem_cons_self
        refine ⟨h2, Nat.le_of_lt (hwf.lt_size h3), fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.le_refl _
        · exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 q hq)
    refine ih _ hm.2.1 (fun p hp => ⟨hm.2.2 p hp, (hev p hp).2⟩) hs
      (fun i e hi he hc => hall i e (Nat.le_trans hm.1 hi) he hc) (ran _ _ _ hm.2.1 (idle _ _ _ hm.1 hm.2.1 ?_ hP) h1)
    intro k e hk hk' he hc
    exact absurd (hm.2.2 _ (hall k e hk he hc)) (Nat.not_le.mpr hk')
  | go s s' i e evs h1 _ ih =>
    intro n hn hev hs hall hP p hp
    obtain ⟨h2, h3, h4⟩ := hev (i, e) List.mem_cons_self
    have hlt := (List.pairwise_cons.mp hs).1
    have hPi : P i s := idle _ _ _ h2 (Nat.le_of_lt (hwf.lt_size h3)) (fun k e' hk hk' he hc => by
      rcases List.mem_cons.mp (hall k e' hk he hc) with h5 | h5
      · cases h5; exact Nat.lt_irrefl _ hk'
      · exact Nat.lt_asymm hk' (hlt _ h5)) hP
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨s, s', hPi, h1⟩
    · refine ih (i + 1) (hwf.lt_size h3) (fun q hq => ⟨hlt q hq, (hev q (List.mem_cons_of_mem _ hq)).2⟩)
        (List.pairwise_cons.mp hs).2 (fun j e' hj he hc => ?_) (go i e s s' h3 h4 hPi h1) p hp
      rcases List.mem_cons.mp (hall j e' (Nat.le_trans h2 (Nat.le_of_succ_le hj)) he hc) with h5 | h5
      · cases h5; exact absurd hj (Nat.not_succ_le_self _)
      · exact h5

/-- The walk over all events of a context of an execution. -/
theorem Thread.walk {P : Nat → ThreadStage → Prop} (hwf : x.WellFormed)
    (idle : ∀ n m s, n ≤ m → m ≤ x.size → (∀ k e, n ≤ k → k < m → x.event k = some e → ¬ e.Of c) → P n s → P m s)
    (ran : ∀ m t t₁, m ≤ x.size → P m (.run t) → ThreadRan x code hw c m t t₁ → P m (.run t₁))
    (go : ∀ i e s s', x.event i = some e → e.Of c → P i s → ThreadGo x code hw c i s e s' → P (i + 1) s')
    {t : TCtl} {evs : List (Nat × Ev)} (h : Thread x code hw c t evs) (hx : x.EventsOf c evs) (h0 : P 0 (.run t))
    {i : Nat} {e : Ev} (he : x.event i = some e) (hc : e.Of c) :
    ∃ s₁ s₂, P i s₁ ∧ ThreadGo x code hw c i s₁ e s₂ :=
  h.steps.walk hwf idle ran go 0 (Nat.zero_le _) (fun p hp => ⟨Nat.zero_le _, hx.2.1 p hp⟩) (hx.sorted hwf)
    (fun i e _ he hc => hx.1 i e he hc) h0 (i, e) (hx.1 i e he hc)

end Gabbro.Core.Axiomatic
