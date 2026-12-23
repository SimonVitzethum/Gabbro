module
public import Core.Trusted.Proofs.Solo.Walk
public import Core.Trusted.Proofs.Ideal.Later.Threads
public import Core.Trusted.Proofs.Ideal.Later.Extend

/-
  An invariant of one context of machine B at the control it has come to at the end of an execution (`Passes.walk`),
  and that a context which has not ended has come to one (`Thread.comes`).
-/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

theorem Passes.walk {P : Nat → ThreadStage → Prop} (hwf : x.WellFormed)
    (idle : ∀ n m s, n ≤ m → m ≤ x.size → (∀ k e, n ≤ k → k < m → x.event k = some e → ¬ e.Of c) → P n s → P m s)
    (ran : ∀ m t t₁, m ≤ x.size → P m (.run t) → ThreadRan x code hw c m t t₁ → P m (.run t₁))
    (go : ∀ i e s s', x.event i = some e → e.Of c → P i s → ThreadGo x code hw c i s e s' → P (i + 1) s')
    {s : ThreadStage} {evs : List (Nat × Ev)} {u : TCtl} (h : Passes x code hw c s evs u) : ∀ n, n ≤ x.size →
    (∀ p ∈ evs, n ≤ p.1 ∧ x.event p.1 = some p.2 ∧ p.2.Of c) → evs.Pairwise (fun p q => p.1 < q.1) →
    (∀ i e, n ≤ i → x.event i = some e → e.Of c → (i, e) ∈ evs) → P n s → P x.size (.run u) := by
  induction h with
  | here t =>
    exact fun n hn _ _ hall hP => idle _ _ _ hn (Nat.le_refl _) (fun k e h1 _ h3 h4 => by
      cases hall k e h1 h3 h4) hP
  | ran t t₁ u evs h1 _ ih =>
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
  | go s s' i e evs u h1 _ ih =>
    intro n hn hev hs hall hP
    obtain ⟨h2, h3, h4⟩ := hev (i, e) List.mem_cons_self
    have hlt := (List.pairwise_cons.mp hs).1
    have hPi : P i s := idle _ _ _ h2 (Nat.le_of_lt (hwf.lt_size h3)) (fun k e' hk hk' he hc => by
      rcases List.mem_cons.mp (hall k e' hk he hc) with h5 | h5
      · cases h5; exact Nat.lt_irrefl _ hk'
      · exact Nat.lt_asymm hk' (hlt _ h5)) hP
    refine ih (i + 1) (hwf.lt_size h3) (fun q hq => ⟨hlt q hq, (hev q (List.mem_cons_of_mem _ hq)).2⟩)
      (List.pairwise_cons.mp hs).2 (fun j e' hj he hc => ?_) (go i e s s' h3 h4 hPi h1)
    rcases List.mem_cons.mp (hall j e' (Nat.le_trans h2 (Nat.le_of_succ_le hj)) he hc) with h5 | h5
    · cases h5; exact absurd hj (Nat.not_succ_le_self _)
    · exact h5

/-- A context that has not ended has come to a control with the invariant, and goes on from it in every execution that
    agrees with `x` below its end. -/
theorem Thread.comes {P : Nat → ThreadStage → Prop} (hwf : x.WellFormed)
    (idle : ∀ n m s, n ≤ m → m ≤ x.size → (∀ k e, n ≤ k → k < m → x.event k = some e → ¬ e.Of c) → P n s → P m s)
    (ran : ∀ m t t₁, m ≤ x.size → P m (.run t) → ThreadRan x code hw c m t t₁ → P m (.run t₁))
    (go : ∀ i e s s', x.event i = some e → e.Of c → P i s → ThreadGo x code hw c i s e s' → P (i + 1) s')
    {t : TCtl} {evs : List (Nat × Ev)} (h : Thread x code hw c t evs) (hx : x.EventsOf c evs) (hn : x.NotEnded c)
    (h0 : P 0 (.run t)) : ∃ u, P x.size (.run u) ∧ ∀ {y : Execution}, Carries x y x.size → ∀ rest,
      Thread y code hw c u rest → Thread y code hw c t (evs ++ rest) := by
  obtain ⟨u, h1, h2⟩ := (h.pays fun p hp => hwf.lt_size (hx.2.1 p hp).1).2.resolve_left (not_stopped hwf hx hn)
  exact ⟨u, h1.walk hwf idle ran go 0 (Nat.zero_le _) (fun p hp => ⟨Nat.zero_le _, hx.2.1 p hp⟩) (hx.sorted hwf)
    (fun i e _ he hc => hx.1 i e he hc) h0, h2⟩

end Gabbro.Core.Axiomatic
