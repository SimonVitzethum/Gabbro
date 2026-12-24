module

public import Core.Trusted.Proofs.Code.FairExists

/-
  The scheduled run is fair, so fair runs exist from every state (`fairRun_exists`). See `FairExists` for
  the scheduler and the idea of the proof.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Classical

/-- A context that does not act from step `N` on keeps the time it was last served. -/
theorem fairSched_last_stays (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (c : Ctx) (N : Nat)
    (hno : ∀ m, N ≤ m → ¬ ActsAt (fairLabel code decl hw u₀) m c) :
    ∀ j, (fairSched code decl hw u₀ (N + j)).2 c = (fairSched code decl hw u₀ N).2 c := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have step : (fairSched code decl hw u₀ (N + j + 1)).2 c = (fairSched code decl hw u₀ (N + j)).2 c := by
      rcases fairSched_last_step code decl hw u₀ (N + j) with ⟨c', r, v, _, _, _, _, hl, hlast, _⟩ | ⟨_, hlast⟩ |
        ⟨_, _, hlast, _, _, _, _, _, _⟩
      · rw [hlast]
        have hc : c ≠ c' := by
          intro h
          subst h
          exact hno (N + j) (Nat.le_add_right N j) ⟨r, v, _, _, _, _, hl⟩
        exact fairSched_upd_other _ _ hc
      · rw [hlast]
      · rw [hlast]
    exact step.trans ih

/-- The priorities below `K` at step `m`. -/
noncomputable def fairLow (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (K m : Nat) : Finset Nat :=
  (Finset.range K).filter fun k => ∃ c', Nat.pair ((fairSched code decl hw u₀ m).2 c') c' = k

/-- After step `K` the priorities below `K` only disappear: a served context gets a priority above `K`. -/
theorem fairLow_sub (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (K m : Nat) (hm : K ≤ m) :
    fairLow code decl hw u₀ K (m + 1) ⊆ fairLow code decl hw u₀ K m := by
  intro k hk
  rw [fairLow, Finset.mem_filter] at hk ⊢
  obtain ⟨hkK, c', hc'⟩ := hk
  have hk' := Finset.mem_range.mp hkK
  refine ⟨hkK, ?_⟩
  rcases fairSched_last_step code decl hw u₀ m with ⟨cs, r, v, _, _, _, _, _, hlast, _⟩ | ⟨_, hlast⟩ |
    ⟨_, _, hlast, _, _, _, _, _, _⟩
  · by_cases h : c' = cs
    · exfalso
      rw [hlast, h, fairSched_upd_self] at hc'
      have h1 := Nat.left_le_pair (m + 1) cs
      omega
    · rw [hlast, fairSched_upd_other _ _ h] at hc'
      exact ⟨c', hc'⟩
  · rw [hlast] at hc'
    exact ⟨c', hc'⟩
  · rw [hlast] at hc'
    exact ⟨c', hc'⟩

/-- When `c` (of priority `K`) is enabled after step `K` but does not act, the served context's priority
    leaves the set of priorities below `K`. -/
theorem fairLow_lost (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (K m : Nat) (c : Ctx) (hm : K ≤ m)
    (hK : Nat.pair ((fairSched code decl hw u₀ m).2 c) c = K)
    (hen : Enabled code decl hw (fairSched code decl hw u₀ m).1 c)
    (hno : ¬ ActsAt (fairLabel code decl hw u₀) m c)
    (hnd : ∀ l, fairLabel code decl hw u₀ m ≠ some (.env (.drainDev l))) :
    fairLow code decl hw u₀ K (m + 1) ⊂ fairLow code decl hw u₀ K m := by
  rw [Finset.ssubset_iff_of_subset (fairLow_sub code decl hw u₀ K m hm)]
  rcases fairSched_last_step code decl hw u₀ m with ⟨cs, r, v, _, _, _, _, hl, hlast, hmin⟩ | ⟨hnot, _⟩ |
    ⟨ld, hld, _, _⟩
  · have hne : c ≠ cs := by
      intro h
      subst h
      exact hno ⟨r, v, _, _, _, _, hl⟩
    have hle := hmin c hen
    have hneK : Nat.pair ((fairSched code decl hw u₀ m).2 cs) cs ≠ K := by
      intro h
      rw [← hK] at h
      exact hne (Nat.pair_eq_pair.mp h).2.symm
    refine ⟨Nat.pair ((fairSched code decl hw u₀ m).2 cs) cs, ?_, ?_⟩
    · rw [fairLow, Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), cs, rfl⟩
    · intro hin
      rw [fairLow, Finset.mem_filter] at hin
      obtain ⟨hr, c'', hc''⟩ := hin
      have hr' := Finset.mem_range.mp hr
      by_cases h : c'' = cs
      · rw [hlast, h, fairSched_upd_self] at hc''
        have h1 := Nat.left_le_pair (m + 1) cs
        omega
      · rw [hlast, fairSched_upd_other _ _ h] at hc''
        exact h (Nat.pair_eq_pair.mp hc'').2
  · exact absurd hen (hnot c)
  · exact absurd hld (hnd ld)

theorem fairLow_anti (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (K a : Nat) (ha : K ≤ a) :
    ∀ j, (fairLow code decl hw u₀ K (a + j)).card ≤ (fairLow code decl hw u₀ K a).card := by
  intro j
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    exact Nat.le_trans (Finset.card_le_card (fairLow_sub code decl hw u₀ K (a + j) (by omega))) ih

/-- Filtering out an element that is in the list shortens it. -/
theorem length_filter_lt_of_mem {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hp : p x = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    have hle := List.length_filter_le p ys
    by_cases hy : y = x
    · subst hy
      rw [List.filter_cons, if_neg (fun h => by rw [hp] at h; cases h)]
      simp only [List.length_cons]
      omega
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (fun h => hy h.symm)
      have hlt := ih hx'
      rw [List.filter_cons]
      split <;> simp only [List.length_cons] <;> omega

/-- A program step of a run leaves the device queue unchanged, as its instruction step and tick do. -/
theorem act_pending {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx} {r : Option Step}
    {vis : Bool} {d cell w : Nat} {rd : Bool} {t : CSys}
    (hs : CStep code decl hw u (some (.act c r vis d cell w rd)) t) :
    t.ref.devPending = u.ref.devPending := by
  cases hs with
  | act _ _ _ _ _ hexec =>
    show (Step.apply (applyOpt _ _) _).devPending = _
    rw [tick_pending, exec_applyOpt_pending hexec]

/-- A drain step of a run filters its word out of the device queue. -/
theorem env_drain_pending {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {l : Nat} {t : CSys}
    (hs : CStep code decl hw u (some (.env (.drainDev l))) t) :
    t.ref.devPending = u.ref.devPending.filter (fun p => p.2.2.loc ≠ l) := by
  cases hs with
  | env _ => rfl

/-- No step of a run has no label. -/
theorem cstep_none_false {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {t : CSys}
    (hs : CStep code decl hw u none t) : False := by
  cases hs

/-- A scheduled step from a state whose device queue is empty leaves it empty: no drain is owed, so
    the scheduler serves or waits, and neither queues a device write. -/
theorem fairSched_pending_empty_step {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {n : Nat}
    (hempty : (fairSched code decl hw u₀ n).1.ref.devPending = []) :
    (fairSched code decl hw u₀ (n + 1)).1.ref.devPending = [] := by
  obtain ⟨hstep, hdrainC, hserve, hwait⟩ := fairSched_ok code decl hw u₀ n
  have hnd : ¬ (hw.dmaCoherent = false ∧
      ∃ c via ev, (c, via, ev) ∈ (fairSched code decl hw u₀ n).1.ref.devPending) := by
    rintro ⟨_, c, via, ev, hmem⟩
    rw [hempty] at hmem
    cases hmem
  by_cases hen : ∃ c, Enabled code decl hw (fairSched code decl hw u₀ n).1 c
  · obtain ⟨c', r, v, d, cell, w, rd, hlabel, _, _⟩ := hserve hen hnd
    rw [hlabel] at hstep
    cases hstep with
    | inl hs =>
      rw [act_pending hs, hempty]
    | inr hnone => cases hnone.1
  · obtain ⟨hlabel, hstate⟩ := hwait hen hnd
    rw [hlabel] at hstep
    cases hstep with
    | inl hs => exact (cstep_none_false hs).elim
    | inr hnone =>
      rw [hnone.2]
      exact hempty

/-- On incoherent hardware the scheduled run's queue shrinks by at least one entry at every step
    while it is nonempty (the scheduler drains first), so after as many steps as there were entries
    it is empty. -/
theorem fairSched_pending_bound {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys}
    (hcoh : hw.dmaCoherent = false) :
    ∀ n, n ≤ u₀.ref.devPending.length →
      (fairSched code decl hw u₀ n).1.ref.devPending.length ≤ u₀.ref.devPending.length - n := by
  intro n
  induction n with
  | zero => intro _; exact Nat.le_refl _
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    by_cases hempty : (fairSched code decl hw u₀ n).1.ref.devPending = []
    · rw [fairSched_pending_empty_step hempty]
      exact Nat.zero_le _
    · obtain ⟨hstep, hdrainC, -, -⟩ := fairSched_ok code decl hw u₀ n
      obtain ⟨c0, via0, ev0, hmem0⟩ :
          ∃ c via ev, (c, via, ev) ∈ (fairSched code decl hw u₀ n).1.ref.devPending := by
        by_contra hcon
        apply hempty
        rw [List.eq_nil_iff_forall_not_mem]
        rintro ⟨c, via, ev⟩ hmem
        exact hcon ⟨c, via, ev, hmem⟩
      obtain ⟨l, c', via', ev', hlabel, -, hmem', hloc'⟩ := hdrainC ⟨hcoh, c0, via0, ev0, hmem0⟩
      rw [hlabel] at hstep
      cases hstep with
      | inl hs =>
        have hlt : (fairSched code decl hw u₀ (n + 1)).1.ref.devPending.length <
            (fairSched code decl hw u₀ n).1.ref.devPending.length := by
          rw [env_drain_pending hs]
          exact length_filter_lt_of_mem hmem' (decide_eq_false (fun h => h hloc'))
        omega
      | inr hnone => cases hnone.1

/-- On incoherent hardware the scheduled run's device queue is empty from the start's length on. -/
theorem fairSched_pending_empty {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys}
    (hcoh : hw.dmaCoherent = false) :
    ∀ m, u₀.ref.devPending.length ≤ m → (fairSched code decl hw u₀ m).1.ref.devPending = [] := by
  intro m hm
  have hbound : (fairSched code decl hw u₀ u₀.ref.devPending.length).1.ref.devPending.length ≤
      u₀.ref.devPending.length - u₀.ref.devPending.length :=
    fairSched_pending_bound hcoh _ (Nat.le_refl _)
  have hempty0 : (fairSched code decl hw u₀ u₀.ref.devPending.length).1.ref.devPending = [] := by
    apply List.length_eq_zero_iff.mp
    omega
  obtain ⟨k, rfl⟩ : ∃ k, m = u₀.ref.devPending.length + k := ⟨m - u₀.ref.devPending.length, by omega⟩
  clear hm
  induction k with
  | zero => simpa only [Nat.add_zero] using hempty0
  | succ k ih =>
    rw [Nat.add_succ]
    exact fairSched_pending_empty_step ih

/-- The scheduled run is fair. -/
theorem fairSched_fair (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) :
    FairRun code decl hw (fun n => (fairSched code decl hw u₀ n).1) (fairLabel code decl hw u₀) := by
  obtain ⟨S, hS⟩ : ∃ S, ∀ m, S ≤ m → ∀ l,
      fairLabel code decl hw u₀ m ≠ some (.env (.drainDev l)) := by
    by_cases hcoh : hw.dmaCoherent = false
    · refine ⟨u₀.ref.devPending.length, fun m hm l hl => ?_⟩
      have hempty : (fairSched code decl hw u₀ m).1.ref.devPending = [] := fairSched_pending_empty hcoh m hm
      rcases fairSched_last_step code decl hw u₀ m with hs | hw2 | hd
      · obtain ⟨c', r, v, d, cell, w, rd, hlab, _, _⟩ := hs
        rw [hlab] at hl
        cases hl
      · obtain ⟨_, _, _, hwait⟩ := fairSched_ok code decl hw u₀ m
        obtain ⟨hnot, -⟩ := hw2
        have hnd : ¬ (hw.dmaCoherent = false ∧
            ∃ c via ev, (c, via, ev) ∈ (fairSched code decl hw u₀ m).1.ref.devPending) := by
          rintro ⟨_, c, via, ev, hmem⟩
          rw [hempty] at hmem
          cases hmem
        have hnone : fairLabel code decl hw u₀ m = none :=
          (hwait (fun h => by obtain ⟨c0, hc0⟩ := h; exact hnot c0 hc0) hnd).1
        rw [hnone] at hl
        cases hl
      · obtain ⟨_, _, _, c, via, ev, hmem, -⟩ := hd
        rw [hempty] at hmem
        cases hmem
    · refine ⟨0, fun m _ l hl => ?_⟩
      rcases fairSched_last_step code decl hw u₀ m with hs | hw2 | hd
      · obtain ⟨c', r, v, d, cell, w, rd, hlab, _, _⟩ := hs
        rw [hlab] at hl
        cases hl
      · obtain ⟨_, _, _, hwait⟩ := fairSched_ok code decl hw u₀ m
        obtain ⟨hnot, -⟩ := hw2
        have hnd : ¬ (hw.dmaCoherent = false ∧
            ∃ c via ev, (c, via, ev) ∈ (fairSched code decl hw u₀ m).1.ref.devPending) :=
          fun hd => hcoh hd.1
        have hnone : fairLabel code decl hw u₀ m = none :=
          (hwait (fun h => by obtain ⟨c0, hc0⟩ := h; exact hnot c0 hc0) hnd).1
        rw [hnone] at hl
        cases hl
      · obtain ⟨_, _, _, _, _, _, _, _, hcoh2⟩ := hd
        exact hcoh hcoh2
  refine ⟨fun _ n c shp _ hl => ?_, fun c _ hinf N0 => ?_, fun l n hcoh hpend => ?_⟩
  · obtain ⟨-, hdrain, hserve, hwait⟩ := fairSched_ok code decl hw u₀ n
    by_cases hd : hw.dmaCoherent = false ∧ ∃ c via ev, (c, via, ev) ∈ (fairSched code decl hw u₀ n).1.ref.devPending
    · obtain ⟨_, _, _, _, h, _⟩ := hdrain hd
      cases h.symm.trans hl
    · by_cases he : ∃ c, Enabled code decl hw (fairSched code decl hw u₀ n).1 c
      · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hserve he hd
        cases h.symm.trans hl
      · cases (hwait he hd).1.symm.trans hl
  · apply Classical.byContradiction
    intro hnot
    have hno : ∀ m, N0 + S ≤ m → ¬ ActsAt (fairLabel code decl hw u₀) m c :=
      fun m hm ha => hnot ⟨m, by omega, ha⟩
    have hstay := fairSched_last_stays code decl hw u₀ c (N0 + S) hno
    obtain ⟨K, hK⟩ : ∃ K, Nat.pair ((fairSched code decl hw u₀ (N0 + S)).2 c) c = K := ⟨_, rfl⟩
    have hKm : ∀ m, N0 + S + K ≤ m → Nat.pair ((fairSched code decl hw u₀ m).2 c) c = K := by
      intro m hm
      have h := hstay (m - (N0 + S))
      rw [Nat.add_sub_cancel' (by omega)] at h
      rw [h]
      exact hK
    have hdec : ∀ j, ∃ m, N0 + S + K ≤ m ∧
        (fairLow code decl hw u₀ K m).card + j ≤ (fairLow code decl hw u₀ K (N0 + S + K)).card := by
      intro j
      induction j with
      | zero => exact ⟨N0 + S + K, Nat.le_refl _, Nat.le_refl _⟩
      | succ j ih =>
        obtain ⟨m, hm, hj⟩ := ih
        obtain ⟨m', hm', hen⟩ := hinf m
        have hlt := Finset.card_lt_card
          (fairLow_lost code decl hw u₀ K m' c (by omega) (hKm m' (by omega)) hen (hno m' (by omega))
            (hS m' (by omega)))
        have hle := fairLow_anti code decl hw u₀ K m (by omega) (m' - m)
        rw [Nat.add_sub_cancel' hm'] at hle
        exact ⟨m' + 1, by omega, by omega⟩
    obtain ⟨m, _, hm⟩ := hdec ((fairLow code decl hw u₀ K (N0 + S + K)).card + 1)
    omega
  · exfalso
    obtain ⟨c, via, ev, hmem, -⟩ := hpend (n + u₀.ref.devPending.length) (Nat.le_add_right n _)
    have hempty : (fairSched code decl hw u₀ (n + u₀.ref.devPending.length)).1.ref.devPending = [] :=
      fairSched_pending_empty hcoh _ (Nat.le_add_left _ _)
    rw [hempty] at hmem
    cases hmem

/-- From every state of machine A there is an infinite run on which hardware and host are fair, and on which
    no outside step stands but the drains fairness owes. -/
theorem fairRun_exists (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) :
    ∃ state label, IsInfRun code decl hw u₀ state label ∧ FairRun code decl hw state label ∧
      ∀ n, label n = none ∨ (∃ c r v d cell w rd, label n = some (.act c r v d cell w rd)) ∨
        ∃ l, label n = some (.env (.drainDev l)) :=
  ⟨fun n => (fairSched code decl hw u₀ n).1, fairLabel code decl hw u₀,
    ⟨rfl, fun n => (fairSched_ok code decl hw u₀ n).1⟩, fairSched_fair code decl hw u₀,
    fun n => fairLabel_kind code decl hw u₀ n⟩

end Gabbro.Core.Ref
