module

public import Core.Trusted.Proofs.AB.Several.Next.Base
public import Core.Trusted.Proofs.AB.Several.Beside.Turn
public import Core.Trusted.Proofs.AB.Several.Memory.Words
public import Core.Trusted.Proofs.Memory.Order.Parts

/-
  An execution of B with several contexts and one more event of one of them keeps the guarantees of the runtime
  (`runtime_snoc`): a read takes the last update of its word, a lock goes to the context whose turn it is, and a context
  waited for has ended.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {c : Ctx} {e : Ev} {k : Nat} {lk : Nat → Option (Ctx × Nat)} {tk : Ctx → Nat → Option Nat}
  {sv nx : Nat → Nat}

/-- Some index satisfying a predicate has a least one satisfying it. -/
theorem nat_exists_first {p : Nat → Prop} (h : ∃ i, p i) : ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  classical
  obtain ⟨i, hi⟩ := h
  revert hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hex : ∃ j, j < i ∧ p j
    · obtain ⟨j, hji, hj⟩ := hex
      exact ih j hji hj
    · exact ⟨i, hi, fun j hj => Nat.le_of_not_lt fun hlt => hex ⟨j, hlt, hj⟩⟩


/-- Some index below a bound satisfying a predicate has a greatest such index below the bound. -/
theorem nat_exists_last_lt {p : Nat → Prop} : ∀ n : Nat, (∃ i, i < n ∧ p i) →
    ∃ m, m < n ∧ p m ∧ ∀ j, j < n → p j → j ≤ m := by
  classical
  intro n
  induction n with
  | zero =>
    intro h
    obtain ⟨i, hi, -⟩ := h
    exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro h
    by_cases hn : p n
    · refine ⟨n, Nat.lt_succ_self n, hn, fun j hj _ => Nat.le_of_lt_succ hj⟩
    · have hlt : ∃ i, i < n ∧ p i := by
        obtain ⟨i, hi, hp⟩ := h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
        · exact ⟨i, h1, hp⟩
        · exact absurd hp hn
      obtain ⟨m, hm, hp, hmax⟩ := ih hlt
      refine ⟨m, Nat.lt_succ_of_lt hm, hp, fun j hj hpj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
      · exact hmax j h1 hpj
      · exact absurd hpj hn


/-- A lock that is free after `x` was released by the context that acquired it last, so each acquisition of it since the
    last start is ordered before an acquisition that comes next. -/
theorem acquires_before_aux (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event) (hr : Runtime x)
    (hu : x.Up k x.size) (L : Locks x k x.size lk tk sv nx)
    (hl : ∀ i c l, k ≤ i → x.event i = some (.lockRelease c l) → ∃ a r, k ≤ a ∧ a < i ∧
      x.event a = some (.lockAcquire c l r) ∧ ∀ j, a < j → j < i → x.event j ≠ some (.lockRelease c l))
    {l r : Nat} (hq : lk l = none) {a : Nat} (ha : k ≤ a) {c' r' : Nat}
    (h : x.event a = some (.lockAcquire c' l r')) : ∃ t, x.event t = some (.lockRelease c' l) ∧ Hb x a t ∧
      Hb (x.snoc c (.lockAcquire c l r)) t x.size := by
  classical
  have key : ∀ d : Nat, ∀ {a : Nat} {c' r' : Nat}, x.size - a ≤ d → k ≤ a →
      x.event a = some (.lockAcquire c' l r') → ∃ t, x.event t = some (.lockRelease c' l) ∧ Hb x a t ∧
        Hb (x.snoc c (.lockAcquire c l r)) t x.size := by
    intro d
    induction d with
    | zero =>
      intro a c' r' hd _ h
      have hlt := hx.lt h
      exfalso
      omega
    | succ d ih =>
      intro a c' r' hd ha h
      have hasz := hx.lt h
      -- the first release of this acquisition itself
      have hexrel : ∃ t, a < t ∧ t < x.size ∧ x.event t = some (.lockRelease c' l) := by
        by_contra hcon
        have hnone : ∀ i, a < i → i < x.size → x.event i ≠ some (.lockRelease c' l) :=
          fun i h1 h2 h3 => hcon ⟨i, h1, h2, h3⟩
        have htaken := L.taken a c' l r' ha hasz h hnone
        rw [hq] at htaken
        cases htaken
      obtain ⟨t, ⟨hat, htsz, htrel⟩, htmin⟩ := nat_exists_first hexrel
      have hbt : Hb x a t := hx.hbSame h htrel rfl rfl rfl hat
      refine ⟨t, htrel, hbt, ?_⟩
      -- the first event of lock `l` after `t`, if any
      have hlock : (∃ i, t < i ∧ i < x.size ∧ ((∃ c₂ r₂, x.event i = some (.lockAcquire c₂ l r₂)) ∨
          (∃ c₂, x.event i = some (.lockRelease c₂ l)))) ∨
          ¬ (∃ i, t < i ∧ i < x.size ∧ ((∃ c₂ r₂, x.event i = some (.lockAcquire c₂ l r₂)) ∨
            (∃ c₂, x.event i = some (.lockRelease c₂ l)))) := Classical.em _
      rcases hlock with hex2 | hno2
      · obtain ⟨a₂, ⟨hta₂, ha₂sz, hkind⟩, ha₂min⟩ := nat_exists_first hex2
        rcases hkind with ⟨c₂, r₂, hacq⟩ | ⟨c₂, hrel⟩
        · -- an acquisition `a₂`: `t → a₂` is a handoff, and induction closes the rest
          have hhand : x.handoff t a₂ := by
            rw [hh]
            refine ⟨hta₂, Or.inl ⟨c', c₂, l, r₂, htrel, hacq, fun j hj1 hj2 c₃ r₃ => ⟨fun hj => ?_, fun hj => ?_⟩⟩⟩
            · exact absurd (ha₂min j ⟨hj1, Nat.lt_trans hj2 ha₂sz, Or.inr ⟨c₃, hj⟩⟩)
                (Nat.not_le.mpr hj2)
            · exact absurd (ha₂min j ⟨hj1, Nat.lt_trans hj2 ha₂sz, Or.inl ⟨c₃, r₃, hj⟩⟩)
                (Nat.not_le.mpr hj2)
          have hba₂ : Hb x t a₂ := Hb.sw (Or.inr (Or.inl hhand))
          have hk₂ : k ≤ a₂ := Nat.le_trans ha (Nat.le_of_lt (Nat.lt_trans hat hta₂))
          have hd₂ : x.size - a₂ ≤ d := by omega
          obtain ⟨t₂, ht₂rel, hba₂t₂, hbt₂⟩ := ih hd₂ hk₂ hacq
          have ht₂sz := hx.lt ht₂rel
          have hba₂t₂' : Hb (x.snoc c (.lockAcquire c l r)) a₂ t₂ := (snoc_hb hx hh ht₂sz).mpr hba₂t₂
          have hta₂' : Hb (x.snoc c (.lockAcquire c l r)) t a₂ := (snoc_hb hx hh ha₂sz).mpr hba₂
          exact Hb.trans (Hb.trans hta₂' hba₂t₂') hbt₂
        · -- a release `a₂`: impossible, its acquisition is ordered against `a` and `t`
          obtain ⟨a', r₁, hka', ha'a₂, hacq', hnorel⟩ := hl a₂ c₂ l (Nat.le_trans ha
            (Nat.le_of_lt (Nat.lt_trans hat hta₂))) hrel
          rcases Nat.lt_trichotomy a' a with hlt | heq | hgt
          · rcases hr.lockExclusive a' a c₂ c' l r₁ r' hacq' h (Nat.ne_of_lt hlt) with
              ⟨t', ht'rel, hb1, hb2⟩ | ⟨t', -, hb1, hb2⟩ | hcr | hcr
            · exact absurd ht'rel (hnorel t' (hx.hbForward _ _ hb1)
                (Nat.lt_trans (hx.hbForward _ _ hb2) (Nat.lt_trans hat hta₂)))
            · exact absurd (Nat.lt_trans (hx.hbForward _ _ hb2) hlt) (Nat.not_lt.mpr
                (Nat.le_of_lt (hx.hbForward _ _ hb1)))
            · exact absurd hcr (hu.none hx hka' (Nat.le_of_lt hasz))
            · exact absurd hcr (hu.none hx ha (Nat.le_of_lt (Nat.lt_trans ha'a₂ ha₂sz)))
          · subst heq
            have hcc : c₂ = c' := by
              have h1 := congrArg Ev.ctx (Option.some.inj (hacq'.symm.trans h))
              exact h1
            subst hcc
            exact absurd htrel (hnorel t hat hta₂)
          · rcases hr.lockExclusive a a' c' c₂ l r' r₁ h hacq' (Nat.ne_of_lt hgt) with
              ⟨t', ht'rel, hb1, hb2⟩ | ⟨t', ht'rel, hb1, hb2⟩ | hcr | hcr
            · have ht't : t ≤ t' := htmin t' ⟨hx.hbForward _ _ hb1,
                Nat.lt_trans (hx.hbForward _ _ hb2) (Nat.lt_trans ha'a₂ ha₂sz), ht'rel⟩
              by_cases hle : a' ≤ t
              · exact absurd (Nat.lt_of_lt_of_le (hx.hbForward _ _ hb2) hle) (Nat.not_lt.mpr ht't)
              · have hlt : t < a' := Nat.lt_of_not_le hle
                exact absurd (ha₂min a' ⟨hlt, Nat.lt_trans ha'a₂ ha₂sz, Or.inl ⟨c₂, r₁, hacq'⟩⟩)
                  (Nat.not_le.mpr ha'a₂)
            · exact absurd (Nat.lt_trans (hx.hbForward _ _ hb1) (hx.hbForward _ _ hb2))
                (Nat.not_lt_of_gt hgt)
            · exact absurd hcr (hu.none hx ha (Nat.le_of_lt (Nat.lt_trans ha'a₂ ha₂sz)))
            · exact absurd hcr (hu.none hx hka' (Nat.le_of_lt hasz))
      · -- no lock event after `t`: the handoff to the new acquisition is direct
        have hnone : ∀ j, t < j → j < x.size → ∀ c₃ r₃, x.event j ≠ some (.lockRelease c₃ l) ∧
            x.event j ≠ some (.lockAcquire c₃ l r₃) := fun j hj1 hj2 c₃ r₃ =>
          ⟨fun hjj => hno2 ⟨j, hj1, hj2, Or.inr ⟨c₃, hjj⟩⟩,
            fun hjj => hno2 ⟨j, hj1, hj2, Or.inl ⟨c₃, r₃, hjj⟩⟩⟩
        have hhand : (x.snoc c (.lockAcquire c l r)).handoff t x.size := by
          refine ⟨htsz, Or.inl ⟨c', c, l, r, ?_, snoc_last (c := c), ?_⟩⟩
          · exact (snoc_event (c := c) htsz).trans htrel
          · intro j hj1 hj2 c₃ r₃
            constructor
            · intro hjj
              exact (hnone j hj1 hj2 c₃ r₃).1 ((snoc_event (c := c) hj2).symm.trans hjj)
            · intro hjj
              exact (hnone j hj1 hj2 c₃ r₃).2 ((snoc_event (c := c) hj2).symm.trans hjj)
        exact Hb.sw (Or.inr (Or.inl hhand))
  exact key (x.size - a) (Nat.le_refl _) ha h


theorem multiCopy_snoc_aux {outside : Ctx → Bool} (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (hs : ∀ i e, x.event i = some e → e.Shared) (ha : e.AddsOf c) (ht : x.Takes e) (ho : outside c = false)
    (h : x.MultiCopyAtomic outside) : (x.snoc c e).MultiCopyAtomic outside := by
  have T := snoc_kin hx hh ha
  have shy := snoc_shared hx hh ha hs ht
  have accY : ∀ {i h ev a d}, (x.snoc c e).event i = some (.access h ev a d) →
      ev.order = .na ∨ ev.order = .rlx := fun hev => (shy _ _ hev).1
  have notSc : ∀ {i h ev a d}, (x.snoc c e).event i = some (.access h ev a d) → ev.order ≠ .sc := by
    intro i h ev a d hev hsc
    rcases accY hev with hord | hord <;> cases hord.symm.trans hsc
  have old : ∀ {i}, (x.snoc c e).IsScOrOutside outside i → i < x.size ∧ x.IsScOrOutside outside i := by
    rintro i (⟨h, ev, a, d, h1, h2⟩ | ⟨h, ev, a, d, h1, h2, h3⟩)
    · exact (notSc h1 h2).elim
    · rcases snoc_cases hx h1 with ⟨hi, h1x⟩ | ⟨rfl, heq⟩
      · exact ⟨hi, .inr ⟨h, ev, a, d, h1x, h2, h3⟩⟩
      · have hctx : ev.ctx = c := by
          have h1 : e.ctx = c := ha.ctx_eq.1
          rw [← heq] at h1
          exact h1
        rw [hctx] at h3
        cases ho.symm.trans h3
  obtain ⟨S, h1, h2, h3, h4, -, -⟩ := h
  exact ⟨S, h1, h2, fun i j hi hj => h3 i j (old hi).2 (old hj).2,
    fun i j hi hj hb => h4 i j (old hi).2 (old hj).2 ((T.hb _ _ (old hj).1).mp hb),
    fun j h ev a d w v h1 h2 => ((notSc h1) h2).elim,
    fun j h ev a d v h1 h2 => ((notSc h1) h2).elim⟩


/-- An access whose events are all shared is no sequentially consistent access and no read-modify-write, and it
    covers the whole word. -/
theorem shared_access {y : Execution} (hsy : ∀ i e, y.event i = some e → e.Shared)
    {i : Nat} {h : Handle} {ev : Event} {a : Option Nat} {d : Nat}
    (hev : y.event i = some (.access h ev a d)) :
    ev.part = {} ∧ ev.base = none ∧ ev.order ≠ .sc ∧ ev.kind ≠ .rmw := by
  have hsh := hsy i _ hev
  refine ⟨hsh.2.2.2.1, hsh.2.2.2.2, ?_, hsh.2.1⟩
  rcases hsh.1 with hord | hord <;> intro hsc <;> cases hord.symm.trans hsc

/-- Where a read of an execution whose events are all shared takes its value from. -/
theorem shared_reads_source {y : Execution} (hr : Runtime y)
    (hsy : ∀ i e, y.event i = some e → e.Shared)
    {j i : Nat} {h : Handle} {ev : Event} {a : Option Nat} {d : Nat}
    (hj : y.event j = some (.access h ev a d)) (hi : ev.rf = some i) :
    (i < j ∧ ¬ Hb y j i) ∧ ((∃ h' e' a' d', y.event i = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧
      e'.loc = ev.loc ∧ e'.part.meets ev.part = true ∧
      (ev.kind = .read → ev.value = ev.part.keep e'.value)) ∨
      (y.Zeroes i ev.loc ∧ (ev.kind = .read → ev.value = 0))) := by
  rcases hr.readsFrom _ _ _ _ _ _ hj hi with ⟨h', e', a', d', h1, h2, h3, hm, h4, h5, h6⟩ |
    ⟨h1, h4, h5, h6⟩ | ⟨v, h1, -, -, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩, -⟩
  · exact ⟨⟨h4, h5⟩, .inl ⟨h', e', a', d', h1, h2, h3, hm, h6⟩⟩
  · exact ⟨⟨h4, h5⟩, .inr ⟨h1, h6⟩⟩
  · exact (hsy _ _ h1).elim
  · exact (hsy _ _ h1).elim
  · exact (hsy _ _ h1).elim
  · exact (hsy _ _ h1).elim
  · exact (hsy _ _ h1).elim

/-- What a read naming its source takes, where the event reads the last update of its word. -/
theorem takes_read_source {y : Execution} {e0 : Ev} (ht : y.Takes e0)
    {h : Handle} {ev : Event} {a : Option Nat} {d : Nat} (h1 : e0 = .access h ev a d)
    {w : Nat} (h2 : ev.rf = some w) :
    ev.kind = .read ∧ w < y.size ∧
      (∀ k, w < k → k < y.size → ¬ (y.event k = some .crash ∨ y.event k = some .crashWarm)) ∧
      (∀ u, u < y.size → y.Updates u ev.loc → ¬ Hb y w u) ∧
      ((∃ h' e' a' d', y.event w = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = ev.loc ∧
        ev.value = e'.value) ∨ (y.Zeroes w ev.loc ∧ ev.value = 0)) := by
  rcases (ht _ _ _ _ h1).2 with ⟨-, h3⟩ | ⟨h3, w', h4, h5⟩
  · cases h3.symm.trans h2
  · cases h4.symm.trans h2
    exact ⟨h3, h5⟩

/-- A wait before the end is ordered before a wait added at the end, by the handoff of the canonical graph. -/
theorem snoc_hb_wait (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event) (ha : e.AddsOf c)
    {i : Nat} {c₁ c₂ : Ctx} {l : Nat} (hi : i < x.size) (hwi : x.event i = some (.lockWait c₁ l))
    (hwe : e = .lockWait c₂ l) : Hb (x.snoc c e) i x.size := by
  have T := snoc_kin hx hh ha
  have hhand : (x.snoc c e).handoff i x.size := by
    refine ⟨hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c₁, c₂, l, ?_, ?_⟩))))))⟩
    · exact T.old hi hwi
    · exact (snoc_last (c := c)).trans (congrArg some hwe)
  exact Hb.sw (Or.inr (Or.inl hhand))

/-- No event before the last start is without a crash between it and an event added at the end. -/
theorem snoc_crashBetween_before_base (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (ha : e.AddsOf c) (hb : x.Base k) (hk : k ≤ x.size)
    {i : Nat} (hi : i < k) (hne : x.event i ≠ some .crash) :
    (x.snoc c e).CrashBetween i x.size := by
  have T := snoc_kin hx hh ha
  have wz := T.wy
  rcases hb with hk0 | ⟨j0, hkj, hcrash⟩
  · subst hk0
    exact absurd hi (Nat.not_lt_zero _)
  · have hj0sz : j0 < x.size := by omega
    have hcrashY := T.old hj0sz hcrash
    have hne_j0 : i ≠ j0 := by
      intro heq
      subst heq
      exact hne hcrash
    have hi_lt : i < j0 := Nat.lt_of_le_of_ne (by omega) hne_j0
    exact ⟨j0, Or.inl hcrashY, wz.crashIn j0 i (Or.inl hcrashY) hi_lt,
      wz.crashOut j0 x.size (Or.inl hcrashY) ⟨e, snoc_last (c := c)⟩ hj0sz⟩

end Gabbro.Core.Axiomatic
