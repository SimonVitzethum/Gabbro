module

public import Core.Trusted.Proofs.AB.Several.Next.Base
public import Core.Trusted.Proofs.AB.Several.Next.Turns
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

/-- A lock that is free after `x` was released by the context that acquired it last, so each acquisition of it since the
    last start is ordered before an acquisition that comes next. -/
theorem acquires_before (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event) (hr : Runtime x)
    (hu : x.Up k x.size) (L : Locks x k x.size lk tk sv nx)
    (hl : ∀ i c l, k ≤ i → x.event i = some (.lockRelease c l) → ∃ a r, k ≤ a ∧ a < i ∧
      x.event a = some (.lockAcquire c l r) ∧ ∀ j, a < j → j < i → x.event j ≠ some (.lockRelease c l))
    {l r : Nat} (hq : lk l = none) {a : Nat} (ha : k ≤ a) {c' r' : Nat}
    (h : x.event a = some (.lockAcquire c' l r')) : ∃ t, x.event t = some (.lockRelease c' l) ∧ Hb x a t ∧
      Hb (x.snoc c (.lockAcquire c l r)) t x.size := by
  exact acquires_before_aux hx hh hr hu L hl hq ha h

theorem runtime_snoc (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event) (hr : Runtime x)
    (hs : ∀ i e, x.event i = some e → e.Shared) (hb : x.Base k) (hk : k ≤ x.size) (hu : x.Up k x.size)
    (L : Locks x k x.size lk tk sv nx)
    (hl : ∀ i c l, k ≤ i → x.event i = some (.lockRelease c l) → ∃ a r, k ≤ a ∧ a < i ∧
      x.event a = some (.lockAcquire c l r) ∧ ∀ j, a < j → j < i → x.event j ≠ some (.lockRelease c l))
    (ha : e.AddsOf c) (ht : x.Takes e) (hw : ∀ l, e = .lockWait c l → tk c l = none)
    (hq : ∀ l r, e = .lockAcquire c l r → lk l = none ∧ tk c l = some (sv l))
    (hj : ∀ c', e = .join c c' → ∃ i shp, x.event i = some (.endCtx c' shp) ∧
      ∀ j, i < j → j < x.size → ¬ (x.event j = some .crash ∨ x.event j = some .crashWarm)) :
    Runtime (x.snoc c e) := by
  classical
  have T := snoc_kin hx hh ha
  have wz := T.wy
  have shy := snoc_shared hx hh ha hs ht
  have accX : ∀ {i h ev a d}, x.event i = some (.access h ev a d) →
      ev.part = {} ∧ ev.base = none ∧ ev.order ≠ .sc ∧ ev.kind ≠ .rmw := shared_access hs
  have accY : ∀ {i h ev a d}, (x.snoc c e).event i = some (.access h ev a d) →
      ev.part = {} ∧ ev.base = none ∧ ev.order ≠ .sc ∧ ev.kind ≠ .rmw := shared_access shy
  have notScY : ∀ {i}, ¬ (x.snoc c e).IsSc i := by
    rintro i ⟨h, ev, a, d, hev, hord⟩
    exact (accY hev).2.2.1 hord
  have source : ∀ {j i h ev a d}, x.event j = some (.access h ev a d) → ev.rf = some i →
      (i < j ∧ ¬ Hb x j i) ∧ ((∃ h' e' a' d', x.event i = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧
        e'.loc = ev.loc ∧ e'.part.meets ev.part = true ∧
        (ev.kind = .read → ev.value = ev.part.keep e'.value)) ∨
        (x.Zeroes i ev.loc ∧ (ev.kind = .read → ev.value = 0))) := shared_reads_source hr hs
  have last : ∀ {h ev a d}, e = .access h ev a d → ∀ {w}, ev.rf = some w → ev.kind = .read ∧ w < x.size ∧
      (∀ k, w < k → k < x.size → ¬ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∧
      (∀ u, u < x.size → x.Updates u ev.loc → ¬ Hb x w u) ∧
      ((∃ h' e' a' d', x.event w = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = ev.loc ∧
        ev.value = e'.value) ∨ (x.Zeroes w ev.loc ∧ ev.value = 0)) := takes_read_source ht
  have poNew : ∀ {i d}, x.event i = some d → d.ctx = c → d.ofHw = false → Hb (x.snoc c e) i x.size :=
    fun hi hc ho => Hb.po (Or.inr ⟨rfl, _, hi, hc, ho⟩)
  have waitHb : ∀ {i c₁ c₂ l}, i < x.size → x.event i = some (.lockWait c₁ l) → e = .lockWait c₂ l →
      Hb (x.snoc c e) i x.size := snoc_hb_wait hx hh ha
  have crashNew : ∀ {i : Nat}, i < k → x.event i ≠ some .crash →
      (x.snoc c e).CrashBetween i x.size := snoc_crashBetween_before_base hx hh ha hb hk
  have newC : ∀ {a b s g o l kd p}, (x.snoc c e).Created a b s g o l kd p →
      a < x.size ∧ x.Created a b s g o l kd p :=
    fun h => ⟨T.cy _ _ _ _ _ _ _ _ h, T.symm.created (T.cy _ _ _ _ _ _ _ _ h) h⟩
  have frees : ∀ {f b g}, x.Frees f b g → (x.snoc c e).Frees f b g :=
    fun ⟨c0, h, d, s, h1, h2⟩ => ⟨c0, h, d, s, T.old (hx.lt h1) h1, h2⟩
  obtain ⟨S, hSir, hStr, -, -, -, -⟩ := hr.scOrder
  refine ⟨⟨fun a b s g o l kd p h => hr.disjoint.1 _ _ _ _ _ _ _ _ (newC h).2,
      fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 h1 h2 h3 h4 h5 => ?_⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ hne h1 h2 => ?_,
    fun j h ev a d i h1 h2 => ?_, fun j h ev a d w h1 h2 => ?_,
    fun i j c₁ c₂ l r₁ r₂ h1 => ?_,
    fun j h ev a d h1 h2 h3 u h4 hm h5 => ?_, fun k i hk hi hne => ?_,
    fun i j c₁ c₂ l h1 => ?_, fun w₁ w₂ a₂ c₁ c₂ l r₂ h1 => ?_,
    ⟨S, hSir, hStr, fun i j hi _ _ => (notScY hi).elim, fun i j hi _ _ => (notScY hi).elim,
      fun j h ev a d w v h1 h2 => ((accY h1).2.2.1 h2).elim,
      fun j h ev a d v h1 h2 => ((accY h1).2.2.1 h2).elim⟩,
    fun i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ h1 _ h3 => ((accY h1).2.2.2 h3).elim,
    fun j c₁ c₂ h1 => ?_, fun a c₁ l r h1 => ?_, fun w₁ w₂ c₁ l h1 => ?_,
    partsInLine_whole fun _ _ _ _ _ h => ⟨(accY h).1, (accY h).2.1⟩,
    T.leavesOne hr.leavesOne (fun k hk => ?_) fun k j e' l r p hk hj h1 h2 => ?_⟩
  · obtain ⟨h1sz, h1x⟩ := newC h1
    obtain ⟨h2sz, h2x⟩ := newC h2
    obtain ⟨h6, h7, h8⟩ := hr.disjoint.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1x h2x h3 h4 h5
    refine ⟨h6, h7, ?_⟩
    rcases h8 with ⟨f, h8, h9⟩ | ⟨f, h8, h9⟩ | h8 | h8
    · exact .inl ⟨f, frees h8, (T.hb _ _ h2sz).mpr h9⟩
    · exact .inr (.inl ⟨f, frees h8, (T.hb _ _ h1sz).mpr h9⟩)
    · exact .inr (.inr (.inl (T.crashBetween h2sz h8)))
    · exact .inr (.inr (.inr (T.crashBetween h1sz h8)))
  · have h1sz := (newC (.inl ⟨_, _, _, _, h1⟩)).1
    have h2sz := (newC (.inl ⟨_, _, _, _, h2⟩)).1
    exact hr.freshGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne (T.symm.old h1sz h1)
      (T.symm.old h2sz h2)
  · rcases snoc_cases hx h1 with ⟨hj, h1x⟩ | ⟨rfl, h0⟩
    · obtain ⟨⟨hilt, hinot⟩, hsrc⟩ := source h1x h2
      have hisz : i < x.size := Nat.lt_trans hilt hj
      rcases hsrc with ⟨h', e', a', d', h5, h6, h7, hm, h8⟩ | ⟨h5, h6⟩
      · exact .inl ⟨h', e', a', d', T.old hisz h5, h6, h7, hm, hilt,
          fun hb => hinot ((T.hb _ _ hisz).mp hb), h8⟩
      · exact .inr (.inl ⟨T.zeroes hisz h5, hilt, fun hb => hinot ((T.hb _ _ hisz).mp hb), h6⟩)
    · obtain ⟨-, hisz, -, -, h5⟩ := last h0.symm h2
      have hnot : ¬ Hb (x.snoc c e) x.size i :=
        fun hb => Nat.lt_asymm hisz (wz.hbForward _ _ hb)
      rcases h5 with ⟨h', e', a', d', h5, h6, h7, h8⟩ | ⟨h5, h6⟩
      · have hp := (ht _ _ _ _ h0.symm).1.2.1
        have hp' := (accX h5).1
        exact .inl ⟨h', e', a', d', T.old hisz h5, h6, h7, by rw [hp', hp]; rfl, hisz, hnot,
          fun _ => by rw [hp, Bytes.keep_whole]; exact h8⟩
      · exact .inr (.inl ⟨T.zeroes hisz h5, hisz, hnot, fun _ => h6⟩)
  · rcases snoc_cases hx h1 with ⟨hj, h1x⟩ | ⟨rfl, h0⟩
    · have hwlt := (source h1x h2).1.1
      have hwsz : w < x.size := Nat.lt_trans hwlt hj
      obtain ⟨h3, h4⟩ := hr.coherent _ _ _ _ _ _ h1x h2
      refine ⟨T.survivesAt hwsz hj h3, fun u h5 hm h6 h7 h8 => ?_⟩
      have hu := T.symm.ltl h7 hj
      exact h4 u (T.symm.updates hu h5) (fun _ _ _ _ h => hm _ _ _ _ (T.old hu h))
        ((T.hb _ _ hu).mp h6) ((T.hb _ _ hj).mp h7) (T.symm.surelyAt hj h8)
    · obtain ⟨-, hisz, hcrf, hnohb, -⟩ := last h0.symm h2
      refine ⟨fun k h5 h6 h7 => ?_, fun u h5 _ h6 h7 => ?_⟩
      · have hksz := wz.hbForward _ _ h7
        exact (hcrf k (wz.hbForward _ _ h6) hksz (T.symm.crash hksz h5)).elim
      · have hu := wz.hbForward _ _ h7
        exact (hnohb u hu (T.symm.updates hu h5) ((T.hb _ _ hu).mp h6)).elim
  · intro h2 hne
    rcases snoc_cases hx h1 with ⟨hisz, h1x⟩ | ⟨rfl, h1new⟩
    · rcases snoc_cases hx h2 with ⟨hjsz, h2x⟩ | ⟨rfl, h2new⟩
      · rcases hr.lockExclusive i j c₁ c₂ l r₁ r₂ h1x h2x hne with
          ⟨t, htrel, hb1, hb2⟩ | ⟨t, htrel, hb1, hb2⟩ | hcr | hcr
        · have htsz : t < x.size := Nat.lt_trans (hx.hbForward _ _ hb2) hjsz
          exact .inl ⟨t, T.old htsz htrel, (T.hb _ _ htsz).mpr hb1, (T.hb _ _ hjsz).mpr hb2⟩
        · have htsz : t < x.size := Nat.lt_trans (hx.hbForward _ _ hb2) hisz
          exact .inr (.inl ⟨t, T.old htsz htrel, (T.hb _ _ htsz).mpr hb1, (T.hb _ _ hisz).mpr hb2⟩)
        · exact .inr (.inr (.inl (T.crashBetween hjsz hcr)))
        · exact .inr (.inr (.inr (T.crashBetween hisz hcr)))
      · have hc₂ : c₂ = c := by
          have h1c : e.ctx = c := ha.ctx_eq.1
          rw [← h2new] at h1c
          exact h1c
        have hqeq : e = .lockAcquire c l r₂ := by rw [← h2new, hc₂]
        obtain ⟨hlkn, -⟩ := hq l r₂ hqeq
        by_cases hki : k ≤ i
        · have hAB : ∃ t, x.event t = some (.lockRelease c₁ l) ∧ Hb x i t ∧
              Hb (x.snoc c (.lockAcquire c l r₂)) t x.size :=
            acquires_before hx hh hr hu L hl hlkn hki h1x
          obtain ⟨t, htrel, hb1, hb2⟩ := hAB
          rw [← hqeq] at hb2
          have htsz := hx.lt htrel
          exact .inl ⟨t, T.old htsz htrel, (T.hb _ _ htsz).mpr hb1, hb2⟩
        · have hnecr : x.event i ≠ some .crash := fun hcr => by
            have he := Option.some.inj (h1x.symm.trans hcr)
            cases he
          exact .inr (.inr (.inl (crashNew (Nat.lt_of_not_le hki) hnecr)))
    · rcases snoc_cases hx h2 with ⟨hjsz, h2x⟩ | ⟨rfl, h2new⟩
      · have hc₁ : c₁ = c := by
          have h1c : e.ctx = c := ha.ctx_eq.1
          rw [← h1new] at h1c
          exact h1c
        have hqeq : e = .lockAcquire c l r₁ := by rw [← h1new, hc₁]
        obtain ⟨hlkn, -⟩ := hq l r₁ hqeq
        by_cases hkj : k ≤ j
        · have hAB : ∃ t, x.event t = some (.lockRelease c₂ l) ∧ Hb x j t ∧
              Hb (x.snoc c (.lockAcquire c l r₁)) t x.size :=
            acquires_before hx hh hr hu L hl hlkn hkj h2x
          obtain ⟨t, htrel, hb1, hb2⟩ := hAB
          rw [← hqeq] at hb2
          have htsz := hx.lt htrel
          exact .inr (.inl ⟨t, T.old htsz htrel, (T.hb _ _ htsz).mpr hb1, hb2⟩)
        · have hnecr : x.event j ≠ some .crash := fun hcr => by
            have he := Option.some.inj (h2x.symm.trans hcr)
            cases he
          exact .inr (.inr (.inr (crashNew (Nat.lt_of_not_le hkj) hnecr)))
      · exact (hne rfl).elim
  · rcases snoc_cases hx h1 with ⟨hj, h1x⟩ | ⟨rfl, h0⟩
    · have hu := T.symm.ltl h5 hj
      exact fun h8 => hr.fresh _ _ _ _ _ h1x h2 h3 u (T.symm.updates hu h4)
        (fun _ _ _ _ h => hm _ _ _ _ (T.old hu h)) ((T.hb _ _ hj).mp h5) (T.symm.surelyAt hj h8)
    · rcases (ht _ _ _ _ h0.symm).2 with ⟨h6, -⟩ | ⟨-, w, h6, -⟩
      · exact (h2 h6).elim
      · cases h3.symm.trans h6
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact .inl (wz.crashIn _ _ hk hlt)
    · exact .inr (wz.crashOut _ _ hk (Option.isSome_iff_exists.mp ((wz.domain i).mpr hi)) hgt)
  · intro h2 hne
    rcases snoc_cases hx h1 with ⟨hisz, h1x⟩ | ⟨rfl, h1new⟩
    · rcases snoc_cases hx h2 with ⟨hjsz, h2x⟩ | ⟨rfl, h2new⟩
      · rcases hr.waitsOrdered i j c₁ c₂ l h1x h2x hne with hb | hb
        · exact .inl ((T.hb _ _ hjsz).mpr hb)
        · exact .inr ((T.hb _ _ hisz).mpr hb)
      · exact .inl (waitHb hisz h1x h2new.symm)
    · rcases snoc_cases hx h2 with ⟨hjsz, h2x⟩ | ⟨rfl, h2new⟩
      · exact .inr (waitHb hjsz h2x h1new.symm)
      · exact (hne rfl).elim
  · intro hw2ev hne hb12 haev hb2a hnc
    by_cases ha2sz : a₂ < x.size
    · have hw2sz : w₂ < x.size := Nat.lt_trans (wz.hbForward _ _ hb2a) ha2sz
      have hw1sz : w₁ < x.size := Nat.lt_trans (wz.hbForward _ _ hb12) hw2sz
      obtain ⟨a₁, r₁, ha1ev, hb1, hb2⟩ := hr.lockFifo _ _ _ _ _ _ _
        (T.symm.old hw1sz h1) (T.symm.old hw2sz hw2ev) hne ((T.hb _ _ hw2sz).mp hb12)
        (T.symm.old ha2sz haev) ((T.hb _ _ ha2sz).mp hb2a)
        (fun hcr => hnc (T.crashBetween ha2sz hcr))
      have ha1sz : a₁ < x.size := Nat.lt_trans (hx.hbForward _ _ hb2) ha2sz
      exact ⟨a₁, r₁, T.old ha1sz ha1ev, (T.hb _ _ ha1sz).mpr hb1, (T.hb _ _ ha2sz).mpr hb2⟩
    · have ha2eq : a₂ = x.size := by
        have hlt : a₂ < x.size + 1 := wz.lt haev
        omega
      subst ha2eq
      have haneweq : .lockAcquire c₂ l r₂ = e := by
        have he := Option.some.inj (haev.symm.trans (snoc_last (c := c)))
        exact he
      have hc₂ : c₂ = c := by
        have h1c : e.ctx = c := ha.ctx_eq.1
        rw [← haneweq] at h1c
        exact h1c
      have hqeq : e = .lockAcquire c l r₂ := by rw [← haneweq, hc₂]
      obtain ⟨hlkn, htk⟩ := hq l r₂ hqeq
      have hw2sz : w₂ < x.size := wz.hbForward _ _ hb2a
      have hw1sz : w₁ < x.size := Nat.lt_trans (wz.hbForward _ _ hb12) hw2sz
      have hw1x := T.symm.old hw1sz h1
      have hw2x := T.symm.old hw2sz hw2ev
      rw [hc₂] at hw2x
      have hw1k : k ≤ w₁ := by
        apply Nat.le_of_not_lt
        intro hlt
        have hnecr : x.event w₁ ≠ some .crash := fun hcr => by
          have he := Option.some.inj (hw1x.symm.trans hcr)
          cases he
        exact hnc (crashNew hlt hnecr)
      obtain ⟨⟨ws, hws⟩, -, -⟩ := L.ticket c l (sv l) htk
      have hw2le : w₂ ≤ ws := by
        apply Nat.le_of_not_lt
        intro hlt
        exact (hws.2.2 w₂ hlt hw2sz).1 hw2x
      have hw1ltws : w₁ < ws := Nat.lt_of_lt_of_le (wz.hbForward _ _ hb12) hw2le
      by_contra hcon
      have hnoacq : ∀ a₁ r₁, x.event a₁ = some (.lockAcquire c₁ l r₁) → ¬ Hb x w₁ a₁ := by
        intro a₁ r₁ ha1ev hb1x
        have ha1sz := hx.lt ha1ev
        have ha1k : k ≤ a₁ := Nat.le_trans hw1k (Nat.le_of_lt (hx.hbForward _ _ hb1x))
        have hAB : ∃ t, x.event t = some (.lockRelease c₁ l) ∧ Hb x a₁ t ∧
            Hb (x.snoc c (.lockAcquire c l r₂)) t x.size :=
          acquires_before hx hh hr hu L hl hlkn ha1k ha1ev
        obtain ⟨t, htrel, hbt, hbtY⟩ := hAB
        rw [← hqeq] at hbtY
        have htsz := hx.lt htrel
        exact hcon ⟨a₁, r₁, T.old ha1sz ha1ev, (T.hb _ _ ha1sz).mpr hb1x,
          Hb.trans ((T.hb _ _ htsz).mpr hbt) hbtY⟩
      have hwaits1 : x.Waits k c₁ l w₁ x.size := by
        refine ⟨⟨hw1k, hw1sz⟩, hw1x, fun i hi1 hi2 => ⟨fun hwi => ?_, fun r hai => ?_⟩⟩
        · have hbwi : Hb x w₁ i := hx.hbSame hw1x hwi rfl rfl rfl hi1
          rcases hr.waitOnce w₁ i c₁ l hw1x hwi hbwi with hcr | ⟨a₁, r₁, ha1ev, hb1, -⟩
          · exact hu.none hx hw1k (Nat.le_of_lt hi2) hcr
          · exact hnoacq a₁ r₁ ha1ev hb1
        · exact hnoacq i r hai (hx.hbSame hw1x hai rfl rfl rfl hi1)
      obtain ⟨t₁, ht₁⟩ := L.waits c₁ l w₁ hwaits1
      have hord : t₁ < sv l := L.order c₁ c l t₁ (sv l) w₁ ws ht₁ htk hwaits1 hws hw1ltws
      have hle : sv l ≤ t₁ := (L.ticket c₁ l t₁ ht₁).2.1
      omega
  · rcases snoc_cases hx h1 with ⟨hjsz, h1x⟩ | ⟨rfl, hnew⟩
    · obtain ⟨i₁, shp, hev, hlt, hcr⟩ := hr.joinEnded _ _ _ h1x
      have hisz : i₁ < x.size := Nat.lt_trans hlt hjsz
      refine ⟨i₁, shp, ?_, hlt, fun k hk1 hk2 => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · rcases hev with hev | ⟨c0, hs, shp2, hev⟩
        · exact .inl (T.old hisz hev)
        · exact .inr ⟨c0, hs, shp2, T.old hisz hev⟩
      · exact (hcr k hk1 hk2).1 ((snoc_event (c := c) (Nat.lt_trans hk2 hjsz)).symm.trans hk)
      · exact (hcr k hk1 hk2).2 ((snoc_event (c := c) (Nat.lt_trans hk2 hjsz)).symm.trans hk)
    · have hc₁ : c₁ = c := by
        have h1c : e.ctx = c := ha.ctx_eq.1
        rw [← hnew] at h1c
        exact h1c
      have hjeq : e = .join c c₂ := by rw [← hnew, hc₁]
      obtain ⟨i₁, shp, hev, hcr⟩ := hj c₂ hjeq
      have hisz := hx.lt hev
      refine ⟨i₁, shp, .inl (T.old hisz hev), hisz, fun k hk1 hk2 => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · exact hcr k hk1 hk2 (Or.inl ((snoc_event (c := c) hk2).symm.trans hk))
      · exact hcr k hk1 hk2 (Or.inr ((snoc_event (c := c) hk2).symm.trans hk))
  · rcases snoc_cases hx h1 with ⟨hasz, h1x⟩ | ⟨rfl, hnew⟩
    · obtain ⟨w, hwev, hb1, hb2, hb3⟩ := hr.waitBeforeAcquire _ _ _ _ h1x
      have hwsz : w < x.size := Nat.lt_trans (hx.hbForward _ _ hb1) hasz
      refine ⟨w, T.old hwsz hwev, (T.hb _ _ hasz).mpr hb1,
        fun hcr => hb2 (T.symm.crashBetween hasz hcr), fun k r' hkev hbwk hbka => ?_⟩
      have hksz : k < x.size := Nat.lt_trans (wz.hbForward _ _ hbka) hasz
      exact hb3 k r' (T.symm.old hksz hkev) ((T.hb _ _ hksz).mp hbwk) ((T.hb _ _ hasz).mp hbka)
    · have hc₁ : c₁ = c := by
        have h1c : e.ctx = c := ha.ctx_eq.1
        rw [← hnew] at h1c
        exact h1c
      have hqeq : e = .lockAcquire c l r := by rw [← hnew, hc₁]
      obtain ⟨-, htk⟩ := hq l r hqeq
      obtain ⟨⟨ws, hws⟩, -, -⟩ := L.ticket c l (sv l) htk
      have hwssz := hws.1.2
      have hwsev := hws.2.1
      have hwsev1 : x.event ws = some (.lockWait c₁ l) := by
        rw [hc₁]
        exact hwsev
      refine ⟨ws, T.old hwssz hwsev1, poNew hwsev rfl rfl, ?_, ?_⟩
      · intro hcr
        obtain ⟨kc, hkev, hb1, hb2⟩ := hcr
        have hkcs : kc < x.size := wz.hbForward _ _ hb2
        have hkcx := T.symm.crash hkcs hkev
        have hkw : k ≤ kc := Nat.le_trans hws.1.1 (Nat.le_of_lt (wz.hbForward _ _ hb1))
        exact hu kc hkw hkcs hkcx
      · intro k r' hkev hbwk hbka
        have hksz : k < x.size := wz.hbForward _ _ hbka
        have hkevx : x.event k = some (.lockAcquire c l r') := by
          have h1 := T.symm.old hksz hkev
          rw [hc₁] at h1
          exact h1
        have hbwkx : Hb x ws k := (T.hb _ _ hksz).mp hbwk
        exact (hws.2.2 k (hx.hbForward _ _ hbwkx) hksz).2 r' hkevx
  · intro hw2ev hb12
    rcases snoc_cases hx hw2ev with ⟨hw2sz, hw2x⟩ | ⟨rfl, hnew⟩
    · have hw1sz : w₁ < x.size := Nat.lt_trans (wz.hbForward _ _ hb12) hw2sz
      have hw1x := T.symm.old hw1sz h1
      rcases hr.waitOnce w₁ w₂ c₁ l hw1x hw2x ((T.hb _ _ hw2sz).mp hb12) with
        hcr | ⟨a₁, r₁, haev, hb1, hb2⟩
      · exact .inl (T.crashBetween hw2sz hcr)
      · have ha1sz : a₁ < x.size := Nat.lt_trans (hx.hbForward _ _ hb2) hw2sz
        exact .inr ⟨a₁, r₁, T.old ha1sz haev, (T.hb _ _ ha1sz).mpr hb1, (T.hb _ _ hw2sz).mpr hb2⟩
    · have hc₁ : c₁ = c := by
        have h1c : e.ctx = c := ha.ctx_eq.1
        rw [← hnew] at h1c
        exact h1c
      have hqeq : e = .lockWait c l := by rw [← hnew, hc₁]
      have hw1sz : w₁ < x.size := wz.hbForward _ _ hb12
      have hw1x := T.symm.old hw1sz h1
      rw [hc₁] at hw1x
      have htkn : tk c l = none := hw l hqeq
      by_cases hw1k : k ≤ w₁
      · by_cases hacq : ∃ a r, w₁ < a ∧ a < x.size ∧ x.event a = some (.lockAcquire c l r)
        · obtain ⟨a₁, r₁, hw1a, ha1sz, haev⟩ := hacq
          have haev1 : x.event a₁ = some (.lockAcquire c₁ l r₁) := by
            rw [hc₁]
            exact haev
          exact .inr ⟨a₁, r₁, T.old ha1sz haev1,
            (T.hb _ _ ha1sz).mpr (hx.hbSame hw1x haev rfl rfl rfl hw1a), poNew haev rfl rfl⟩
        · exfalso
          have hnoacq : ∀ a r, w₁ < a → a < x.size → x.event a ≠ some (.lockAcquire c l r) :=
            fun a r h1 h2 h3 => hacq ⟨a, r, h1, h2, h3⟩
          by_cases hwait2 : ∃ i, w₁ < i ∧ i < x.size ∧ x.event i = some (.lockWait c l)
          · obtain ⟨i0, hi01, hi02, hi03⟩ := hwait2
            obtain ⟨m, hmsz, ⟨hw1m, hmev⟩, hmmax⟩ :=
              nat_exists_last_lt (p := fun i => w₁ < i ∧ x.event i = some (.lockWait c l)) x.size
                ⟨i0, hi02, hi01, hi03⟩
            have hwaitsm : x.Waits k c l m x.size :=
              ⟨⟨Nat.le_trans hw1k (Nat.le_of_lt hw1m), hmsz⟩, hmev, fun i hi1 hi2 =>
                ⟨fun hwi => absurd (hmmax i hi2 ⟨Nat.lt_trans hw1m hi1, hwi⟩) (Nat.not_le.mpr hi1),
                  fun r hai => hnoacq i r (Nat.lt_trans hw1m hi1) hi2 hai⟩⟩
            obtain ⟨t₁, ht₁⟩ := L.waits c l m hwaitsm
            rw [htkn] at ht₁
            cases ht₁
          · have hwaits1 : x.Waits k c l w₁ x.size :=
              ⟨⟨hw1k, hw1sz⟩, hw1x, fun i hi1 hi2 =>
                ⟨fun hwi => hwait2 ⟨i, hi1, hi2, hwi⟩, fun r hai => hnoacq i r hi1 hi2 hai⟩⟩
            obtain ⟨t₁, ht₁⟩ := L.waits c l w₁ hwaits1
            rw [htkn] at ht₁
            cases ht₁
      · have hnecr : x.event w₁ ≠ some .crash := fun hcr => by
          have he := Option.some.inj (hw1x.symm.trans hcr)
          cases he
        exact .inl (crashNew (Nat.lt_of_not_le hw1k) hnecr)
  · rcases hk with hk | hk <;> rcases snoc_cases hx hk with ⟨h3, -⟩ | ⟨-, h3⟩
    · exact h3
    · rw [← h3] at ha; exact ha.elim
    · exact h3
    · rw [← h3] at ha; exact ha.elim
  · rcases snoc_cases hx h1 with ⟨h3, -⟩ | ⟨rfl, h3⟩
    · exact absurd h3 (Nat.not_lt.mpr hj)
    · cases e' with
      | access h ev a d =>
        obtain ⟨-, ⟨rfl, -, h4⟩ | ⟨rfl, -, h4⟩⟩ := h2
        · rcases (ht _ _ _ _ h3.symm).2 with ⟨h5, h6⟩ | ⟨-, w, h6, -⟩
          · exact absurd h6 (h4 h5)
          · obtain ⟨-, h7, h8, -⟩ := last h3.symm h6
            refine ⟨w, h6, fun h9 => ?_⟩
            have h9 := wz.hbForward _ _ h9
            have hks : k < x.size := by
              rcases hk with hk | hk <;> rcases snoc_cases hx hk with ⟨h10, -⟩ | ⟨-, h10⟩
              · exact h10
              · exact absurd (h10.trans h3.symm) nofun
              · exact h10
              · exact absurd (h10.trans h3.symm) nofun
            exact h8 k h9 hks (T.symm.crash hks hk)
        · exact absurd (accY h1).2.1 (h4 (.inr (accY h1).1))
      | ctEq => exact (shy _ _ h1).elim
      | crypto => exact (shy _ _ h1).elim
      | _ => exact h2.elim

theorem multiCopy_snoc {outside : Ctx → Bool} (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (hs : ∀ i e, x.event i = some e → e.Shared) (ha : e.AddsOf c) (ht : x.Takes e) (ho : outside c = false)
    (h : x.MultiCopyAtomic outside) : (x.snoc c e).MultiCopyAtomic outside := by
  exact multiCopy_snoc_aux hx hh hs ha ht ho h

end Gabbro.Core.Axiomatic
