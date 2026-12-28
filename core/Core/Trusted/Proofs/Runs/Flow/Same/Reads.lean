module

public import Core.Trusted.Proofs.Runs.Flow.Same.Last

/-
  Which updates of a word may still hold at the last event is the same in two executions that are the same below it, if
  the event creates no cell; so how many of them lie after the one a read names tells which one it names
  (`Near.reads`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- `x` and `y` are executions that are the same below `n`, and neither creates a cell from there on. -/
structure Kin (x y : Execution) (n : Nat) : Prop extends Below x y n where
  wx : x.WellFormed
  wy : y.WellFormed
  cx : ∀ k b s g o l kd p, x.Created k b s g o l kd p → k < n
  cy : ∀ k b s g o l kd p, y.Created k b s g o l kd p → k < n

/-- `x` and `y` are the same below their last event `n`, which creates no cell in either. -/
structure Near (x y : Execution) (n : Nat) : Prop extends Kin x y n where
  ex : ∃ e, x.event n = some e
  ey : ∃ e, y.event n = some e

namespace Kin

variable {x y : Execution} {n : Nat}

theorem symm (N : Kin x y n) : Kin y x n :=
  { N.toBelow.symm with wx := N.wy, wy := N.wx, cx := N.cy, cy := N.cx }

variable (N : Kin x y n)
include N

theorem covers {h : Handle} {l : Nat} (H : x.Covers h l) : y.Covers h l := by
  obtain ⟨k, s, o, lb, kd, p, h1, h2⟩ := H
  exact ⟨k, s, o, lb, kd, p, N.created (N.cx _ _ _ _ _ _ _ _ h1) h1, h2⟩

theorem keepsAt {u : Nat} (hu : u < n) (H : x.KeepsAt u) : y.KeepsAt u := by
  obtain ⟨c, b, m, g, o, l, k, p, d, ly, shp, h1, h2, h3⟩ := H
  refine ⟨c, b, m, g, o, l, k, p, d, ly, shp, N.durRegion.trans h1, by rw [N.event u hu]; exact h2,
    fun a c' s' g' o' l' k' p' d' y' q' ha h4 h5 => ?_⟩
  rw [N.event a (Nat.lt_trans ha hu)] at h4
  refine h3 a c' s' g' o' l' k' p' d' y' q' ha h4 fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h6 h7 => ?_
  rw [← N.event a' (Nat.lt_trans h7 hu)]
  exact h5 a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h6 h7

theorem writesAt {u l : Nat} (hu : u < n) (H : x.WritesAt u l) : y.WritesAt u l := by
  have hb : ∀ k, k < u → y.event k = x.event k := fun k hk => N.event k (Nat.lt_trans hk hu)
  unfold Execution.WritesAt at H ⊢
  rw [N.event u hu]
  rcases H with H | ⟨l', w, h, e, h1, h2, h3⟩ | ⟨h, e, v, w, h1, h2, h3⟩ | H
  · exact Or.inl H
  · exact Or.inr (Or.inl ⟨l', w, h, e, h1, h2, newest_below hb h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, e, v, w, h1, h2, pending_below hb h3⟩))
  · exact Or.inr (Or.inr (Or.inr H))

theorem zeroes {u l : Nat} (hu : u < n) (H : x.Zeroes u l) : y.Zeroes u l := by
  unfold Execution.Zeroes at H ⊢
  rw [N.event u hu]
  rcases H with ⟨c, b, s, g, o, lb, k, p, d, ly, shp, h1, h2, h3, h4⟩ | ⟨c, h, h1, h2⟩
  · exact Or.inl ⟨c, b, s, g, o, lb, k, p, d, ly, shp, h1, h2, h3, fun h => h4 (N.symm.keepsAt hu h)⟩
  · exact Or.inr ⟨c, h, h1, N.covers h2⟩

theorem freshAt {u l : Nat} (hu : u < n) (H : x.FreshAt u l) : y.FreshAt u l := by
  unfold Execution.FreshAt at H ⊢
  rw [N.event u hu]
  obtain ⟨c, b, s, g, o, lb, k, p, d, ly, shp, ct, h1, h2, h3, h4⟩ := H
  exact ⟨c, b, s, g, o, lb, k, p, d, ly, shp, ct, h1, h2, h3, fun h => h4 (N.symm.keepsAt hu h)⟩

theorem resetsAt {u l : Nat} (hu : u < n) (H : x.ResetsAt u l) : y.ResetsAt u l := by
  unfold Execution.ResetsAt at H ⊢
  rw [N.event u hu]
  obtain ⟨d, a, c, b, s, g, o, lb, k, p, h1, h2, h3, h4, h5, h6, h7⟩ := H
  refine ⟨d, a, c, b, s, g, o, lb, k, p, h1, h2, h3, h4, by rw [N.event a (Nat.lt_trans h6 hu)]; exact h5, h6,
    fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h8 h9 => ?_⟩
  rw [N.event a' (Nat.lt_trans h9 hu)]
  exact h7 a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h8 h9

theorem updates {u l : Nat} (hu : u < n) (H : x.Updates u l) : y.Updates u l := by
  rcases H with H | H | H | H | ⟨v, H⟩
  · exact Or.inl (N.writesAt hu H)
  · exact Or.inr (Or.inl (N.zeroes hu H))
  · exact Or.inr (Or.inr (Or.inl (N.freshAt hu H)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (N.resetsAt hu H))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, (N.event u hu).trans H⟩)))

theorem persists {p l : Nat} (hp : p < n) (H : x.Persists p l) : y.Persists p l := by
  unfold Execution.Persists at H ⊢
  rw [N.event p hp]
  exact H.imp_left fun ⟨c, h, h1, h2⟩ => ⟨c, h, h1, N.covers h2⟩

theorem noCrashBetween {u p : Nat} (hp : p < n) (H : x.NoCrashBetween u p) : y.NoCrashBetween u p := by
  intro k h1 h2 h3
  have hk := Nat.lt_trans (N.wy.hbForward _ _ h3) hp
  exact H k (N.symm.crash hk h1) ((N.hb _ _ hk).mp h2) ((N.hb _ _ hp).mp h3)

theorem mayPersist {u l k : Nat} (hu : u < n) (hk : k < n) (h : x.MayPersist u l k) : y.MayPersist u l k := by
  unfold Execution.MayPersist at h ⊢
  rw [N.event u hu]
  rcases h with h | h | h | ⟨v, h⟩ | ⟨p, h4, h5, h6, h7, h8⟩ | ⟨h4, h5⟩ | ⟨p, h4, h5, h6, h7⟩ | h
  · exact Or.inl (N.zeroes hu h)
  · exact Or.inr (Or.inl (N.freshAt hu h))
  · exact Or.inr (Or.inr (Or.inl (N.resetsAt hu h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, (N.event u hu).trans h⟩)))
  · have hp := Nat.lt_trans (N.wx.hbForward _ _ h6) hk
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, N.persists hp h4, fun h => h5 ((N.hb _ _ hu).mp h),
      (N.hb _ _ hk).mpr h6, N.noCrashBetween hp h7, h8⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨N.writesAt hu h4, N.noCrashBetween hk h5⟩)))))
  · have hp := Nat.lt_trans (N.wx.hbForward _ _ h6) hk
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, N.persists hp h4, (N.hb _ _ hp).mpr h5,
      (N.hb _ _ hk).mpr h6, N.noCrashBetween hp h7⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem mustPersist {u l k : Nat} (hk : k < n) (h : x.MustPersist u l k) : y.MustPersist u l k := by
  obtain ⟨p, c, h1, h2, h3, h4, h5, h6⟩ := h
  have hp := Nat.lt_trans (N.wx.hbForward _ _ h5) hk
  exact ⟨p, c, h1, (N.event p hp).trans h2, N.covers h3, (N.hb _ _ hp).mpr h4, (N.hb _ _ hk).mpr h5,
    N.noCrashBetween hp h6⟩

/-- What an update keeps up to an event before `n` is the same in both. -/
theorem survivesAt {u l j : Nat} (hu : u < n) (hj : j < n) (H : x.Survives u l j) : y.Survives u l j :=
  fun k h1 h2 h3 =>
    have hk := Nat.lt_trans (N.wy.hbForward _ _ h3) hj
    N.mayPersist hu hk (H k (N.symm.crash hk h1) ((N.hb _ _ hk).mp h2) ((N.hb _ _ hj).mp h3))

/-- What a crash before `n` may leave is the same in both. -/
theorem durableImage {k : Nat} (hk : k < n) {img : Nat → Nat} (h : x.DurableImage k img true) :
    y.DurableImage k img true := by
  intro l
  have back {u : Nat} (h1 : y.Updates u l) (h2 : Hb y u k) (h3 : y.MustPersist u l k) :
      x.Updates u l ∧ Hb x u k ∧ x.MustPersist u l k :=
    ⟨N.symm.updates (Nat.lt_trans (N.wy.hbForward _ _ h2) hk) h1, (N.hb _ _ hk).mp h2, N.symm.mustPersist hk h3⟩
  rcases h l with ⟨u, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · have hu := Nat.lt_trans (N.wx.hbForward _ _ h3) hk
    refine .inl ⟨u, N.updates hu h1, N.updateValue hu h2, (N.hb _ _ hk).mpr h3, N.mayPersist hu hk h4,
      fun u' h6 h7 h8 h9 => ?_⟩
    obtain ⟨h10, h11, h12⟩ := back h6 h8 h9
    exact h5 u' h10 ((N.hb _ _ (Nat.lt_trans (N.wy.hbForward _ _ h8) hk)).mp h7) h11 h12
  · refine .inr ⟨h1.trans (N.seedVal l).symm, fun u h6 h8 h9 => ?_⟩
    obtain ⟨h10, h11, h12⟩ := back h6 h8 h9
    exact h2 u h10 h11 h12

/-- One memory after each crash, when the events from `n` on are no crash and take nothing from before one. -/
theorem leavesOne (h : x.LeavesOne) (hc : ∀ k, (y.event k = some .crash ∨ y.event k = some .crashWarm) → k < n)
    (hn : ∀ k j e l r p, (y.event k = some .crash ∨ y.event k = some .crashWarm) → n ≤ j → y.event j = some e →
      e.Takes l r p → ∃ w, r = some w ∧ ¬ Hb y w k) : y.LeavesOne := by
  intro k hk
  have hkn := hc k hk
  obtain ⟨img, h1, h2⟩ := h k (N.symm.crash hkn hk)
  refine ⟨img, N.durableImage hkn h1, fun j e l r p hj ht hkj hr => ?_⟩
  rcases Nat.lt_or_ge j n with hjn | hjn
  · obtain ⟨v, h3, h4⟩ := h2 j e l r p ((N.event j hjn).symm.trans hj) ht ((N.hb _ _ hjn).mp hkj)
      fun w hw => (N.hb _ _ hkn).mp (hr w hw)
    refine ⟨v, ?_, h4⟩
    cases r with
    | none => exact h3.trans (N.seedVal l).symm
    | some w => exact N.updateValue (Nat.lt_trans (N.wy.hbForward _ _ (hr w rfl)) hkn) h3
  · obtain ⟨w, h3, h4⟩ := hn k j e l r p hk hjn hj ht
    exact (h4 (hr w h3)).elim

theorem surelyAt {u l j : Nat} (hj : j < n) (H : x.SurelySurvives u l j) : y.SurelySurvives u l j :=
  fun k h1 h2 h3 =>
    have hk := Nat.lt_trans (N.wy.hbForward _ _ h3) hj
    N.mustPersist hk (H k (N.symm.crash hk h1) ((N.hb _ _ hk).mp h2) ((N.hb _ _ hj).mp h3))

end Kin

namespace Near

variable {x y : Execution} {n : Nat}

theorem symm (N : Near x y n) : Near y x n :=
  { N.toKin.symm with ex := N.ey, ey := N.ex }

variable (N : Near x y n)
include N

theorem survives {u l : Nat} (hu : u < n) (H : x.Survives u l n) : y.Survives u l n := by
  intro k h1 h2 h3
  have hk := N.wy.hbForward _ _ h3
  have h1' := N.toKin.symm.crash hk h1
  exact N.mayPersist hu hk (H k h1' ((N.hb _ _ hk).mp h2) (N.wx.crashOut _ _ h1' N.ex hk))

/-- An update may still hold at the last event in one iff in the other. -/
theorem holds {u l : Nat} {p : Bytes} (hu : u < n) : (y.Updates u l ∧ (p = {} ∨ y.Meets u p) ∧ y.Survives u l n) ↔
    (x.Updates u l ∧ (p = {} ∨ x.Meets u p) ∧ x.Survives u l n) := by
  have hm : y.Meets u p ↔ x.Meets u p := by unfold Execution.Meets; rw [N.event u hu]
  rw [hm]
  exact ⟨fun h => ⟨N.toKin.symm.updates hu h.1, h.2.1, N.symm.survives hu h.2.2⟩,
    fun h => ⟨N.updates hu h.1, h.2.1, N.survives hu h.2.2⟩⟩

end Near

/-- A list has no more elements with a property than with a weaker one, and fewer if one has the weaker one only. -/
theorem filter_length {p q : Nat → Bool} {l : List Nat} (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length ∧
      ((∃ a ∈ l, q a = true ∧ p a = false) → (l.filter p).length < (l.filter q).length) := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, fun ⟨a, ha, _⟩ => (List.not_mem_nil ha).elim⟩
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hb := h b List.mem_cons_self
    cases hp : p b with
    | true =>
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (hb hp), List.length_cons, List.length_cons]
      refine ⟨Nat.succ_le_succ h1, fun ⟨a, ha, h3, h4⟩ => Nat.succ_lt_succ (h2 ⟨a, ?_, h3, h4⟩)⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · cases hp.symm.trans h4
      · exact ha
    | false =>
      have hp' : ¬ p b = true := by rw [hp]; exact nofun
      rw [List.filter_cons_of_neg hp']
      cases hq : q b with
      | true =>
        rw [List.filter_cons_of_pos hq, List.length_cons]
        exact ⟨Nat.le_succ_of_le h1, fun _ => Nat.lt_succ_of_le h1⟩
      | false =>
        have hq' : ¬ q b = true := by rw [hq]; exact nofun
        rw [List.filter_cons_of_neg hq']
        refine ⟨h1, fun ⟨a, ha, h3, h4⟩ => h2 ⟨a, ?_, h3, h4⟩⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · cases hq.symm.trans h3
        · exact ha

/-- How many of the updates that hold lie after the one read from tells which one that is. -/
theorem source_unique {P : Nat → Prop} {n : Nat} {a b : Option Nat} {f g : Nat → Bool}
    (hf : ∀ u, u < n → (f u = true ↔ P u ∧ ∀ w, a = some w → w < u))
    (hg : ∀ u, u < n → (g u = true ↔ P u ∧ ∀ w, b = some w → w < u)) (ha : ∀ w, a = some w → w < n ∧ P w)
    (hb : ∀ w, b = some w → w < n ∧ P w)
    (h : ((List.range n).filter f).length = ((List.range n).filter g).length) : a = b := by
  have key : ∀ {a b : Option Nat} {f g : Nat → Bool} {w : Nat},
      (∀ u, u < n → (f u = true ↔ P u ∧ ∀ w, a = some w → w < u)) →
      (∀ u, u < n → (g u = true ↔ P u ∧ ∀ w, b = some w → w < u)) → (∀ w, b = some w → w < n ∧ P w) →
      b = some w → (∀ v, a = some v → v < w) →
      ((List.range n).filter g).length < ((List.range n).filter f).length := by
    intro a b f g w hf hg hb hw hv
    have hwn := (hb w hw).1
    refine (filter_length fun u hu hgu => ?_).2 ⟨w, List.mem_range.mpr hwn, (hf w hwn).mpr ⟨(hb w hw).2, hv⟩, ?_⟩
    · have hu := List.mem_range.mp hu
      have h1 := (hg u hu).mp hgu
      exact (hf u hu).mpr ⟨h1.1, fun v hv' => Nat.lt_trans (hv v hv') (h1.2 w hw)⟩
    · exact Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl _ (((hg w hwn).mp h).2 w hw)
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some w => exact absurd h.symm (Nat.ne_of_lt (key hf hg hb rfl fun v hv => nomatch hv))
  | some v =>
    cases b with
    | none => exact absurd h (Nat.ne_of_lt (key hg hf ha rfl fun v hv => nomatch hv))
    | some w =>
      rcases Nat.lt_trichotomy v w with h1 | rfl | h1
      · exact absurd h.symm (Nat.ne_of_lt (key hf hg hb rfl fun u hu => by cases hu; exact h1))
      · rfl
      · exact absurd h (Nat.ne_of_lt (key hg hf ha rfl fun u hu => by cases hu; exact h1))

/-- What the event reads for the program are updates before it that may still hold there. -/
def Execution.ReadsReal (x : Execution) (i : Nat) (e : Ev) : Prop :=
  ∀ p ∈ e.reads, ∀ w, p.2 = some w →
    w < i ∧ x.Updates w p.1.1 ∧ (p.1.2 = {} ∨ x.Meets w p.1.2) ∧ x.Survives w p.1.1 i

open Classical in
/-- How stale the reads of an event of the program are, word by word. -/
theorem staleB_reads {decl : Decl} {x : Execution} {n : Nat} (hs : x.size = n + 1) {e : Ev}
    (ho : decl.outside e.ctx = false) : staleB decl x e = e.reads.map fun p => (p.1, ((List.range n).filter fun u =>
      decide ((x.Updates u p.1.1 ∧ (p.1.2 = {} ∨ x.Meets u p.1.2) ∧ x.Survives u p.1.1 n) ∧ ∀ w, p.2 = some w → w <
          u)).length) := by
  have hn : x.size - 1 = n := by rw [hs]; rfl
  cases e with
  | access h e a d =>
    unfold staleB Ev.reads
    rw [hn]
    dsimp only
    rw [if_neg (Bool.eq_false_iff.mp (show decl.outside e.ctx = false from ho)), List.map_append]
    refine congrArg₂ _ ?_ ?_ <;> split <;> rfl
  | ctEq =>
    unfold staleB Ev.reads
    rw [hn]
    rfl
  | crypto c key nonce purpose auth d nf =>
    cases nonce with
    | none => rfl
    | some p =>
      unfold staleB Ev.reads
      rw [hn]
      rfl
  | _ => rfl

/-- What is decided holds, whichever way it is decided. -/
theorem decided {p : Prop} (i : Decidable p) : @decide p i = true ↔ p := decide_eq_true_iff

/-- Where the reads of the last events are equally stale, each word they both read is read from one update. -/
theorem Near.reads {x y : Execution} {n : Nat} (N : Near x y n) {decl : Decl} {e e' : Ev} (hs : x.size = n + 1)
    (hs' : y.size = n + 1) (ho : decl.outside e.ctx = false) (ho' : decl.outside e'.ctx = false)
    (hr : x.ReadsReal n e) (hr' : y.ReadsReal n e')
    (h : ∀ (i : Nat) (p q : (Nat × Bytes) × Nat), (staleB decl x e)[i]? = some p → (staleB decl y e')[i]? = some q →
        p.1 = q.1 →
      p.2 = q.2) (j : Nat) (p q : (Nat × Bytes) × Option Nat) (hp : e.reads[j]? = some p) (hq : e'.reads[j]? = some q)
    (hpq : p.1 = q.1) : p.2 = q.2 := by
  classical
  have h1 := h j _ _ (by rw [staleB_reads hs ho, List.getElem?_map, hp]; rfl)
    (by rw [staleB_reads hs' ho', List.getElem?_map, hq]; rfl) hpq
  dsimp only at h1
  refine source_unique (P := fun u => x.Updates u p.1.1 ∧ (p.1.2 = {} ∨ x.Meets u p.1.2) ∧ x.Survives u p.1.1 n) ?_ ?_
      (hr p (List.mem_of_getElem? hp))
    (fun w hw => ?_) h1
  · exact fun u _ => decided _
  · intro u hu
    refine (decided _).trans ?_
    rw [← hpq]
    exact and_congr_left fun _ => N.holds hu
  · obtain ⟨h2, h3⟩ := hr' q (List.mem_of_getElem? hq) w hw
    rw [hpq]
    exact ⟨h2, (N.holds h2).mp h3⟩

end Gabbro.Core.Axiomatic
