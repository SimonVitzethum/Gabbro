import Frame
/-!
# Every declaration of a file has one place in the order

Whatever the search finds, the order holds each declaration of the file once and nothing else.
-/
open Gab' Spec

/-- The values at the places `i ..< j`. -/
def part (l : List Int) (i j : Int) : List Int := (List.range (j - i).toNat).map fun n : Nat => l[i + (n : Int)]!

theorem set_same (l : List Int) {i : Int} (v : Int) (h0 : 0 ≤ i) (h : i < l.len) : (Gab'.set l i v)[i]! = v := by
  have h1 : i.toNat < l.length := by unfold List.len at h; omega
  rw [get_eq _ h0]
  unfold Gab'.set
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h1]; rfl

theorem set_other {α : Type} [Inhabited α] (l : List α) {i j : Int} (v : α) (h0 : 0 ≤ i) (h1 : 0 ≤ j) (h : i ≠ j) :
    (Gab'.set l i v)[j]! = l[j]! := by
  rw [get_eq _ h1, get_eq _ h1]
  unfold Gab'.set
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]

theorem part_none (l : List Int) (i : Int) : part l i i = [] := by
  unfold part; rw [show (i - i).toNat = 0 by omega]; rfl

theorem part_more (l : List Int) {i j : Int} (h : i ≤ j) : part l i (j + 1) = part l i j ++ [l[j]!] := by
  unfold part
  rw [show (j + 1 - i).toNat = (j - i).toNat + 1 by omega, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    show i + ((j - i).toNat : Int) = j by omega]

theorem part_set (l : List Int) {i j : Int} (v : Int) (h0 : 0 ≤ i) (h : i ≤ j) : part (Gab'.set l j v) i j = part l i j := by
  unfold part
  refine List.map_congr_left fun n hn => ?_
  have h1 := List.mem_range.mp hn
  exact set_other l v (by omega) (by omega) (by omega)

/-- What has a place already, and what is seen and has none yet: each once, and all of it seen. -/
structure Found (a b : Int) (d : Desk) (waiting placed : Int) : Prop where
  sizes : d.seen.len = Prog.desk.ITEMS ∧ d.open.len = Prog.desk.ITEMS ∧ d.order.len = Prog.desk.ITEMS
  places : a ≤ placed ∧ 0 ≤ waiting
  once : (part d.order a placed ++ part d.open 0 waiting).Nodup
  inside : ∀ x ∈ part d.order a placed ++ part d.open 0 waiting, a ≤ x ∧ x < b ∧ d.seen[x]! ≠ 0

/-- The search changes what it likes, but not these arrays. -/
theorem Found.same {a b : Int} {d e : Desk} {w p : Int} (h : Found a b d w p) (h1 : e.seen = d.seen) (h2 : e.open = d.open)
    (h3 : e.order = d.order) : Found a b e w p := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  rw [← h1, ← h2, ← h3] at g1
  rw [← h2, ← h3] at g3
  rw [← h1, ← h2, ← h3] at g4
  exact ⟨g1, g2, g3, g4⟩

theorem step_in_found {a b : Int} (ha : 0 ≤ a) {d : Desk} {v now depth w p : Int} (h : Found a b d w p) (h0 : 0 ≤ now)
    (hv : a ≤ v ∧ v < b) (hn : d.seen[v]! = 0) : (Prog.«parse.order».step_in d v now depth w).1 = .ok () →
      Found a b (Prog.«parse.order».step_in d v now depth w).2 (w + 1) p := by
  unfold Prog.«parse.order».step_in
  refine body_of (Q := fun x : Except _ Unit × Desk => x.1 = .ok () → Found a b x.2 (w + 1) p) ?_
  dsimp only
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun k1 => ?_⟩
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun _ _ => ?_⟩
  obtain ⟨⟨s1, s2, s3⟩, ⟨p1, p2⟩, g3, g4⟩ := h
  have hl : v < d.seen.len := by omega
  have hw : w < d.open.len := by omega
  refine ⟨⟨by rw [← s1]; exact set_len _ _ _, by rw [← s2]; exact set_len _ _ _, s3⟩, ⟨p1, by omega⟩, ?_, ?_⟩
  all_goals
    show _
    dsimp only
    rw [part_more _ p2, part_set _ _ (Int.le_refl 0) p2, set_same _ _ p2 hw, ← List.append_assoc]
  · rw [List.nodup_append]
    refine ⟨g3, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun x hx y hy e => ?_⟩
    rw [List.mem_singleton.mp hy] at e
    subst e
    exact (g4 _ hx).2.2 hn
  · intro x hx
    cases List.mem_append.mp hx with
    | inl hx =>
      obtain ⟨g5, g6, g7⟩ := g4 x hx
      refine ⟨g5, g6, ?_⟩
      rw [set_other _ _ (by omega) (by omega) (fun e => g7 (by rw [← e]; exact hn))]; exact g7
    | inr hx =>
      rw [List.mem_singleton.mp hx]
      exact ⟨hv.1, hv.2, by rw [set_same _ _ (by omega) hl]; omega⟩

/-- The last one that waits gets the next place. -/
theorem Found.place {a b : Int} (ha : 0 ≤ a) {d e : Desk} {w p : Int} (h : Found a b d w p) (hw : w ≠ 0) (hp : p < Prog.desk.ITEMS)
    (h1 : e.seen = d.seen) (h2 : e.open = d.open) (h3 : e.order = Gab'.set d.order p d.open[w - 1]!) :
    Found a b e (w - 1) (p + 1) := by
  obtain ⟨⟨s1, s2, s3⟩, ⟨p1, p2⟩, g3, g4⟩ := h
  have e1 : part d.open 0 w = part d.open 0 (w - 1) ++ [d.open[w - 1]!] := by
    have := part_more d.open (i := 0) (j := w - 1) (by omega)
    rwa [show w - 1 + 1 = w by omega] at this
  have e2 : part e.order a (p + 1) = part d.order a p ++ [d.open[w - 1]!] := by
    rw [h3, part_more _ p1, part_set _ _ ha p1, set_same _ _ (by omega) (by omega)]
  have e3 : (part e.order a (p + 1) ++ part e.open 0 (w - 1)).Perm (part d.order a p ++ part d.open 0 w) := by
    rw [e2, h2, e1, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  refine ⟨⟨by rw [h1]; exact s1, by rw [h2]; exact s2, by rw [h3, set_len]; exact s3⟩, ⟨by omega, by omega⟩,
    e3.symm.nodup g3, fun x hx => ?_⟩
  rw [h1]; exact g4 x (e3.mem_iff.mp hx)

/-- The places of the file hold each of its declarations once. -/
structure Once (d : Desk) (a b : Int) : Prop where
  inside : ∀ x ∈ part d.order a b, a ≤ x ∧ x < b
  once : (part d.order a b).Nodup
  all : ∀ x, a ≤ x → x < b → x ∈ part d.order a b

/-- And those that use each other stand together: `low` rises along the order. -/
structure Ordered (d : Desk) (a b : Int) : Prop extends Once d a b where
  rising : ∀ p q, a ≤ p → p ≤ q → q < b → d.low[d.order[p]!]! ≤ d.low[d.order[q]!]!
  few : ∀ p, a ≤ p → p < b → d.order[p]! < Prog.desk.ITEMS

theorem part_at (l : List Int) {a b p : Int} (h0 : a ≤ p) (h1 : p < b) : (part l a b)[(p - a).toNat]? = some l[p]! := by
  unfold part
  rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, show a + ((p - a).toNat : Int) = p by omega]

theorem Once.apart {d : Desk} {a b p q : Int} (h : Once d a b) (h0 : a ≤ p) (h1 : p < b) (h2 : a ≤ q) (h3 : q < b)
    (e : d.order[p]! = d.order[q]!) : p = q := by
  have g := part_at d.order h0 h1
  rw [e, ← part_at d.order h2 h3] at g
  have := (List.getElem?_inj (List.getElem?_eq_some_iff.mp (part_at d.order h2 h3)).1 h.once).mp g.symm
  omega

theorem Once.range {d : Desk} {a b p : Int} (h : Once d a b) (h0 : a ≤ p) (h1 : p < b) : a ≤ d.order[p]! ∧ d.order[p]! < b :=
  h.inside _ (List.mem_of_getElem? (part_at d.order h0 h1))

theorem number_ordered {d : Desk} {a b : Int} (h : Once d a b) (ha : 0 ≤ a) :
    (Prog.«parse.order».number d a b).1 = .ok () → Ordered (Prog.«parse.order».number d a b).2 a b := by
  unfold Prog.«parse.order».number
  refine body_of (Q := fun x : Except _ Unit × Desk => x.1 = .ok () → Ordered x.2 a b) ?_
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h0 => ?_⟩
  let I := fun (k : Int) (y : Int × Int × Desk) => y.2.2.low.len = Prog.desk.ITEMS ∧ (∃ l, y.2.2 = d.set'low l) ∧ (∀ p, a ≤ p → p < k → d.order[p]! < Prog.desk.ITEMS) ∧ y.1 ≤ k ∧
    (∀ p, a ≤ p → p < k → y.2.2.low[y.2.2.order[p]!]! ≤ y.1) ∧
    ∀ p q, a ≤ p → p ≤ q → q < k → y.2.2.low[y.2.2.order[p]!]! ≤ y.2.2.low[y.2.2.order[q]!]!
  refine next_of (fun y => Ordered y.2.2 a b) (eachFlow_wp I ⟨by dsimp only; omega, ⟨d.low, rfl⟩, fun p _ _ => by omega, Int.le_refl _, fun p _ _ => by omega, fun p q _ _ _ => by omega⟩ ?_
    fun y h => ?_) fun _ h _ => h
  · intro k ⟨first, same, e⟩ i1 i2 ⟨j0, ⟨l, j1⟩, j5, j2, j3, j4⟩
    dsimp only at j0 j1 j2 j3 j4 ⊢
    subst j1
    have j3 : ∀ p, a ≤ p → p < k → l[d.order[p]!]! ≤ first := j3
    have j4 : ∀ p q, a ≤ p → p ≤ q → q < k → l[d.order[p]!]! ≤ l[d.order[q]!]! := j4
    have hr := fun p (h0 : a ≤ p) (h1 : p < b) => h.range h0 h1
    rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun k1 => ?_⟩
    have k1 : d.order[k]! < Prog.desk.ITEMS := Int.not_le.mp k1
    have hn : ∀ v p, a ≤ p → p < k → (Gab'.set l d.order[k]! v)[d.order[p]!]! = l[d.order[p]!]! := fun v p p0 p1 =>
      set_other _ _ (by have := hr k i1 i2; omega) (by have := hr p p0 (by omega); omega)
        fun e => by have := h.apart i1 i2 p0 (by omega) e; omega
    have hk : ∀ v, (Gab'.set l d.order[k]! v)[d.order[k]!]! = v := fun v =>
      set_same _ _ (by have := hr k i1 i2; omega) (by have j0 : l.len = Prog.desk.ITEMS := j0; omega)
    have hf : ∀ first' v, first ≤ first' → first' ≤ k → I (k + 1) (first', v, d.set'low (Gab'.set l d.order[k]! first')) := by
      intro f' v f0 f1
      refine ⟨(set_len _ _ _).trans j0, ⟨_, rfl⟩, fun p p0 p1 => ?_, by dsimp only; omega, fun p p0 p1 => ?_, fun p q p0 p1 p2 => ?_⟩
      · by_cases e : p = k
        · rw [e]; exact k1
        · exact j5 p p0 (by omega)
      · show (Gab'.set l d.order[k]! f')[d.order[p]!]! ≤ f'
        by_cases e : p = k
        · rw [e, hk]; exact Int.le_refl _
        · rw [hn _ p p0 (by omega)]; have := j3 p p0 (by omega); exact Int.le_trans this f0
      · show (Gab'.set l d.order[k]! f')[d.order[p]!]! ≤ (Gab'.set l d.order[k]! f')[d.order[q]!]!
        by_cases e : q = k
        · by_cases e2 : p = k
          · rw [e, e2]; exact Int.le_refl _
          · rw [e, hk, hn _ p p0 (by omega)]; have := j3 p p0 (by omega); exact Int.le_trans this f0
        · rw [hn _ p p0 (by omega), hn _ q (by omega) (by omega)]; exact j4 p q p0 p1 (by omega)
    refine hf _ _ ?_ ?_
    · split <;> omega
    · split <;> omega
  · obtain ⟨-, ⟨l, j1⟩, j5, -, -, j4⟩ := h
    rcases y with ⟨f, s, e⟩
    dsimp only at j1 j4 ⊢
    subst j1
    exact ⟨⟨h.inside, h.once, h.all⟩, fun p q p0 p1 p2 => j4 p q p0 p1 (by omega), fun p p0 p1 => j5 p p0 (by omega)⟩

theorem Found.ordered {a b : Int} (hab : a ≤ b) {d : Desk} {w : Int} (h : Found a b d w b) : Once d a b := by
  have h1 : ∀ x ∈ part d.order a b, a ≤ x ∧ x < b := fun x hx =>
    let g := h.inside x (List.mem_append_left _ hx); ⟨g.1, g.2.1⟩
  have h2 : (part d.order a b).Nodup := (List.nodup_append.mp h.once).1
  refine ⟨h1, h2, fun x hx hx' => Classical.byContradiction fun hn => ?_⟩
  -- With `x` there would be more of them than numbers from `a` to `b`.
  let all : List Int := (List.range (b - a).toNat).map fun n : Nat => a + (n : Int)
  have h3 : (x :: part d.order a b).length ≤ all.length := by
    refine List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hn, h2⟩) fun y hy => ?_
    have h4 : a ≤ y ∧ y < b := by
      cases hy with
      | head => exact ⟨hx, hx'⟩
      | tail _ hy => exact h1 y hy
    exact List.mem_map.mpr ⟨(y - a).toNat, List.mem_range.mpr (by omega), by omega⟩
  have h4 : all.length = (b - a).toNat := by unfold all; rw [List.length_map, List.length_range]
  have h5 : (part d.order a b).length = (b - a).toNat := by unfold part; rw [List.length_map, List.length_range]
  rw [List.length_cons] at h3
  omega

/-- **The order of a file.** If the search ends well, the places `a ..< b` hold each of the declarations `a ..< b` once. -/
theorem sort_ordered (d : Desk) {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    (Prog.«parse.order».sort d a b).1 = .ok () → Ordered (Prog.«parse.order».sort d a b).2 a b := by
  have h := fun (d : Desk) (v now depth w p : Int) (h : Found a b d w p) => step_in_found (v := v) (now := now) (depth := depth) ha h
  have hnum := fun (d : Desk) (h : Once d a b) => number_ordered h ha
  unfold Prog.«parse.order».sort
  obtain ⟨g, hg⟩ : ∃ g, g = Prog.«parse.order».number := ⟨_, rfl⟩
  rw [← hg] at hnum ⊢; clear hg
  obtain ⟨f, hf⟩ : ∃ f, f = Prog.«parse.order».step_in := ⟨_, rfl⟩
  rw [← hf] at h ⊢; clear hf
  refine body_of (Q := fun x : Except _ Unit × Desk => x.1 = .ok () → Ordered x.2 a b) ?_
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h0 => ?_⟩
  have h0 : d.seen.len = Prog.desk.ITEMS ∧ d.open.len = Prog.desk.ITEMS ∧ d.order.len = Prog.desk.ITEMS := by omega
  generalize hh : Gab'.each _ _ _ _ = e
  have h1 : Found a b e 0 a := by
    have h2 : e.seen.len = Prog.desk.ITEMS ∧ e.open.len = Prog.desk.ITEMS ∧ e.order.len = Prog.desk.ITEMS := by
      rw [← hh]
      exact each_wp (fun (_ : Int) (e : Desk) => e.seen.len = Prog.desk.ITEMS ∧ e.open.len = Prog.desk.ITEMS ∧ e.order.len = Prog.desk.ITEMS) h0
        (fun _ _ _ _ h => by dsimp only; exact ⟨(set_len _ _ _).trans h.1, h.2⟩) fun _ h => h
    exact ⟨h2, ⟨Int.le_refl _, Int.le_refl _⟩, by rw [part_none, part_none]; exact List.nodup_nil,
      by rw [part_none, part_none]; exact fun _ h => nomatch h⟩
  clear hh
  dsimp only
  let I := fun y : Desk × Int × Int × Int => 0 ≤ y.2.1 ∧ Found a b y.1 y.2.2.1 y.2.2.2
  refine next_of I (eachFlow_wp (fun _ y => I y) ⟨ha, h1⟩ ?_ fun _ h => h) fun ⟨e, n, w, p⟩ hI => by
    dsimp only at hI ⊢
    rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun k => ?_⟩
    have k : p = b := by omega
    subst k
    rw [wp_must]; exact ⟨fun _ _ h => (nomatch h), fun _ k _ => hnum e (hI.2.ordered hab) k⟩
  intro i ⟨e, n, w, p⟩ i1 i2 ⟨k0, k1⟩
  dsimp only at k0 k1 ⊢
  rw [wp_ite]; refine ⟨fun _ => ⟨k0, k1⟩, fun k2 => ?_⟩
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ k3 => ?_⟩
  have k4 := h e i n 0 w p k1 k0 ⟨i1, i2⟩ (by omega) k3
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun _ => ?_⟩
  generalize (f e i n 0 w).2 = e at k4 ⊢
  let J := fun y : Int × Desk × Int × Int × Int × Int => 0 ≤ y.1 ∧ 0 ≤ y.2.2.1 ∧ Found a b y.2.1 y.2.2.2.1 y.2.2.2.2.2
  refine next_of J (loop_wp J ⟨(by decide : 0 ≤ 4 * Prog.desk.TOKENS), (by omega : 0 ≤ n + 1), k4⟩ ?_ fun _ h _ => h) fun _ h => h.2
  clear k4 k1 k3 k2
  intro ⟨l, e, n, w, o, p⟩ ⟨j0, j1, j2⟩ _
  dsimp only at j0 j1 j2 ⊢
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun _ => ?_⟩
  have k3 : 0 ≤ l - 1 ∧ (l - 1).toNat < l.toNat := by omega
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun _ => ?_⟩
  have hs : ∀ (c : Prop) (_ : Decidable c) (x y : Desk), Found a b x w p → Found a b y w p → Found a b (if c then x else y) w p := by
    intro c _ x y h g
    split
    · exact h
    · exact g
  rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [wp_ite]; refine ⟨fun _ => ⟨⟨k3.1, j1, j2.same rfl rfl rfl⟩, k3.2⟩, fun kr => ?_⟩
    have kr := not_or.mp kr
    generalize hq : (if (_ : Int) = _ then _ else _ : Desk) = q
    have k4 : Found a b q w p := by
      rw [← hq]; exact hs _ _ _ _ (j2.same rfl rfl rfl) (j2.same rfl rfl rfl)
    clear hq
    rw [wp_ite]; refine ⟨fun k5 => ?_, fun _ => ⟨⟨k3.1, j1, hs _ _ _ _ (k4.same rfl rfl rfl) k4⟩, k3.2⟩⟩
    rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ k6 => ?_⟩
    have k7 := h _ _ _ _ _ _ k4 j1 ⟨Int.not_lt.mp kr.1, Int.not_le.mp kr.2⟩ k5 k6
    rw [wp_ite]; exact ⟨fun _ h => (nomatch h), fun _ => ⟨⟨k3.1, by dsimp only; omega, k7⟩, k3.2⟩⟩
  refine next_of (fun e => Found a b e w p) ?_ fun e k4 => ?_
  · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => j2⟩
    rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun _ => hs _ _ _ _ (j2.same rfl rfl rfl) j2⟩
  rw [wp_ite]; refine ⟨fun _ => ⟨⟨k3.1, j1, k4⟩, k3.2⟩, fun _ => ?_⟩
  let K := fun y : Int × Int × Desk × Int => Found a b y.2.2.1 y.2.1 y.2.2.2
  refine next_of K (loop_wp K k4 ?_ fun _ h _ => h) fun _ h => ⟨⟨k3.1, j1, h⟩, k3.2⟩
  intro ⟨t, w, e, p⟩ k5 k7
  have k7 : t > 0 := of_decide_eq_true k7
  dsimp only at k5 ⊢
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun k8 => ?_⟩
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun _ => ?_⟩
  have k9 : ∀ (l : List Int) (g : List Bool), Found a b (((e.set'placed g).set'low l).set'order (Gab'.set e.order p e.open[w - 1]!))
      (w - 1) (p + 1) := fun _ _ => k5.place ha (not_or.mp k8).1 (Int.not_le.mp (not_or.mp k8).2) rfl rfl rfl
  rw [wp_ite]; exact ⟨fun _ => k9 _ _, fun _ => ⟨k9 _ _, by dsimp only; omega⟩⟩

/-- Behind the last declaration of file `k`. -/
def lastOf (T : Prog.desk.Tables) (k : Int) : Int := if k + 1 < T.files then T.first[k + 1]! else T.items

/-- The turn of file `k` puts its declarations in order, all of them and only them. -/
theorem file_ordered (d : Desk) (r : Reading) (k : Int) (h0 : 0 ≤ d.t.first[k]!) {x : Prog.parse.Range} :
    (Prog.parse.file d r k).1 = .ok x → x.from = d.t.first[k]! ∧ x.to = lastOf d.t k ∧
      Ordered (Prog.parse.file d r k).2.1 x.from x.to := by
  have h := uses_fixed
  have g := fun (d : Desk) (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) => sort_ordered d ha hab
  unfold Prog.parse.file
  obtain ⟨f, hf⟩ : ∃ f, f = Prog.«parse.takes».all := ⟨_, rfl⟩
  rw [← hf] at h ⊢; clear hf
  obtain ⟨s, hs⟩ : ∃ s, s = Prog.«parse.order».sort := ⟨_, rfl⟩
  rw [← hs] at g ⊢; clear hs
  refine body_of (Q := fun y : Except _ Prog.parse.Range × Desk × Reading => y.1 = .ok x → x.from = d.t.first[k]! ∧
    x.to = lastOf d.t k ∧ Ordered y.2.1 x.from x.to) ?_
  dsimp only
  have h1 : (f (d.set'home k) r).2.1.t = d.t := by
    have g : (f (d.set'home k) r).2.1.fixed = (d.set'home k).fixed := h _ _
    have g2 : (f (d.set'home k) r).2.1.fixed.t = (d.set'home k).fixed.t := by rw [g]
    exact g2
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ _ => ?_⟩
  generalize (f (d.set'home k) r).2.1 = e at h1 ⊢
  rw [h1]
  rw [show (if k + 1 < d.t.files then d.t.first[k + 1]! else d.t.items) = lastOf d.t k from rfl]
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun k1 => ?_⟩
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ k2 k3 => ?_⟩
  cases k3
  exact ⟨rfl, rfl, g e _ _ h0 (by omega) k2⟩

#print axioms file_ordered
