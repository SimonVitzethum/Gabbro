import Collected
/-!
# File by file, declaration by declaration
-/
open Gab' Spec Source Grammar

/-- A file among the tokens: where it starts, its declarations, and where the next one starts. -/
structure Filed where
  start : Int
  spans : List Span
  stop : Int

/-- The declarations of these files with the numbers of their files, from `f` on. -/
def logOf : Int → List Filed → List (Int × Span)
  | _, [] => []
  | f, x :: xs => x.spans.map (f, ·) ++ logOf (f + 1) xs

theorem logOf_add (x : Filed) : ∀ (f : Int) (xs : List Filed), logOf f (xs ++ [x]) = logOf f xs ++ x.spans.map (f + xs.length, ·)
  | f, [] => by
    show x.spans.map (f, ·) ++ [] = [] ++ x.spans.map (f + ((0 : Nat) : Int), ·)
    rw [List.append_nil, List.nil_append, show f + ((0 : Nat) : Int) = f by omega]
  | f, y :: ys => by
    show y.spans.map (f, ·) ++ logOf (f + 1) (ys ++ [x]) = (y.spans.map (f, ·) ++ logOf (f + 1) ys) ++ _
    rw [logOf_add x (f + 1) ys, List.append_assoc, List.length_cons, show f + 1 + (ys.length : Int) = f + ((ys.length + 1 : Nat) : Int) by omega]

/-- The files `xs` are read, and the next token is `i`. -/
structure Read (D d : Tables') (B : Int) (xs : List Filed) (i : Int) : Prop where
  log : Log D d B (logOf 0 xs)
  each : ∀ (n : Nat) x, xs[n]? = some x → kind D x.start = Prog.desk.MODULE ∧ FileAt' D (x.start + 1) x.spans x.stop ∧
    d.first[(n : Int)]! = B + (logOf 0 (xs.take n)).length
  link : ∀ (n : Nat) x y, xs[n]? = some x → xs[n + 1]? = some y → x.stop = y.start
  start : ∀ x, xs[(0 : Nat)]? = some x → x.start = 0
  here : (xs = [] ∧ i = 0) ∨ ∃ x, xs[xs.length - 1]? = some x ∧ 0 < xs.length ∧ i = x.stop

theorem Read.more {D d e : Tables'} {B : Int} {xs : List Filed} {i j : Int} (h : Read D d B xs i) {ds : List Span}
    (hf : e.first = Gab'.set d.first xs.length d.items) (hl : (xs.length : Int) < d.first.len) (hm : kind D i = Prog.desk.MODULE)
    (hd : FileAt' D (i + 1) ds j) (hg : Log D e B (logOf 0 (xs ++ [⟨i, ds, j⟩]))) : Read D e B (xs ++ [⟨i, ds, j⟩]) j := by
  have hc := h.log.count
  refine ⟨hg, fun n x hn => ?_, fun n x y hx hy => ?_, fun x hx => ?_, .inr ⟨⟨i, ds, j⟩, ?_, ?_, rfl⟩⟩
  · by_cases h1 : n < xs.length
    · rw [List.getElem?_append_left h1] at hn
      obtain ⟨g1, g2, g3⟩ := h.each n x hn
      refine ⟨g1, g2, ?_⟩
      rw [hf, set_other _ _ (by omega) (by omega) (by omega), List.take_append_of_le_length (by omega)]; exact g3
    · rw [List.getElem?_append_right (by omega)] at hn
      cases h2 : n - xs.length with
      | succ m => rw [h2] at hn; cases hn
      | zero =>
        rw [h2] at hn; cases hn
        have h3 : n = xs.length := by omega
        subst h3
        refine ⟨hm, hd, ?_⟩
        rw [hf, set_same _ _ (by omega) hl, List.take_left]; exact hc
  · have h0 : n + 1 < (xs ++ [(⟨i, ds, j⟩ : Filed)]).length := (List.getElem?_eq_some_iff.mp hy).1
    rw [List.length_append, List.length_cons, List.length_nil] at h0
    rw [List.getElem?_append_left (by omega)] at hx
    by_cases h1 : n + 1 < xs.length
    · rw [List.getElem?_append_left h1] at hy
      exact h.link n x y hx hy
    · rw [List.getElem?_append_right (by omega), show n + 1 - xs.length = 0 by omega] at hy
      cases hy
      cases h.here with
      | inl h2 => rw [h2.1, List.length_nil] at h0; omega
      | inr h2 =>
        obtain ⟨z, h3, _, h5⟩ := h2
        rw [show xs.length - 1 = n by omega, hx] at h3
        cases h3; exact h5.symm
  · cases xs with
    | nil =>
      cases hx
      cases h.here with
      | inl h => exact h.2
      | inr h => obtain ⟨_, h, _⟩ := h; cases h
    | cons y ys => exact h.start x hx
  · rw [List.length_append, List.length_cons, List.length_nil, List.getElem?_append_right (by omega)]
    rw [show xs.length + (0 + 1) - 1 - xs.length = 0 by omega]; rfl
  · rw [List.length_append, List.length_cons, List.length_nil]; omega

/-- **The declarations of all files.** If this ends well, there are as many files among the tokens as there are texts, and the
table holds their modules and their declarations in the order of the texts. -/
theorem all_read {D : Tables'} (hk : Kept D D) {r : Reading} (hr : Bare r) : (Prog.«parse.collect».all D r).1 = .ok () →
    ∃ xs i, Read D (Prog.«parse.collect».all D r).2.1 (max 0 D.files) xs i ∧ (xs.length : Int) = D.files := by
  have hd := fun (d : Tables') (hk : Kept D d) (B : Int) (E : List (Int × Span)) (h : Log D d B E) (i : Int) (r : Reading)
    (hr : Stand [] i r) (f : Int) => And.intro (declaration_kept hk ⟨i, hr⟩ f) (declaration_log hk h hr f)
  have hm := fun (d : Tables') (hk : Kept D d) (h : Log D d 0 []) => And.intro (modules_log hk h) (modules_kept hk)
  unfold Prog.«parse.collect».all
  cover one := Prog.«parse.collect».declaration at hd
  cover modules := Prog.«parse.collect».modules at hm
  refine body_of (Q := fun y : Except Failure Unit × Tables' × Reading => y.1 = .ok () →
    ∃ xs i, Read D y.2.1 (max 0 D.files) xs i ∧ (xs.length : Int) = D.files) ?_
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h1 => ?_⟩
  have h1 : D.slots.len = Prog.desk.SLOTS ∧ D.first.len = Prog.desk.FILES := by omega
  dsimp only
  generalize hh : Gab'.each _ _ _ _ = e
  have h2 : (Kept D e ∧ e.items = 0 ∧ e.first = D.first) ∧ ∀ a : Int, e.slots[a]! = 0 := by
    have h3 : (Kept D e ∧ e.items = 0 ∧ e.first = D.first) ∧ e.slots.len = Prog.desk.SLOTS ∧ ∀ a : Int, 0 ≤ a → a < Prog.desk.SLOTS → e.slots[a]! = 0 := by
      rw [← hh]
      refine each_wp (a := 0) (s := D.set'items 0) (G := fun e : Tables' => (Kept D e ∧ e.items = 0 ∧ e.first = D.first) ∧
        e.slots.len = Prog.desk.SLOTS ∧ ∀ a : Int, 0 ≤ a → a < Prog.desk.SLOTS → e.slots[a]! = 0) (fun (i : Int) (e : Tables') => (Kept D e ∧ e.items = 0 ∧ e.first = D.first) ∧ e.slots.len = Prog.desk.SLOTS ∧
        ∀ a : Int, 0 ≤ a → a < i → e.slots[a]! = 0) ⟨⟨⟨hk.texts, hk.begins, hk.first, Int.le_refl 0⟩, rfl, rfl⟩, h1.1, fun a _ _ => by omega⟩ ?_ ?_
      rotate_left
      · intro e h
        exact ⟨h.1, h.2.1, fun a a0 a1 => h.2.2 a a0 (by rw [show max 0 Prog.desk.SLOTS = Prog.desk.SLOTS from rfl]; exact a1)⟩
      intro i e i0 i1 ⟨⟨h4, h5, h6⟩, h7, h8⟩
      refine ⟨⟨⟨h4.texts, h4.begins, h4.first, h4.items⟩, h5, h6⟩, (set_len _ _ _).trans h7, fun a a0 a1 => ?_⟩
      show (Gab'.set e.slots i 0)[a]! = 0
      by_cases a2 : i = a
      · rw [← a2]; exact set_same _ _ i0 (by omega)
      · rw [set_other _ _ i0 a0 a2]; exact h8 a a0 (by omega)
    refine ⟨h3.1, fun a => ?_⟩
    by_cases a0 : a < 0
    · exact negative _ a0
    by_cases a1 : a < Prog.desk.SLOTS
    · exact h3.2.2 a (by omega) a1
    · rw [get_eq _ (by omega)]
      have := h3.2.1
      unfold List.len at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  clear hh
  obtain ⟨⟨g1, g2, g3⟩, g4⟩ := h2
  have h5 : Log D e 0 [] := ⟨by rw [g2]; rfl, Int.le_refl 0, fun k _ _ => by omega, fun n f x h => (by cases h),
    fun a => by rw [g4 a]; exact ⟨Int.le_refl 0, by decide⟩, fun k _ _ => by omega, fun a => by rw [g4 a, g2]; exact Int.le_refl 0, fun k _ _ => by omega⟩
  have h6 := hm e g1 h5
  have g5 : (modules e).1 = .ok () → (modules e).2.first = D.first := fun h => (h6.1 h).2.trans g3
  clear hm
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h7 => ?_⟩
  have h8 := (h6.1 h7).1
  have g5 := g5 h7
  have h9 := h6.2
  clear h6 h5 h7
  generalize (modules e).2 = e' at h8 h9 g5 ⊢
  clear g1 g2 g3 g4
  let I := fun y : Tables' × Reading × Int × Int => Kept D y.1 ∧ y.1.first.len = Prog.desk.FILES ∧ ∃ xs i, Read D y.1 (max 0 D.files) xs i ∧
    y.2.2.2 = xs.length ∧ Stand [] i y.2.1
  obtain ⟨i0, hr⟩ := hr
  refine next_of I (loop_wp I ⟨h9, by rw [g5]; exact h1.2, [], 0, ⟨h8, fun n x h => (by cases h), fun n x y h => (by cases h),
    fun x h => (by cases h), .inl ⟨rfl, rfl⟩⟩, rfl, hr.move 0 (Int.le_refl _)⟩ ?_ fun _ h _ => h) ?_
  rotate_left
  · intro ⟨d, r, n, f⟩ ⟨k1, _, xs, i, k2, k3, _⟩
    dsimp only at k1 k2 k3 ⊢
    rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun k4 _ => ⟨xs, i, k2, ?_⟩⟩
    have hf : d.files = D.files := congrArg (·.2.2.2.2.2.1) k1.texts
    omega
  intro ⟨d, r, n, f⟩ ⟨k1, k0, xs, i, k2, k3, k4⟩ hc
  have hc := of_decide_eq_true hc
  dsimp only at k0 k1 k2 k3 k4 hc ⊢
  have hq : ∀ (d : Tables') (_ : Kept D d) (i : Int) (r : Reading), Stand [] i r → Prog.«parse.read».peek d r 0 = kind D i :=
    fun d hk i r hr => (hr.peek (over d)).trans (kind_texts hk.texts _)
  rw [hq d k1 i r k4] at hc
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun k5 => ?_⟩
  have k5 := not_or.mp k5
  have k6 : Kept D (d.set'first (Gab'.set d.first f d.items)) := ⟨k1.texts, k1.begins, get_set_from0 k1.first k1.items _, k1.items⟩
  have k7 : Log D (d.set'first (Gab'.set d.first f d.items)) (max 0 D.files) (logOf 0 xs) :=
    ⟨k2.log.count, k2.log.from0, fun k a b => let h := k2.log.modules k a b; ⟨h.1, h.2, h.3, h.4, h.5⟩,
      fun n f x h => let h := k2.log.entries n f x h; ⟨h.1, h.2, h.3, h.4, h.5⟩, k2.log.slots, k2.log.leads, k2.log.filled, k2.log.sorts⟩
  have k8 : (d.set'first (Gab'.set d.first f d.items)).first = Gab'.set d.first f d.items := rfl
  generalize d.set'first (Gab'.set d.first f d.items) = e at k6 k7 k8 ⊢
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun v k9 => ?_⟩
  have g1 := (step_all k4 e v k9).2
  generalize (Prog.«parse.read».step e r).2 = r1 at g1 ⊢
  let J := fun y : Int × Tables' × Reading => Kept D y.2.1 ∧ y.2.1.first = e.first ∧ ∃ ds j, Stand [] j y.2.2 ∧
    Log D y.2.1 (max 0 D.files) (logOf 0 xs ++ ds.map (f, ·)) ∧ ∀ es k, FileAt' D j es k → FileAt' D (i + 1) (ds ++ es) k
  refine next_of (fun y => J y ∧ Ends (Prog.«parse.read».peek y.2.1 y.2.2 0)) (loop_wp J ⟨k6, rfl, [], i + 1, g1,
    by rw [List.map_nil, List.append_nil]; exact k7, fun _ _ h => h⟩ ?_ fun _ h hc => ⟨h, ?_⟩) ?_
  · intro ⟨n, d, r⟩ ⟨j1, j2, ds, j, j3, j4, j5⟩ hc
    have hc := of_decide_eq_true hc
    dsimp only at j1 j2 j3 j4 hc ⊢
    rw [hq d j1 j r j3] at hc
    rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun k5 => ?_⟩
    rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun v k9 => ?_⟩
    obtain ⟨m1, m2⟩ := hd d j1 _ _ j4 j r j3 f
    obtain ⟨o, m, m3, m4, m5, m6⟩ := m2 v k9
    refine ⟨⟨(m1 v k9).1, m6.trans j2, ds ++ o.toList, m, m4, ?_, fun es k h => ?_⟩, by dsimp only; omega⟩
    · rw [List.map_append, ← List.append_assoc]; exact m5
    · rw [List.append_assoc]; exact j5 _ _ (.more (fun h => h.elim hc.1 hc.2) m3 h)
  · have hc := of_decide_eq_false hc
    exact Decidable.or_iff_not_not_and_not.mpr hc
  · intro ⟨n, d, r⟩ ⟨⟨j1, j2, ds, j, j3, j4, j5⟩, j6⟩
    dsimp only at j1 j2 j3 j4 j6 ⊢
    rw [hq d j1 j r j3] at j6
    refine ⟨⟨j1, by rw [j2, k8, set_len]; exact k0, xs ++ [⟨i, ds, j⟩], j, ?_, ?_, j3⟩, by dsimp only; omega⟩
    · refine k2.more (by rw [j2, k8, k3]) (by omega) hc ?_ ?_
      · have := j5 [] j (.done j6)
        rwa [List.append_nil] at this
      · rw [logOf_add, Int.zero_add, ← k3]; exact j4
    · rw [List.length_append, List.length_cons, List.length_nil]; dsimp only; omega

#print axioms all_read
