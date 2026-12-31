import Scan
import Values
import LowerLines
/-! # The variables that a block or a loop hands on -/
open Gab' Spec Source

/-- What stands at any place of words that are known. -/
theorem read_at {s : Wds} {k : Int} {ws : List Int} (hs : Good s) (h : At s.all k ws) (j : Nat) (hj : j < ws.length) :
    Prog.tree.at s (k + j) = ws.getD j 0 ∧ k + j < Prog.tree.WORDS := by
  have hl := h.len
  obtain ⟨h0, h1, r, h2⟩ := h
  rw [hs.len] at hl
  obtain ⟨_, _, h3⟩ := hs
  have h4 : k + j < s.used := by simp only [List.len] at hl; omega
  refine ⟨?_, by omega⟩
  unfold Prog.tree.at
  rw [ite_eq_right (by omega)]
  show s.word[k + (j : Int)]! = _
  rw [← upto_get (u := s.used) _ (by omega) h4, get_eq _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    show (k + (j : Int)).toNat = k.toNat + j by omega, ← List.getElem?_drop]
  show ((s.all.drop k.toNat)[j]?).getD default = _
  rw [h2, List.getElem?_append_left hj]; rfl

section
variable {s : Wds} {k r v n : Int} {ws : List Int} (hs : Good s) (h : At s.all k (r :: v :: n :: ws))
include hs h

theorem row_at : Prog.tree.at s k = r ∧ k < Prog.tree.WORDS := by
  have := read_at hs h 0 (by simp only [List.length_cons]; omega)
  rw [show k + ((0 : Nat) : Int) = k by omega] at this; exact this

theorem written_eq (hn : isWrite r = true → 6 ≤ ws.length) :
    Prog.«lower.names».written s k = if isWrite r then ws.getD 4 0 else Prog.desk.TOKENS := by
  obtain ⟨h1, h2⟩ := row_at hs h
  unfold Prog.«lower.names».written
  rw [h1]
  by_cases hr : isWrite r = true
  · have h3 := of_decide_eq_true hr
    have h4 := read_at hs h 7 (by have := hn hr; simp only [List.length_cons]; omega)
    have h5 := read_at hs h 6 (by have := hn hr; simp only [List.length_cons]; omega)
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left hr]
    show Prog.tree.second s (k + 6) = _
    unfold Prog.tree.second
    rw [ite_eq_right (by omega)]
    show Prog.tree.at s (k + 6 + 1) = _
    rw [show k + 6 + 1 = k + ((7 : Nat) : Int) by omega, h4.1]; rfl
  · have h3 := of_decide_eq_false (Bool.eq_false_iff.2 hr)
    dsimp only
    rw [ite_eq_left (by omega), ite_eq_right hr]; rfl

theorem made_eq (hn : isMake r = true → 3 ≤ ws.length) : Prog.«lower.names».made s k =
    if isMake r then (if ws.getD 0 0 = Prog.source.VARIABLE then ws.getD 1 0 else Prog.desk.TOKENS) else Prog.desk.TOKENS := by
  obtain ⟨h1, h2⟩ := row_at hs h
  unfold Prog.«lower.names».made
  rw [h1]
  by_cases hr : isMake r = true
  · have h3 := of_decide_eq_true hr
    have h4 := read_at hs h 3 (by have := hn hr; simp only [List.length_cons]; omega)
    have h5 := read_at hs h 4 (by have := hn hr; simp only [List.length_cons]; omega)
    have h6 : Prog.tree.at s (k + 3) = ws.getD 0 0 := h4.1
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left hr, h6]
    by_cases hv : ws.getD 0 0 = Prog.source.VARIABLE
    · rw [ite_eq_right (fun h => h hv), ite_eq_left hv]
      show Prog.tree.second s (k + 3) = _
      unfold Prog.tree.second
      rw [ite_eq_right (by omega)]
      show Prog.tree.at s (k + 3 + 1) = _
      rw [show k + 3 + 1 = k + ((4 : Nat) : Int) by omega, h5.1]; rfl
    · rw [ite_eq_left hv, ite_eq_right hv]; rfl
  · have h3 := of_decide_eq_false (Bool.eq_false_iff.2 hr)
    dsimp only
    rw [ite_eq_left (by omega), ite_eq_right hr]; rfl
end

theorem at_three {s : Wds} {k r v n : Int} {ws : List Int} (h : At s.all k (r :: v :: n :: ws)) : At s.all (k + 3) ws := by
  have := (h.cons.2.cons.2.cons).2
  rwa [show k + 1 + 1 + 1 = k + 3 by omega] at this

/-- A loop over the nodes of `ws` that says whether `P` holds for one of them. -/
theorem any_loop {τ : Type} {s : Wds} {p : List Int → Bool} {f : Int → Flow Int Int Bool} {a e : Int} {ws : List Int}
    {G : Int → Prop} {S A : τ → Prop} {R : Bool → Prop} (h : At s.all a ws) (he : a + ws.len = e) (hn : Neat ws) (h0 : p [] = false)
    (step : ∀ k r v n ws, At s.all k (r :: v :: n :: ws) → Neat (r :: v :: n :: ws) → k + 3 + ws.len = e →
      (f k).wp (fun t => t = k + 3 ∧ p (r :: v :: n :: ws) = p ws) (fun _ => False) (fun _ => False)
        (fun b => p (r :: v :: n :: ws) = b))
    (hR : R (p ws)) (hG : p ws = false → G e) :
    (Gab'.loop a (fun t => e - t) (fun t => Gab'.dec (t < e)) f).wp G S A R := by
  refine loop_wp (fun t => ∃ b, At s.all t b ∧ t + b.len = e ∧ Neat b ∧ p ws = p b) ⟨ws, h, he, hn, rfl⟩ ?_ ?_
  · rintro k ⟨b, h1, h2, h3, h4⟩ hc
    have hk : k < e := of_decide_eq_true hc
    match b, h3 with
    | [], _ => simp only [len_nil] at h2; omega
    | r :: v :: n :: b, h3 =>
      simp only [len_cons] at h2
      refine Flow.wp_mono (step k r v n b h1 h3 (by omega)) ?_ (fun _ h => h.elim) (fun _ h => h.elim) ?_
      · rintro t ⟨rfl, h5⟩
        exact ⟨⟨b, at_three h1, by omega, h3.2.2, h4.trans h5⟩, by omega⟩
      · intro b' h5; rw [← h5, ← h4]; exact hR
  · rintro k ⟨b, h1, h2, h3, h4⟩ hc
    have hk : ¬ k < e := of_decide_eq_false hc
    match b, h3 with
    | [], _ => simp only [len_nil] at h2; rw [show k = e by omega]; exact hG (h4.trans h0)
    | r :: v :: n :: b, h3 => simp only [len_cons] at h2; have := len_nonneg b; omega

theorem is_made_eq (D : Desk) {s : Wds} {a e x : Int} {ws : List Int} (hs : Good s) (h : At s.all a ws) (he : a + ws.len = e)
    (hn : Neat ws) (hx : x < Prog.desk.TOKENS) :
    Prog.«lower.names».is_made D s a e x = (pass makeOf ws).any (Lower.same D · x) := by
  unfold Prog.«lower.names».is_made
  refine body_of (Q := fun b => b = _) ?_
  tidy
  refine any_loop (p := fun ws => (pass makeOf ws).any (Lower.same D · x)) h he hn rfl ?_ rfl ?_
  · intro k r v n ws h hn he
    rw [made_eq hs h hn.2.1]
    have h2 : (pass makeOf (r :: v :: n :: ws)) = makeOf r ws ++ pass makeOf ws := rfl
    rw [h2, List.any_append]
    have h3 : (makeOf r ws).any (Lower.same D · x) = decide ((if isMake r then (if ws.getD 0 0 = Prog.source.VARIABLE then
        ws.getD 1 0 else Prog.desk.TOKENS) else Prog.desk.TOKENS) < Prog.desk.TOKENS ∧ Prog.desk.same D.t (if isMake r then
        (if ws.getD 0 0 = Prog.source.VARIABLE then ws.getD 1 0 else Prog.desk.TOKENS) else Prog.desk.TOKENS) x = true) := by
      unfold makeOf
      by_cases h4 : isMake r = true
      · rw [ite_eq_left h4, ite_eq_left h4]
        by_cases h5 : ws.getD 0 0 = Prog.source.VARIABLE
        · rw [ite_eq_left h5, ite_eq_left h5]
          simp only [List.any_cons, List.any_nil, Bool.or_false, Lower.same, decide_eq_true hx, Bool.and_true, Bool.decide_and,
            Bool.decide_eq_true]
        · rw [ite_eq_right h5, ite_eq_right h5]; exact (decide_eq_false (fun h => absurd h.1 (by omega))).symm
      · rw [ite_eq_right h4, ite_eq_right h4]; exact (decide_eq_false (fun h => absurd h.1 (by omega))).symm
    rw [h3]
    generalize (if isMake r then (if ws.getD 0 0 = Prog.source.VARIABLE then ws.getD 1 0 else Prog.desk.TOKENS) else
      Prog.desk.TOKENS) = y
    tidy
    rw [wp_ite]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · tidy; rw [decide_eq_true h]; rfl
    · rw [decide_eq_false h, Bool.false_or, ite_eq_right (by have := len_nonneg ws; omega)]
      exact ⟨rfl, rfl⟩
  · intro h; exact h.symm

theorem Since.at {o q : Wds} {ws : List Int} (ho : Good o) (h : Since o ws q) : At q.all o.used ws := by
  have h1 := h.1.len
  have h2 := ho.len
  have h3 := len_nonneg ws
  have h4 := h1
  rw [h.2, len_append, h2] at h4
  refine ⟨ho.2.1, by omega, [], ?_⟩
  rw [h.2, List.append_nil, show o.used.toNat = o.all.length by simp only [List.len] at h2; omega, List.drop_left]

theorem is_there_eq (D : Desk) {o q : Wds} {x : Int} {xs : List Name} (ho : Good o)
    (h : Since o (forest (xs.map Lower.name)) q) :
    Prog.«lower.names».is_there D q o.used x = xs.any fun y => Prog.desk.same D.t y x := by
  unfold Prog.«lower.names».is_there
  refine body_of (Q := fun b => b = _) ?_
  tidy
  have h1 := h.1.len
  rw [h.2, len_append, ho.len] at h1
  refine scan_loop (enc := Lower.name) (P := fun y => Prog.desk.same D.t y x = false) xs _ (h.at ho) h1 ?_ ?_
  · intro a y b k h2 h3 h4 h5
    obtain ⟨-, h6, -⟩ := node_at (ks := []) h.1 h4
    have h7 : (Lower.name y).words.len = 3 := rfl
    rw [h7] at h5
    rw [h6]
    tidy
    rw [wp_ite]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · tidy
      rw [h2, List.any_append, List.any_cons, h, Bool.true_or, Bool.or_true]
    · have h8 : k + 3 ≤ q.used := by have := len_nonneg (forest (b.map Lower.name)); omega
      rw [ite_eq_right (by omega)]
      exact ⟨Bool.eq_false_iff.2 h, by rw [h7]⟩
  · intro h2
    tidy
    symm; rw [List.any_eq_false]
    intro y hy h3; rw [h2 y hy] at h3; cases h3

theorem state_adds (D : Desk) {s o : Wds} {a e : Int} {ws : List Int} (hs : Good s) (ho : Good o) (h : At s.all a ws)
    (he : a + ws.len = e) (hn : Neat ws) :
    Adds o (Lower.state D (pass writeOf ws) (pass makeOf ws)).words (Prog.«lower.names».state D s a e o) := by
  unfold Prog.«lower.names».state
  refine body_of ?_
  node on Since.start ho with m q hm s0
  have hq := s0.1
  refine loop_wp (fun t => ∃ seen b, At s.all t.2 b ∧ t.2 + b.len = e ∧ Neat b ∧ Since q (forest (seen.map Lower.name)) t.1 ∧
    (∀ y ∈ seen, y < Prog.desk.TOKENS) ∧
    Lower.before D (pass makeOf ws) [] (pass writeOf ws) = seen ++ Lower.before D (pass makeOf ws) seen (pass writeOf b))
    ⟨[], ws, h, he, hn, (show Since q (forest ([].map Lower.name)) q from s0), (fun _ h => by cases h), rfl⟩ ?_ ?_
  · rintro ⟨p, k⟩ ⟨seen, b, h1, h2, h3, h4, hy, h5⟩ hc
    have hk : k < e := of_decide_eq_true hc
    dsimp only at h1 h2 h4
    match b, h3 with
    | [], _ => simp only [len_nil] at h2; omega
    | r :: v :: n :: b, h3 =>
      simp only [len_cons] at h2
      have h6 := len_nonneg b
      have h7 : pass writeOf (r :: v :: n :: b) = writeOf r b ++ pass writeOf b := rfl
      tidy
      rw [written_eq hs h1 h3.1]
      refine wp_join (P := fun p' => ∃ seen', Since q (forest (seen'.map Lower.name)) p' ∧ (∀ y ∈ seen', y < Prog.desk.TOKENS) ∧
        seen ++ Lower.before D (pass makeOf ws) seen (pass writeOf (r :: v :: n :: b)) =
          seen' ++ Lower.before D (pass makeOf ws) seen' (pass writeOf b)) ?_ ?_
      · rw [h7]; unfold writeOf
        by_cases hr : isWrite r = true
        · rw [ite_eq_left hr, ite_eq_left hr]
          generalize b.getD 4 0 = x
          rw [List.cons_append, List.nil_append]
          rw [wp_ite]
          have hm' : ∀ hx : x < Prog.desk.TOKENS, _ := fun hx => is_made_eq D hs h he hn hx
          have ht := is_there_eq D (x := x) hq h4
          have hu : ∀ zs, Lower.before D (pass makeOf ws) seen (x :: zs) = if (pass makeOf ws).any (Lower.same D · x) ||
            seen.any (Lower.same D · x) || !decide (x < Prog.desk.TOKENS) then Lower.before D (pass makeOf ws) seen zs else
              x :: Lower.before D (pass makeOf ws) (seen ++ [x]) zs := fun _ => rfl
          rw [ht, hu]
          refine ⟨fun hc => ?_, fun hc => ?_⟩
          · obtain ⟨c1, c2, c3⟩ := hc
            rw [hm' c1] at c3
            rw [Bool.not_eq_true] at c2 c3
            build leaf_adds p _ x on h4 with x' q1 s1
            refine ⟨seen ++ [x], by rw [List.map_append, forest_append]; exact s1, ?_, ?_⟩
            · intro y h; rcases List.mem_append.1 h with h | h
              · exact hy y h
              · rw [List.mem_singleton.1 h]; exact c1
            have c4 : seen.any (Lower.same D · x) = false := by
              rw [List.any_eq_false] at c2 ⊢
              intro y hy h; exact c2 y hy (by unfold Lower.same at h; rw [Bool.and_eq_true] at h; exact h.2)
            rw [c3, c4, decide_eq_true c1, List.append_assoc]; rfl
          · refine ⟨seen, h4, hy, ?_⟩
            by_cases c1 : x < Prog.desk.TOKENS
            · have c2 : (pass makeOf ws).any (Lower.same D · x) = true ∨ seen.any (Lower.same D · x) = true := by
                by_cases c3 : (pass makeOf ws).any (Lower.same D · x) = true
                · exact .inl c3
                · right
                  rw [hm' c1] at hc
                  have c4 := Decidable.not_not.1 (fun c4 => hc ⟨c1, c4, c3⟩)
                  rw [List.any_eq_true] at c4 ⊢
                  obtain ⟨y, h, c5⟩ := c4
                  exact ⟨y, h, by unfold Lower.same; rw [c5, decide_eq_true (hy y h), decide_eq_true c1]; rfl⟩
              rw [ite_eq_left (by rcases c2 with c2 | c2 <;> rw [c2]; · rfl
                                  · rw [Bool.or_true]; rfl)]
            · rw [ite_eq_left (by rw [decide_eq_false c1, Bool.not_false, Bool.or_true])]
        · rw [ite_eq_right hr, ite_eq_right hr]
          rw [ite_eq_right (by omega)]
          exact ⟨seen, h4, hy, rfl⟩
      · rintro p' ⟨seen', h8, hy', h9⟩
        rw [ite_eq_right (by omega)]
        exact ⟨⟨seen', b, at_three h1, by dsimp only; omega, h3.2.2, h8, hy', h5.trans h9⟩, by dsimp only; omega⟩
  · rintro ⟨p, k⟩ ⟨seen, b, h1, h2, h3, h4, hy, h5⟩ hc
    have hk : ¬ k < e := of_decide_eq_false hc
    dsimp only at h1 h2 h4
    match b, h3 with
    | r :: v :: n :: b, h3 => simp only [len_cons] at h2; have := len_nonneg b; omega
    | [], _ =>
      tidy
      build close_adds _ 0 hm h4 on Since.start ho with x q2 s2
      intro _ h; cases h
      unfold Lower.state
      rw [h5]
      show Since o (Tree.node _ 0 ((seen ++ []).map Lower.name)).words _
      rw [List.append_nil]; exact s2
