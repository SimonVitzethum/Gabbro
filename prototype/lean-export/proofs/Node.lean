import Print
/-! # The text of a tree -/
open Gab' Spec

section
variable {N : Names} {v : Int} {K : List Text} {p r : List Int} {n : Int}

theorem fill_line (h : fill N v K p n = some r) : fill N v K (10 :: p) n = some (newline n ++ r) := by
  unfold fill; simp only [ite_true, h, Option.bind_eq_bind, Option.bind_some]

theorem fill_letter {c : Int} (h1 : c ≠ 10) (h2 : c ≠ 36) (h : fill N v K p n = some r) :
    fill N v K (c :: p) n = some ([c] ++ r) := by
  unfold fill
  simp only [h1, h2, ite_false, ne_eq, not_false_eq_true, ite_true, h, Option.bind_eq_bind, Option.bind_some,
    List.singleton_append]

theorem fill_further : fill N v K (36 :: 62 :: p) n = fill N v K p (n + 2) := rfl
theorem fill_back : fill N v K (36 :: 60 :: p) n = fill N v K p (max 0 (n - 2)) := rfl
theorem fill_open (h : fill N v K p n = some r) : fill N v K (36 :: 91 :: p) n = some ([123] ++ r) :=
  show (do some (123 :: (← fill N v K p n))) = _ by rw [h]; rfl
theorem fill_close (h : fill N v K p n = some r) : fill N v K (36 :: 93 :: p) n = some ([125] ++ r) :=
  show (do some (125 :: (← fill N v K p n))) = _ by rw [h]; rfl
theorem fill_name {t : List Int} (ht : N.name v = some t) (h : fill N v K p n = some r) :
    fill N v K (36 :: 118 :: p) n = some (t ++ r) :=
  show (do some ((← N.name v) ++ (← fill N v K p n))) = _ by rw [h, ht]; rfl
theorem fill_parts {t : List Int} (ht : N.name v = some t) (h : fill N v K p n = some r) :
    fill N v K (36 :: 113 :: p) n = some (parted t ++ r) :=
  show (do some (parted (← N.name v) ++ (← fill N v K p n))) = _ by rw [h, ht]; rfl
theorem fill_number {t : List Int} (ht : decimal 10 v = some t) (h : fill N v K p n = some r) :
    fill N v K (36 :: 110 :: p) n = some (t ++ r) :=
  show (do some ((← decimal 10 v) ++ (← fill N v K p n))) = _ by rw [h, ht]; rfl

theorem fill_child {d : Int} {T : Text} {t : List Int} (h1 : 49 ≤ d) (h2 : d ≤ 56) (hT : K[(d - 49).toNat]? = some T)
    (ht : T n = some t) (h : fill N v K p n = some r) : fill N v K (36 :: d :: p) n = some (t ++ r) := by
  conv => lhs; unfold fill
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only
  iterate 7 rw [ite_eq_right (by omega)]
  rw [ite_eq_left ⟨h1, h2⟩, hT]
  simp only [ht, h, Option.bind_eq_bind, Option.bind_some]

theorem fill_all {d : Int} {t : List Int} (hd : d = 44 ∨ d = 95 ∨ d = 59 ∨ d = 46 ∨ d = 120 ∨ d = 97)
    (ht : all (between d n) n K = some t) (h : fill N v K p n = some r) : fill N v K (36 :: d :: p) n = some (t ++ r) := by
  conv => lhs; unfold fill
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only
  iterate 8 rw [ite_eq_right (by omega)]
  rw [ite_eq_left hd]
  simp only [ht, h, Option.bind_eq_bind, Option.bind_some]
end

theorem texts_get (rows : List (List Int)) (N : Names) (a b : List Tree) (t : Tree) :
    (texts rows N (a ++ t :: b))[a.length]? = some (t.text rows N) := by
  induction a with
  | nil => rfl
  | cons x a ih => exact ih

/-- What a call without a page owes. -/
def Gives {τ β : Type} (P : β → Prop) (r : Except τ β) : Prop := ∀ c, r = .ok c → P c

/-- The program finds child `k`, or stands behind the last one. -/
theorem nth_finds {xs : List Int} {i e k : Int} {ks : List Tree} (h : At xs i (forest ks)) (he : i + (forest ks).len = e)
    (hk : 0 ≤ k) : Gives (fun c => ∃ a b, ks = a ++ b ∧ (a.length : Int) = k ∧ At xs c (forest b) ∧
      c + (forest b).len = e) (Prog.print.nth xs i e k) := by
  unfold Prog.print.nth
  refine body_of ?_
  tidy
  refine eachFlow_wp (fun j c => 0 ≤ j ∧ ∃ a b, ks = a ++ b ∧ (a.length : Int) = j ∧ At xs c (forest b) ∧
    c + (forest b).len = e) ⟨by omega, [], ks, rfl, rfl, h, he⟩ ?_ ?_
  · rintro j c hj _ ⟨_, a, b, h1, h2, h3, h4⟩
    cases b with
    | nil =>
      have : Prog.tree.after xs c e = .error .malformed := by
        unfold Prog.tree.after
        rw [ite_eq_left (by have : (forest []).len = 0 := rfl; omega)]; rfl
      rw [this]; intro _ h; cases h
    | cons t b =>
      have h5 := len_nonneg (forest b)
      unfold forest at h3 h4
      rw [len_append] at h4
      rw [after_tree h3.left (by omega)]
      exact ⟨by omega, a ++ [t], b, by rw [h1, List.append_assoc]; rfl, by
        rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega, h3.right, by omega⟩
  · rintro c ⟨_, h⟩ c' hc; cases hc
    rwa [show max 0 k = k by omega] at h

theorem all_cons {s : List Int} {n : Int} {t : Text} {ts : List Text} {x r : List Int} (ht : t n = some x)
    (hs : ts ≠ []) (hr : all s n ts = some r) : all s n (t :: ts) = some (x ++ s ++ r) := by
  cases ts with
  | nil => exact absurd rfl hs
  | cons t' ts => show (do some ((← t n) ++ s ++ (← all s n (t' :: ts)))) = _; rw [ht, hr]; rfl

/-- What `node` owes for the tree at `i`. -/
def NodeOwes (f : List (List Int) → Prog.print.Names → List Int → Int → Int → Int → Int → List Int → Int →
    Except Prog.tree.Trouble Int × List Int) : Prop :=
  ∀ rows N xs i e d n p u, (∀ k : Int, 0 ≤ N.start[k]!) → 0 ≤ d → 0 ≤ n → 0 ≤ u → u ≤ p.len →
    (∀ t : Tree, At xs i t.words → i + t.words.len ≤ e →
      Wrote p u (fun s => t.text rows (names N) n = some s) (f rows N xs i e d n p u)) ∧
    (e ≤ i → ∀ P, Wrote p u P (f rows N xs i e d n p u))

/-- What is written so far, `s`, is the text of the pattern up to place `i`, however it goes on. -/
def Filled (N : Names) (v : Int) (K : List Text) (pat : List Int) (n0 i n : Int) (s : List Int) : Prop :=
  ∀ r, fill N v K (pat.drop i.toNat) n = some r → fill N v K pat n0 = some (s ++ r)

theorem Filled.next {N : Names} {v : Int} {K : List Text} {pat : List Int} {n0 i j n m : Int} {s t : List Int}
    (h : Filled N v K pat n0 i n s)
    (hf : ∀ r, fill N v K (pat.drop j.toNat) m = some r → fill N v K (pat.drop i.toNat) n = some (t ++ r)) :
    Filled N v K pat n0 j m (s ++ t) := fun r hr => by rw [List.append_assoc]; exact h _ (hf r hr)

theorem drop_cons {xs : List Int} {i : Int} (h0 : 0 ≤ i) (h1 : i < xs.len) :
    xs.drop i.toNat = xs[i]! :: xs.drop (i + 1).toNat := by
  have h3 : i.toNat < xs.length := by simp only [List.len] at h1; omega
  rw [List.drop_eq_getElem_cons h3, show (i + 1).toNat = i.toNat + 1 by omega, get_eq _ h0, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h3]; rfl

theorem node_owes (m : Nat) : NodeOwes (Prog.print.node.tie' m) := by
  induction m with
  | zero => intro rows N xs i e d n p u _ _ _ _ _; exact ⟨fun _ _ _ => (by intro _ h; cases h), fun _ _ => (by intro _ h; cases h)⟩
  | succ m ih =>
    intro rows N xs i e d n p u hN hd hn h0 h1
    refine ⟨?_, fun he P => ?_⟩
    case refine_2 =>
      have : Prog.tree.after xs i e = .error .malformed := by
        unfold Prog.tree.after; rw [ite_eq_left (by omega)]; rfl
      unfold Prog.print.node.tie'
      refine body_of ?_
      rw [this]; intro _ h; cases h
    rintro ⟨row, v, ks⟩ ht he
    unfold Prog.print.node.tie'
    refine body_of ?_
    rw [after_tree ht he]
    obtain ⟨hr, hv, -, hks⟩ := ht.node
    have hnx : i + 3 + (forest ks).len = i + (Tree.node row v ks).words.len := by rw [words_len]; omega
    generalize i + (Tree.node row v ks).words.len = nx at *
    tidy
    rw [hr, hv, wp_ite]
    refine ⟨fun _ => ?_, fun hd0 => ?_⟩
    · intro _ h; cases h
    rw [wp_ite]
    refine ⟨fun _ => ?_, fun hrow => ?_⟩
    · intro _ h; cases h
    unfold Tree.text
    rw [ite_eq_left (by omega)]
    generalize hK : texts rows (names N) ks = K
    generalize rows[row]! = pat
    have st := Page.start h0 h1
    tidy
    refine loop_wp (fun (st : Int × Int × List Int × Int) => 0 ≤ st.1 ∧ 0 ≤ st.2.2.2 ∧
        ∃ s, Page p u s st.2.1 st.2.2.1 ∧ Filled (names N) v K pat n st.1 st.2.2.2 s)
      ⟨Int.le_refl 0, hn, [], st, fun r h => h⟩ ?_ ?_
    case refine_2 =>
      rintro ⟨j, w, q, b⟩ ⟨j0, b0, s, st, hF⟩ hc
      have hj : ¬ j < pat.len := of_decide_eq_false hc
      refine st.ends ?_
      have := hF [] (by
        dsimp only; rw [List.drop_eq_nil_iff.2 (by simp only [List.len] at hj; omega)]; unfold fill; rfl)
      rwa [List.append_nil] at this
    rintro ⟨j, w, q, b⟩ ⟨j0, b0, s, st, hF⟩ hc
    have hj : j < pat.len := of_decide_eq_true hc
    dsimp only at j0 b0 st hF
    have w0 := st.2.1
    have w1 : w ≤ q.len := st.1 ▸ st.2.2.1
    have hdrop := drop_cons j0 hj
    generalize pat[j]! = c at *
    tidy
    rw [wp_ite]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · subst hc
      call line_wrote b q w w0 w1 on st with w' q' t rfl st'
      exact ⟨⟨by omega, b0, _, st', hF.next fun r h => by rw [hdrop]; exact fill_line h⟩, by omega⟩
    rw [wp_ite]
    refine ⟨fun hc' => ?_, fun hc' => ?_⟩
    · call put_wrote c q w w0 w1 on st with w' q' t rfl st'
      exact ⟨⟨by omega, b0, _, st', hF.next fun r h => by rw [hdrop]; exact fill_letter hc hc' h⟩, by omega⟩
    rw [Decidable.not_not] at hc'; subst hc'
    rw [wp_ite]
    refine ⟨fun _ => ?_, fun hj' => ?_⟩
    · intro _ h; cases h
    rw [drop_cons (i := j + 1) (by omega) (by omega)] at hdrop
    generalize pat[j + 1]! = c at *
    -- `$>`
    rw [wp_ite]
    refine ⟨fun h => ?_, fun h62 => ?_⟩
    · subst h
      rw [wp_ite]
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · intro _ h; cases h
      exact ⟨⟨by omega, by dsimp only; omega, s, st, fun r h => hF r (by rw [hdrop, fill_further]; exact h)⟩, by
        dsimp only; omega⟩
    -- `$<`
    rw [wp_ite]
    refine ⟨fun h => ?_, fun h60 => ?_⟩
    · subst h
      have hb : (if b >= 2 then b - 2 else 0) = max 0 (b - 2) := by split <;> omega
      tidy
      rw [hb]
      exact ⟨⟨by omega, by omega, s, st, fun r h => hF r (by rw [hdrop, fill_back]; exact h)⟩, by omega⟩
    -- `$[` and `$]`
    rw [wp_ite]
    refine ⟨fun h => ?_, fun h91 => ?_⟩
    · call put_wrote (Prog.print.brace c) q w w0 w1 on st with w' q' t rfl st'
      refine ⟨⟨by omega, b0, _, st', hF.next fun r hr => ?_⟩, by omega⟩
      rw [hdrop]
      rcases h with h | h <;> subst h
      · exact fill_open hr
      · exact fill_close hr
    -- `$v` and `$q`
    rw [wp_ite]
    refine ⟨fun h => ?_, fun h118 => ?_⟩
    · call name_wrote N v (Gab'.dec (c = 113)) q w hN w0 w1 on st with w' q' t ⟨t, ht, rfl⟩ st'
      refine ⟨⟨by omega, b0, _, st', hF.next fun r hr => ?_⟩, by omega⟩
      rw [hdrop]
      rcases h with h | h <;> subst h
      · exact fill_name ht hr
      · exact fill_parts ht hr
    -- `$n`
    rw [wp_ite]
    refine ⟨fun h => ?_, fun h110 => ?_⟩
    · subst h
      call decimal_wrote v 10 q w (by decide) w0 w1 on st with w' q' t ht st'
      exact ⟨⟨by omega, b0, _, st', hF.next fun r hr => by rw [hdrop]; exact fill_number ht hr⟩, by omega⟩
    -- `$1` to `$8`
    rw [wp_ite]
    refine ⟨fun h => ?_, fun h49 => ?_⟩
    · have hc := nth_finds hks hnx (k := c - 49) (by omega)
      rcases hr : Prog.print.nth xs (i + 3) nx (c - 49) with e' | ch
      · intro _ h; cases h
      obtain ⟨a, t', h1, h2, h3, h4⟩ := hc ch hr
      have hself := ih rows N xs ch nx (d - 1) b q w hN (by omega) b0 w0 w1
      cases t' with
      | nil =>
        have h5 : (forest []).len = 0 := rfl
        call hself.2 (by omega) (fun _ => False) on st with w' q' t h st'
        exact h.elim
      | cons x t' =>
        have h5 := len_nonneg (forest t')
        unfold forest at h3 h4
        rw [len_append] at h4
        call hself.1 x h3.left (by omega) on st with w' q' t ht st'
        refine ⟨⟨by omega, b0, _, st', hF.next fun r hr => ?_⟩, by omega⟩
        rw [hdrop]
        exact fill_child h.1 h.2 (by rw [← hK, h1, ← h2]; exact texts_get rows (names N) a t' x) ht hr
    -- all children
    rw [wp_ite]
    refine ⟨fun _ => ?_, fun hcode => ?_⟩
    · intro _ h; cases h
    have hcode : c = 44 ∨ c = 95 ∨ c = 59 ∨ c = 46 ∨ c = 120 ∨ c = 97 := by omega
    tidy
    refine loop_wp (fun (st : Int × List Int × Int) => ∃ (b' : List Tree) (t : List Int), Page p u (s ++ t) st.1 st.2.1 ∧
        At xs st.2.2 (forest b') ∧ st.2.2 + (forest b').len = nx ∧
        ∀ r, all (between c b) b (texts rows (names N) b') = some r → all (between c b) b K = some (t ++ r))
      ⟨ks, [], by rw [List.append_nil]; exact st, hks, hnx, fun r h => by rw [← hK]; exact h⟩ ?_ ?_
    case refine_2 =>
      rintro ⟨w', q', ch⟩ ⟨b', t, st', -, h4, h5⟩ hc
      have h6 : ¬ ch < nx := of_decide_eq_false hc
      dsimp only at h4 st'
      cases b' with
      | cons x b' => have := words_pos x; have := len_nonneg (forest b'); unfold forest at h4; rw [len_append] at h4; omega
      | nil =>
        refine ⟨⟨by omega, b0, _, st', hF.next fun r hr => ?_⟩, by omega⟩
        rw [hdrop]
        exact fill_all hcode (by have := h5 [] rfl; rwa [List.append_nil] at this) hr
    rintro ⟨w', q', ch⟩ ⟨b', t, st', h3, h4, h5⟩ hc
    have h6 : ch < nx := of_decide_eq_true hc
    dsimp only at st' h3 h4 h5
    cases b' with
    | nil => have : (forest []).len = 0 := rfl; omega
    | cons x b' =>
      have h7 := len_nonneg (forest b')
      have h8 := words_pos x
      unfold forest at h3 h4
      rw [len_append] at h4
      have hself := ih rows N xs ch nx (d - 1) b q' w' hN (by omega) b0 st'.2.1 (st'.1 ▸ st'.2.2.1)
      call hself.1 x h3.left (by omega) on st' with w1 q1 t1 ht st1
      rw [after_tree h3.left (by omega)]
      tidy
      rw [wp_ite]
      refine ⟨fun h9 => ?_, fun h9 => ?_⟩
      · call gap_wrote c b q1 w1 st1.2.1 (st1.1 ▸ st1.2.2.1) on st1 with w2 q2 t2 rfl st2
        refine ⟨⟨b', t ++ t1 ++ between c b, by simpa only [List.append_assoc] using st2, h3.right, by omega, fun r hr => ?_⟩, by omega⟩
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc t1]
        refine h5 _ (all_cons ht ?_ hr)
        cases b' with
        | nil => have : (forest []).len = 0 := rfl; omega
        | cons y b' => intro h; cases h
      · tidy
        refine ⟨⟨b', t ++ t1, by simpa only [List.append_assoc] using st1, h3.right, by omega, fun r hr => ?_⟩, by omega⟩
        cases b' with
        | cons y b' => have := words_pos y; have := len_nonneg (forest b'); unfold forest at h7 h4; rw [len_append] at h4; omega
        | nil => cases hr; rw [List.append_assoc, List.append_nil]; exact h5 _ ht

theorem node_wrote : NodeOwes Prog.print.node := fun rows N xs i e d n p u => node_owes _ rows N xs i e d n p u

/-- `write` puts the text of the tree behind what stands on the page. -/
theorem write_correct (rows : List (List Int)) (N : Prog.print.Names) (t : Tree) (p : List Int) (u : Int)
    (hN : ∀ k : Int, 0 ≤ N.start[k]!) (h0 : 0 ≤ u) (h1 : u ≤ p.len) :
    Wrote p u (fun s => t.text rows (names N) 0 = some s) (Prog.print.write rows N t.words p u) := by
  unfold Prog.print.write
  refine body_of ?_
  have ht : At t.words 0 t.words := ⟨Int.le_refl 0, len_nonneg _, [], (List.append_nil _).symm⟩
  rcases Prog.tree.whole t.words 0 t.words.len Prog.tree.DEEPEST with e | ⟨⟩
  · intro _ h; cases h
  tidy
  rw [after_tree ht (by omega)]
  tidy
  rw [wp_ite]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · intro _ h; cases h
  call (node_wrote rows N t.words 0 t.words.len Prog.tree.DEEPEST 0 p u hN (by decide) (Int.le_refl 0) h0 h1).1 t ht
    (by omega) on Page.start h0 h1 with v q s hs st
  exact st.ends hs
#print axioms write_correct
