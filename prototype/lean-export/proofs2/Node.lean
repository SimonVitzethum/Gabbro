import Print
/-! # The text of a tree, for the new translator

Ported from `proofs/Node.lean` (for the old translator) to the text the
new translator writes of the print crate: `node` stands under
`level'`/`step'` instead of `tie'`, calls are the let-match shape, and
`loop` is the `passes` loop of Base (its measure rule is `loop_wp` in
`Wp.lean`). The statement is the same: what `write` writes is the text
of the tree, in Spec's words.
-/
open Gab' Spec

theorem after_eq (xs : List Int) (lo hi : Int) :
    Prog.«.scratch-syntax/lean-export/crates/tree.tree».«after» xs lo hi =
      if hi - lo < 3 ∨ xs[lo + 2]! > hi - lo - 3 then
        .error Prog.«.scratch-syntax/lean-export/crates/tree.tree».«Trouble».«malformed»
      else .ok (lo + 3 + xs[lo + 2]!) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/tree.tree».«after»
  by_cases h1 : hi - lo < 3
  · simp only [h1, Gab'.body, Gab'.next, ite_true, true_or]
  · by_cases h2 : xs[lo + 2]! > hi - lo - 3 <;> simp only [h1, h2, Gab'.body, Gab'.next, ite_true, ite_false, or_true, or_false]

/-- The program finds the end of a tree. -/
theorem after_tree {xs : List Int} {i e : Int} {t : Tree} (h : At xs i t.words) (he : i + t.words.len ≤ e) :
    Prog.«.scratch-syntax/lean-export/crates/tree.tree».«after» xs i e = .ok (i + t.words.len) := by
  obtain ⟨r, v, ks⟩ := t
  obtain ⟨-, -, c, -⟩ := h.node
  have := len_nonneg (forest ks)
  rw [words_len] at *
  rw [after_eq, c]
  simp only [ite_eq_right (by omega : ¬(e - i < 3 ∨ (forest ks).len > e - i - 3))]
  congr 1; omega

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
      c + (forest b).len = e)
    (Prog.«.scratch-syntax/lean-export/crates/print.print».«nth» xs i e k) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«nth»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next, Gab'.wp_ret]
  refine Gab'.eachFlow_wp (fun j c => 0 ≤ j ∧ ∃ a b, ks = a ++ b ∧ (a.length : Int) = j ∧ At xs c (forest b) ∧
    c + (forest b).len = e) ⟨by omega, [], ks, rfl, rfl, h, he⟩ ?_ ?_
  · rintro j c hj _ ⟨_, a, b, h1, h2, h3, h4⟩
    cases b with
    | nil =>
      have hafter : Prog.«.scratch-syntax/lean-export/crates/tree.tree».«after» xs c e =
          .error Prog.«.scratch-syntax/lean-export/crates/tree.tree».«Trouble».«malformed» := by
        rw [after_eq, ite_eq_left (by have : (forest []).len = 0 := rfl; omega)]
      simp only [Gab'.wp_next, hafter, Gab'.wp_ret]
      intro c' hc'; cases hc'
    | cons t b =>
      have h5 := len_nonneg (forest b)
      unfold forest at h3 h4
      rw [len_append] at h4
      simp only [Gab'.wp_next]
      rw [after_tree h3.left (by omega)]
      simp only [Gab'.wp_go]
      exact ⟨by omega, a ++ [t], b, by rw [h1, List.append_assoc]; rfl, by
        rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega, h3.right, by omega⟩
  · rintro c ⟨_, h⟩ c' hc'; cases hc'
    rwa [show max 0 k = k by omega] at h

theorem all_cons {s : List Int} {n : Int} {t : Text} {ts : List Text} {x r : List Int} (ht : t n = some x)
    (hs : ts ≠ []) (hr : all s n ts = some r) : all s n (t :: ts) = some (x ++ s ++ r) := by
  cases ts with
  | nil => exact absurd rfl hs
  | cons t' ts => show (do some ((← t n) ++ s ++ (← all s n (t' :: ts)))) = _; rw [ht, hr]; rfl

/-- What `node` owes for the tree at `i`. -/
def NodeOwes (f : List (List Int) → Prog.«.scratch-syntax/lean-export/crates/print.print».«Names» →
    List Int → Int → Int → Int → Int → List Int → Int →
    Except Prog.«.scratch-syntax/lean-export/crates/tree.tree».«Trouble» Int × List Int) : Prop :=
  ∀ rows N xs i e d n p u, (∀ k : Int, 0 ≤ N.«start»[k]!) → 0 ≤ d → 0 ≤ n → 0 ≤ u → u ≤ p.len →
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

theorem node_owes (m : Nat) : NodeOwes ((Prog.«.scratch-syntax/lean-export/crates/print.print».«node».«level'» m).f'0) := by
  induction m with
  | zero =>
    intro rows N xs i e d n p u _ _ _ _ _
    exact ⟨fun _ _ _ => (by intro _ h; cases h), fun _ _ => (by intro _ h; cases h)⟩
  | succ m ih =>
    intro rows N xs i e d n p u hN hd hn h0 h1
    have e1 : (Prog.«.scratch-syntax/lean-export/crates/print.print».«node».«level'» (m + 1)).f'0 =
        Prog.«.scratch-syntax/lean-export/crates/print.print».«node».«step'»
          (Prog.«.scratch-syntax/lean-export/crates/print.print».«node».«level'» m) := rfl
    refine ⟨?_, fun he P => ?_⟩
    · rintro ⟨row, v, ks⟩ ht he
      rw [e1]
      unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«node».«step'»
      refine Gab'.body_of ?_
      simp only [Gab'.wp_next]
      rw [after_tree ht he]
      obtain ⟨hr, hv, -, hks⟩ := ht.node
      have hnx : i + 3 + (forest ks).len = i + (Tree.node row v ks).words.len := by rw [words_len]; omega
      generalize i + (Tree.node row v ks).words.len = nx at *
      simp only [Gab'.wp_go]
      by_cases hd0 : d = 0
      · rw [ite_eq_left hd0]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
      · rw [ite_eq_right hd0]; simp only [Gab'.wp_go]
        rw [hr]
        by_cases hrow : row ≥ (rows).len
        · rw [ite_eq_left hrow]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        · rw [ite_eq_right hrow]; simp only [Gab'.wp_go]
          unfold Spec.Tree.text
          rw [ite_eq_left (by omega)]
          generalize hK : texts rows (names N) ks = K
          generalize rows[row]! = pat
          have st := Page.start h0 h1
          simp only [Gab'.wp_ret]
          refine Gab'.loop_wp (m := fun (stt : Int × List Int × Int × Int) => pat.len - stt.1)
            (fun (stt : Int × List Int × Int × Int) => 0 ≤ stt.1 ∧ 0 ≤ stt.2.2.2 ∧
              ∃ s, Page p u s stt.2.2.1 stt.2.1 ∧ Filled (names N) v K pat n stt.1 stt.2.2.2 s)
            ⟨Int.le_refl 0, hn, [], st, fun r h => h⟩ ?_ ?_
          · rintro ⟨j, q, w, b⟩ ⟨j0, b0, s, st, hF⟩ hc
            dsimp only at hc; have hj : j < pat.len := of_decide_eq_true hc
            dsimp only at st j0 b0 hF
            have stlen := st.1
            have w0 := st.2.1
            have w1 : w ≤ q.len := st.1 ▸ st.2.2.1
            have hdrop := drop_cons j0 hj
            generalize pat[j]! = c at *
            simp only [Gab'.wp_next]
            by_cases hc10 : c = 10
            · subst hc10
              rw [ite_eq_left rfl]
              cases hline : Prog.«.scratch-syntax/lean-export/crates/print.print».«line» b q w with
              | mk r q' =>
                cases r with
                | error e => simp only []; intro u' hu'; cases hu'
                | ok v =>
                  have hw := line_wrote b q w w0 w1 v (by simp only [hline])
                  rw [hline] at hw; dsimp only at hw
                  obtain ⟨l', a', b', _, rfl, e'⟩ := hw
                  simp only [Gab'.wp_go]
                  refine ⟨⟨by dsimp only; omega, b0, _, ⟨l'.trans st.1, a', by dsimp only; omega, by
                    rw [e', st.2.2.2, List.append_assoc]⟩, hF.next fun r h => by rw [hdrop]; exact fill_line h⟩, by dsimp only; omega⟩
            · rw [ite_eq_right hc10]
              simp only [Gab'.wp_go]
              by_cases hc36 : c ≠ 36
              · rw [ite_eq_left hc36]
                cases hput : Prog.«.scratch-syntax/lean-export/crates/print.print».«put» c q w with
                | mk r q' =>
                  cases r with
                  | error e => simp only []; intro u' hu'; cases hu'
                  | ok v =>
                    have hw := put_wrote c q w w0 w1 v (by simp only [hput])
                    rw [hput] at hw; dsimp only at hw
                    obtain ⟨l', a', b', _, rfl, e'⟩ := hw
                    simp only []
                    refine ⟨⟨by dsimp only; omega, b0, _, ⟨l'.trans st.1, a', by dsimp only; omega, by
                      rw [e', st.2.2.2, List.append_assoc]⟩, hF.next fun r h => by rw [hdrop]; exact fill_letter hc10 hc36 h⟩, by dsimp only; omega⟩
              · have hc36' : c = 36 := by omega
                subst hc36'
                rw [ite_eq_right hc36]
                simp only [Gab'.wp_go]
                by_cases hj' : j + 1 = pat.len
                · rw [ite_eq_left hj']; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                · rw [ite_eq_right hj']; simp only [Gab'.wp_go]
                  rw [drop_cons (i := j + 1) (by omega) (by omega)] at hdrop
                  generalize pat[j + 1]! = code at *
                  -- `$>`
                  by_cases h62 : code = 62
                  · subst h62
                    rw [ite_eq_left rfl]
                    simp only [Gab'.wp_next]
                    by_cases hgt : b > 1000000
                    · rw [ite_eq_left hgt]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                    · rw [ite_eq_right hgt]; simp only [Gab'.wp_go, Gab'.wp_again]
                      exact ⟨⟨by omega, (show (0 : Int) ≤ b + 2 by omega), s, st, fun r h => hF r (by rw [hdrop, fill_further]; exact h)⟩, by omega⟩
                  · rw [ite_eq_right h62]; simp only [Gab'.wp_go]
                    -- `$<`
                    by_cases h60 : code = 60
                    · subst h60
                      rw [ite_eq_left rfl]
                      have hb : (if b ≥ 2 then b - 2 else 0) = max 0 (b - 2) := by split <;> omega
                      simp only [Gab'.wp_again]
                      rw [hb]
                      exact ⟨⟨by omega, (show (0 : Int) ≤ max 0 (b - 2) by omega), s, st, fun r h => hF r (by rw [hdrop, fill_back]; exact h)⟩, by omega⟩
                    · rw [ite_eq_right h60]; simp only [Gab'.wp_go]
                      -- `$[` and `$]`
                      by_cases h91 : code = 91 ∨ code = 93
                      · rw [ite_eq_left h91]
                        cases hput : Prog.«.scratch-syntax/lean-export/crates/print.print».«put»
                            (Prog.«.scratch-syntax/lean-export/crates/print.print».«brace» code) q w with
                        | mk r q' =>
                          cases r with
                          | error e => simp only []; intro u' hu'; cases hu'
                          | ok v =>
                            have hw := put_wrote (Prog.«.scratch-syntax/lean-export/crates/print.print».«brace» code) q w w0 w1 v (by simp only [hput])
                            rw [hput] at hw; dsimp only at hw
                            obtain ⟨l', a', b', _, rfl, e'⟩ := hw
                            simp only []
                            refine ⟨⟨by dsimp only; omega, b0, _, ⟨l'.trans st.1, a', by dsimp only; omega, by
                              rw [e', st.2.2.2, List.append_assoc]⟩, hF.next fun r hr => ?_⟩, by dsimp only; omega⟩
                            rw [hdrop]
                            rcases h91 with h | h <;> subst h
                            · rw [brace_eq]; simp only [ite_true]; exact fill_open hr
                            · rw [brace_eq]; simp only [ite_eq_right (by decide : ¬((93 : Int) = 91))]; exact fill_close hr
                      · rw [ite_eq_right h91]; simp only [Gab'.wp_go]
                        -- `$v` and `$q`
                        by_cases h118 : code = 118 ∨ code = 113
                        · rw [ite_eq_left h118]
                          cases hname : Prog.«.scratch-syntax/lean-export/crates/print.print».«name» N xs[i + 1]!
                              (Gab'.dec (code = 113)) q w with
                          | mk r q' =>
                            cases r with
                            | error e => simp only []; intro u' hu'; cases hu'
                            | ok v' =>
                              have hw := name_wrote N xs[i + 1]! (Gab'.dec (code = 113)) q w hN w0 w1 v' (by simp only [hname])
                              rw [hname] at hw; dsimp only at hw
                              obtain ⟨l', a', b', s', ⟨t, ht, hsplit⟩, e'⟩ := hw
                              rw [hv] at ht
                              simp only []
                              refine ⟨⟨by dsimp only; omega, b0, _, ⟨l'.trans st.1, a', by dsimp only; omega, by
                                rw [e', st.2.2.2, List.append_assoc]⟩, hF.next fun r hr => ?_⟩, by dsimp only; omega⟩
                              rw [hdrop, hsplit]
                              rcases h118 with h | h <;> subst h
                              · exact fill_name ht hr
                              · exact fill_parts ht hr
                        · rw [ite_eq_right h118]; simp only [Gab'.wp_go]
                          -- `$n`
                          by_cases h110 : code = 110
                          · subst h110
                            rw [ite_eq_left rfl]
                            cases hdec : Prog.«.scratch-syntax/lean-export/crates/print.print».«decimal» xs[i + 1]! 10 q w with
                            | mk r q' =>
                              cases r with
                              | error e => simp only []; intro u' hu'; cases hu'
                              | ok v' =>
                                have hw := decimal_wrote xs[i + 1]! 10 q w (by decide) w0 w1 v' (by simp only [hdec])
                                rw [hdec] at hw; dsimp only at hw
                                obtain ⟨l', a', b', _, ht, e'⟩ := hw
                                rw [hv] at ht
                                simp only []
                                refine ⟨⟨by dsimp only; omega, b0, _, ⟨l'.trans st.1, a', by dsimp only; omega, by
                                  rw [e', st.2.2.2, List.append_assoc]⟩, hF.next fun r hr => by rw [hdrop]; exact fill_number ht hr⟩, by dsimp only; omega⟩
                          · rw [ite_eq_right h110]; simp only [Gab'.wp_go]
                            -- `$1` to `$8`
                            by_cases h49 : 49 ≤ code ∧ code ≤ 56
                            · rw [ite_eq_left h49]
                              cases hnth : Prog.«.scratch-syntax/lean-export/crates/print.print».«nth» xs (i + 3) nx (code - 49) with
                              | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
                              | ok ch =>
                                obtain ⟨a, t', h1, h2, h3, h4⟩ := nth_finds hks hnx (k := code - 49) (by omega) ch hnth
                                have hself := ih rows N xs ch nx (d - 1) b q w hN (by omega) b0 w0 w1
                                simp only []
                                cases hsc : (Prog.«.scratch-syntax/lean-export/crates/print.print».«node».«level'» m).f'0
                                    rows N xs ch nx (d - 1) b q w with
                                | mk r q' =>
                                  cases r with
                                  | error e => simp only [Gab'.wp_next, Gab'.wp_go, hsc, Gab'.wp_ret]; intro u' hu'; cases hu'
                                  | ok v' =>
                                    simp only [Gab'.wp_next, hsc, Gab'.wp_go, Gab'.wp_again]
                                    cases t' with
                                    | nil =>
                                      have hn0 : (forest ([] : List Tree)).len = 0 := rfl
                                      have hw2 := hself.2 (by omega) (fun _ => False) v' (by simp only [hsc])
                                      obtain ⟨_, _, _, t, ht, _⟩ := hw2
                                      exact ht.elim
                                    | cons x t' =>
                                      have h5 := len_nonneg (forest t')
                                      unfold forest at h3 h4
                                      rw [len_append] at h4
                                      have hw2 := hself.1 x h3.left (by omega) v' (by simp only [hsc])
                                      rw [hsc] at hw2; dsimp only at hw2
                                      obtain ⟨l', a', b', t, ht, e'⟩ := hw2
                                      refine ⟨⟨by omega, b0, _, ⟨l'.trans st.1, a', by omega, by
                                        rw [e', st.2.2.2, List.append_assoc]⟩, hF.next fun r hr => ?_⟩, by omega⟩
                                      rw [hdrop]
                                      exact fill_child h49.1 h49.2 (by rw [← hK, h1, ← h2]; exact texts_get rows (names N) a t' x) ht hr
                            · rw [ite_eq_right h49]; simp only [Gab'.wp_go]
                              -- all children
                              by_cases hbad : ((((code ≠ 44 ∧ code ≠ 95) ∧ code ≠ 59) ∧ code ≠ 46) ∧ code ≠ 120) ∧ code ≠ 97
                              · rw [ite_eq_left hbad]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                              · rw [ite_eq_right hbad]
                                have hcode : code = 44 ∨ code = 95 ∨ code = 59 ∨ code = 46 ∨ code = 120 ∨ code = 97 := by omega
                                simp only [Gab'.wp_go]
                                refine Gab'.loop_wp (s := (q, w, i + 3)) (m := fun (stt : List Int × Int × Int) => nx - stt.2.2)
                                  (fun (stt : List Int × Int × Int) => ∃ (b' : List Tree) (t : List Int),
                                    Page p u (s ++ t) stt.2.1 stt.1 ∧ At xs stt.2.2 (forest b') ∧
                                    stt.2.2 + (forest b').len = nx ∧
                                    ∀ r, all (between code b) b (texts rows (names N) b') = some r →
                                      all (between code b) b K = some (t ++ r))
                                  ⟨ks, [], by rw [List.append_nil]; exact st, hks, hnx, fun r h => by rw [← hK]; exact h⟩ ?_ ?_
                                · rintro ⟨q', w', ch⟩ ⟨b', t, st', h3, h4, h5⟩ hc
                                  have h6 : ch < nx := of_decide_eq_true hc
                                  dsimp only at st'
                                  have stlen' := st'.1
                                  cases b' with
                                  | nil => have hn0 : (forest []).len = 0 := rfl; dsimp only at h4; omega
                                  | cons x b' =>
                                    have h7 := len_nonneg (forest b')
                                    have h8 := words_pos x
                                    simp only [forest, len_append] at h3 h4
                                    have hself := ih rows N xs ch nx (d - 1) b q' w' hN (by omega) b0 st'.2.1 (st'.1 ▸ st'.2.2.1)
                                    cases hsc : (Prog.«.scratch-syntax/lean-export/crates/print.print».«node».«level'» m).f'0
                                        rows N xs ch nx (d - 1) b q' w' with
                                    | mk r q1 =>
                                      cases r with
                                      | error e => simp only [Gab'.wp_next, hsc, Gab'.wp_ret]; intro u' hu'; cases hu'
                                      | ok v1 =>
                                        have hw1 := hself.1 x h3.left (by omega) v1 (by simp only [hsc])
                                        rw [hsc] at hw1; dsimp only at hw1
                                        obtain ⟨l1, a1, b1, t1, ht1, e1⟩ := hw1
                                        simp only [Gab'.wp_next, hsc, Gab'.wp_go]
                                        rw [after_tree h3.left (by omega)]
                                        simp only [Gab'.wp_go]
                                        by_cases h9 : ch + x.words.len < nx
                                        · rw [ite_eq_left h9]
                                          cases hgap : Prog.«.scratch-syntax/lean-export/crates/print.print».«gap» code b q1 v1 with
                                          | mk r q2 =>
                                            cases r with
                                            | error e => simp only []; intro u' hu'; cases hu'
                                            | ok v2 =>
                                              have hw2 := gap_wrote code b q1 v1 a1 (by omega) v2 (by simp only [hgap])
                                              rw [hgap] at hw2; dsimp only at hw2
                                              obtain ⟨l2, a2, b2, _, rfl, e2⟩ := hw2
                                              simp only []
                                              refine ⟨⟨b', t ++ t1 ++ between code b, by
                                                simp only [List.append_assoc]
                                                exact ⟨l2.trans (l1.trans st'.1), a2, by omega, by rw [e2, e1, st'.2.2.2, ← List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]⟩,
                                                h3.right, by omega, fun r hr => ?_⟩, by omega⟩
                                              rw [List.append_assoc, List.append_assoc, ← List.append_assoc t1]
                                              refine h5 _ (all_cons ht1 ?_ hr)
                                              cases b' with
                                              | nil =>
                                                have hn0 : (forest ([] : List Tree)).len = 0 := rfl
                                                omega
                                              | cons y b' => intro hnil; cases hnil
                                        · rw [ite_eq_right h9]
                                          simp only [Gab'.wp_go]
                                          refine ⟨⟨b', t ++ t1, by
                                            exact ⟨l1.trans st'.1, a1, by omega, by rw [e1, st'.2.2.2, ← List.append_assoc, List.append_assoc, List.append_assoc]⟩,
                                            h3.right, by omega, fun r hr => ?_⟩, by omega⟩
                                          cases b' with
                                          | cons y b' =>
                                            have h9' := words_pos y
                                            have h7' := len_nonneg (forest b')
                                            simp only [forest, len_append] at h4
                                            omega
                                          | nil =>
                                            cases hr
                                            rw [List.append_assoc, List.append_nil]
                                            exact h5 _ ht1
                                · rintro ⟨q', w', ch⟩ ⟨b', t, st', -, h4, h5⟩ hc
                                  have h6 : ¬ch < nx := of_decide_eq_false hc
                                  simp only []
                                  cases b' with
                                  | cons x b' =>
                                    have h8 := words_pos x
                                    have h7 := len_nonneg (forest b')
                                    simp only [forest, len_append] at h4
                                    omega
                                  | nil =>
                                    refine ⟨⟨by omega, b0, _, st', hF.next fun r hr => ?_⟩, by omega⟩
                                    rw [hdrop]
                                    exact fill_all hcode (by have hnil := h5 [] rfl; rwa [List.append_nil] at hnil) hr
          · rintro ⟨j, q, w, b⟩ ⟨j0, b0, s, st, hF⟩ hc
            dsimp only at hc; have hj : ¬j < pat.len := of_decide_eq_false hc
            refine st.ends ?_
            have hdropnil := hF [] (by
              dsimp only; rw [List.drop_eq_nil_iff.2 (by simp only [List.len] at hj; omega)]; unfold Spec.fill; rfl)
            rwa [List.append_nil] at hdropnil
    · -- e ≤ i: after fails at once
      have hafter : Prog.«.scratch-syntax/lean-export/crates/tree.tree».«after» xs i e =
          .error Prog.«.scratch-syntax/lean-export/crates/tree.tree».«Trouble».«malformed» := by
        rw [after_eq, ite_eq_left (by omega)]
      rw [e1]
      unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«node».«step'»
      refine Gab'.body_of ?_
      simp only [Gab'.wp_next, hafter, Gab'.wp_ret]
      intro u' hu'; cases hu'

theorem node_wrote : NodeOwes Prog.«.scratch-syntax/lean-export/crates/print.print».«node» :=
  fun rows N xs i e d n p u => node_owes _ rows N xs i e d n p u

/-- `write` puts the text of the tree behind what stands on the page. -/
theorem write_correct (rows : List (List Int)) (N : Prog.«.scratch-syntax/lean-export/crates/print.print».«Names»)
    (t : Tree) (p : List Int) (u : Int)
    (hN : ∀ k : Int, 0 ≤ N.«start»[k]!) (h0 : 0 ≤ u) (h1 : u ≤ p.len) :
    Wrote p u (fun s => t.text rows (names N) 0 = some s)
      (Prog.«.scratch-syntax/lean-export/crates/print.print».«write» rows N t.words p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«write»
  refine Gab'.body_of ?_
  have ht : At t.words 0 t.words := ⟨Int.le_refl 0, len_nonneg _, [], (List.append_nil _).symm⟩
  cases hwhole : Prog.«.scratch-syntax/lean-export/crates/tree.tree».«whole» t.words 0 t.words.len
      Prog.«.scratch-syntax/lean-export/crates/tree.tree».«DEEPEST» with
  | error e =>
    simp only [Gab'.wp_next, Gab'.wp_ret]
    intro u' hu'; cases hu'
  | ok _ =>
    simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_next]
    rw [after_tree ht (by omega)]
    simp only [Gab'.wp_go]
    rw [ite_eq_right (show ¬((0 + t.words.len : Int) ≠ t.words.len) by omega)]
    simp only [Gab'.wp_go]
    cases hnode : Prog.«.scratch-syntax/lean-export/crates/print.print».«node» rows N t.words 0 t.words.len
        Prog.«.scratch-syntax/lean-export/crates/tree.tree».«DEEPEST» 0 p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := (node_wrote rows N t.words 0 t.words.len
          Prog.«.scratch-syntax/lean-export/crates/tree.tree».«DEEPEST» 0 p u hN
          (by unfold Prog.«.scratch-syntax/lean-export/crates/tree.tree».«DEEPEST»; omega)
          (Int.le_refl 0) h0 h1).1 t ht (by omega) v (by simp only [hnode])
        rw [hnode] at hw; dsimp only at hw
        obtain ⟨l, a, b2, s, hs, e⟩ := hw
        simp only [Gab'.wp_go, Gab'.wp_ret]
        intro u' hu'; cases hu'
        exact ⟨l, a, b2, s, hs, e⟩
#print axioms write_correct
