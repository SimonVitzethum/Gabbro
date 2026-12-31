import Base
import Floats
import Scalars
import self
import Wp
import Spec
import Words
import Print
import PageSpec

/-! # The small functions of the page crate, proved

As `Print.lean` for the print crate, over the page crate's named
functions (`page.page.put` and f.): what each writes on the page,
behind the places already written. The texts are PageSpec's. The
tree engine (`node`, `write`) is in `PageNode.lean`.
-/
open Gab' Spec PageSpec

theorem page_put_eq (c : Int) (p : List Int) (u : Int) :
    Prog.«.scratch-syntax/lean-export/crates/page.page».«put» c p u =
      if u = p.len then ((.error Prog.«.scratch-syntax/lean-export/crates/tree.tree».Trouble.full), p)
      else ((.ok (u + 1)), Gab'.set p u c) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«put»
  by_cases he : u = p.len
  · simp only [he, Gab'.body, Gab'.next, ite_true]
  · simp only [he, Gab'.body, Gab'.next, ite_false]

theorem page_put_wrote (c : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = [c]) (Prog.«.scratch-syntax/lean-export/crates/page.page».«put» c p u) := by
  intro u' hu'
  rw [page_put_eq] at hu'
  by_cases he : u = p.len
  · rw [ite_eq_left he] at hu'; cases hu'
  · rw [ite_eq_right he] at hu'
    have hu1 : u' = u + 1 := by cases hu'; rfl
    rw [page_put_eq, ite_eq_right he, hu1]
    exact ⟨set_len .., by omega, by omega, _, rfl, upto_set p c h0 (by omega)⟩

theorem page_brace_eq (c : Int) :
    Prog.«.scratch-syntax/lean-export/crates/page.page».«brace» c = if c = 91 then 123 else 125 := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«brace»
  by_cases hc : c = 91 <;> simp only [hc, Gab'.body, Gab'.next, ite_true, ite_false]

theorem page_line_wrote (indent : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = 10 :: List.replicate indent.toNat 32)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«line» indent p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«line»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 10 p u with
  | mk r q =>
    cases r with
    | error e => intro u' hu'; cases hu'
    | ok v =>
      have hw := page_put_wrote 10 p u h0 h v (by simp only [hput])
      rw [hput] at hw; dsimp only at hw
      obtain ⟨l, a, b, _, rfl, e⟩ := hw
      simp only [Gab'.wp_go, Gab'.wp_ret]
      refine Gab'.eachFlow_wp (fun i (st : List Int × Int) => 0 ≤ i ∧ st.1.len = p.len ∧ 0 ≤ st.2 ∧ st.2 ≤ p.len ∧
        upto st.1 st.2 = upto p u ++ 10 :: List.replicate i.toNat 32)
        ⟨by omega, l, a, b, e⟩ ?_ ?_
      · rintro i ⟨q, v⟩ hi _ ⟨_, l, a, b, e⟩
        dsimp only at l a b e
        simp only [Gab'.wp_next]
        cases hput32 : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 32 q v with
        | mk r q' =>
          cases r with
          | error e => intro u' hu'; cases hu'
          | ok v' =>
            have hw := page_put_wrote 32 q v a (by omega) v' (by simp only [hput32])
            rw [hput32] at hw; dsimp only at hw
            obtain ⟨l', a', b', _, rfl, e'⟩ := hw
            simp only [Gab'.wp_go]
            refine ⟨by omega, l'.trans l, a', by omega, ?_⟩
            rw [e', e, show (i + 1).toNat = i.toNat + 1 by omega, List.replicate_succ', List.append_assoc]; rfl
      · rintro ⟨q, v⟩ ⟨_, l, a, b, e⟩
        rw [show (max 0 indent).toNat = indent.toNat by omega] at e
        intro u' hu'; cases hu'
        exact ⟨l, a, b, _, rfl, e⟩

theorem page_digits_wrote (m : Nat) : ∀ (n d : Int) (p : List Int) (u : Int), 0 ≤ d → 0 ≤ u → u ≤ p.len →
    Wrote p u (fun s => Spec.decimal d.toNat n = some s)
      ((Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal».«level'» m).f'0 n d p u) := by
  induction m with
  | zero =>
    intro n d p u _ _ _ u' h; cases h
  | succ m ih =>
    intro n d p u hd h0 h
    have e : (Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal».«level'» (m + 1)).f'0 =
        Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal».«step'»
          (Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal».«level'» m) := rfl
    rw [e]
    unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal».«step'»
    refine Gab'.body_of ?_
    simp only [Gab'.wp_next]
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0]
      simp only [Gab'.wp_ret]
      intro u' hu'; cases hu'
    · rw [ite_eq_right hd0]
      simp only [Gab'.wp_go]
      by_cases hn : n ≥ 10
      · rw [ite_eq_left hn]
        cases hself : (Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal».«level'» m).f'0 (n / 10) (d - 1) p u with
        | mk r q =>
          cases r with
          | error e => simp only [hself, Gab'.wp_ret]; intro u' hu'; cases hu'
          | ok v =>
            have hw := ih (n / 10) (d - 1) p u (by omega) h0 h v (by simp only [hself])
            rw [hself] at hw; dsimp only at hw
            obtain ⟨l, a, b, s, hs, e⟩ := hw
            simp only [Gab'.wp_go, Gab'.wp_next]
            simp only [hself, Gab'.wp_go]
            cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» (48 + n % 10) q v with
            | mk r q' =>
              cases r with
              | error e => intro u' hu'; cases hu'
              | ok v' =>
                have hw2 := page_put_wrote (48 + n % 10) q v a (by omega) v' (by simp only [hput])
                rw [hput] at hw2; dsimp only at hw2
                obtain ⟨l2, a2, b2, _, rfl, e2⟩ := hw2
                simp only [Gab'.wp_go, Gab'.wp_ret]
                intro u' hu'; cases hu'
                refine ⟨l2.trans l, a2, by omega, s ++ [48 + n % 10], ?_, by rw [e2, e, List.append_assoc]⟩
                rw [show d.toNat = (d - 1).toNat + 1 by omega]
                unfold Spec.decimal
                rw [ite_eq_right (by omega), hs]; rfl
      · rw [ite_eq_right hn]
        simp only [Gab'.wp_go]
        cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» (48 + n % 10) p u with
        | mk r q =>
          cases r with
          | error e => intro u' hu'; cases hu'
          | ok v =>
            have hw := page_put_wrote (48 + n % 10) p u h0 h v (by simp only [hput])
            rw [hput] at hw; dsimp only at hw
            obtain ⟨l, a, b, _, rfl, e⟩ := hw
            simp only [Gab'.wp_go, Gab'.wp_ret]
            intro u' hu'; cases hu'
            refine ⟨l, a, by omega, [48 + n % 10], ?_, e⟩
            rw [show d.toNat = (d - 1).toNat + 1 by omega]
            unfold Spec.decimal
            rw [ite_eq_left (by omega)]

theorem page_decimal_wrote (n d : Int) (p : List Int) (u : Int) (hd : 0 ≤ d) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => Spec.decimal d.toNat n = some s)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal» n d p u) :=
  page_digits_wrote _ n d p u hd h0 h

theorem page_all_wrote (s p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = s) (Prog.«.scratch-syntax/lean-export/crates/page.page».«all» s p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«all»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next, Gab'.wp_ret]
  refine Gab'.eachFlow_wp (fun i (st : List Int × Int) => 0 ≤ i ∧ i ≤ s.len ∧ st.1.len = p.len ∧ 0 ≤ st.2 ∧
    st.2 ≤ p.len ∧ upto st.1 st.2 = upto p u ++ s[((0 : Int), i)]!)
    ⟨by omega, len_nonneg s, rfl, h0, h, by rw [slice_empty _ (Int.le_refl 0)]; exact (List.append_nil _).symm⟩ ?_ ?_
  · rintro i ⟨q, v⟩ hi hi' ⟨_, _, l, a, b, e⟩
    dsimp only at l a b e
    simp only [Gab'.wp_next]
    cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» s[i]! q v with
    | mk r q' =>
    cases r with
    | error e => intro u' hu'; cases hu'
    | ok v' =>
      have hw := page_put_wrote s[i]! q v a (by omega) v' (by simp only [hput])
      rw [hput] at hw; dsimp only at hw
      obtain ⟨l', a', b', _, rfl, e'⟩ := hw
      simp only [Gab'.wp_go]
      refine ⟨by omega, by omega, l'.trans l, a', by omega, ?_⟩
      rw [e', e, slice_succ s (Int.le_refl 0) hi hi', List.append_assoc]
  · rintro ⟨q, v⟩ ⟨_, _, l, a, b, e⟩
    rw [show max 0 s.len = s.len by have := len_nonneg s; omega, slice_all] at e
    intro u' hu'; cases hu'
    exact ⟨l, a, b, _, rfl, e⟩


theorem hexdigits_wrote (m : Nat) : ∀ (x many : Int) (p : List Int) (u : Int), 0 ≤ many → 0 ≤ u → u ≤ p.len →
    Wrote p u (fun s => s = PageSpec.hexs many.toNat x)
      ((Prog.«.scratch-syntax/lean-export/crates/page.page».«sixteens».«level'» m).f'0 x many p u) := by
  induction m with
  | zero =>
    intro x many p u _ _ _ u' h; cases h
  | succ m ih =>
    intro x many p u hm h0 h
    have e1 : (Prog.«.scratch-syntax/lean-export/crates/page.page».«sixteens».«level'» (m + 1)).f'0 =
        Prog.«.scratch-syntax/lean-export/crates/page.page».«sixteens».«step'»
          (Prog.«.scratch-syntax/lean-export/crates/page.page».«sixteens».«level'» m) := rfl
    rw [e1]
    unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«sixteens».«step'»
    refine Gab'.body_of ?_
    simp only [Gab'.wp_next]
    by_cases hm0 : many = 0
    · rw [ite_eq_left hm0]; simp only [Gab'.wp_ret]
      intro u' hu'; cases hu'
      exact ⟨rfl, h0, h, _, by rw [hm0]; rfl, (List.append_nil _).symm⟩
    · rw [ite_eq_right hm0]; simp only [Gab'.wp_go]
      cases hself : (Prog.«.scratch-syntax/lean-export/crates/page.page».«sixteens».«level'» m).f'0 (x / 16) (many - 1) p u with
      | mk r q =>
        cases r with
        | error e => simp only [hself, Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := ih (x / 16) (many - 1) p u (by omega) h0 h v (by simp only [hself])
          rw [hself] at hw; dsimp only at hw
          obtain ⟨l, a, b2, s, hs, e⟩ := hw
          simp only [hself, Gab'.wp_go]
          by_cases hd : x % 16 < 10
          · rw [ite_eq_left hd]
            cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» (48 + x % 16) q v with
            | mk r q' =>
              cases r with
              | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
              | ok v' =>
                have hw2 := page_put_wrote (48 + x % 16) q v a (by omega) v' (by simp only [hput])
                rw [hput] at hw2; dsimp only at hw2
                obtain ⟨l2, a2, b2', _, rfl, e2⟩ := hw2
                simp only [Gab'.wp_ret]
                intro u' hu'; cases hu'
                refine ⟨l2.trans l, a2, by omega, s ++ [48 + x % 16], ?_, by rw [e2, e, List.append_assoc]⟩
                have hhex : PageSpec.hexs many.toNat x = PageSpec.hexs (many - 1).toNat (x / 16) ++
                    [if x % 16 < 10 then 48 + x % 16 else 87 + x % 16] := by
                  rw [show many.toNat = (many - 1).toNat + 1 by omega]; rfl
                rw [hs, hhex, ite_eq_left hd]
          · rw [ite_eq_right hd]; simp only [Gab'.wp_go]
            cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» (87 + x % 16) q v with
            | mk r q' =>
              cases r with
              | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
              | ok v' =>
                have hw2 := page_put_wrote (87 + x % 16) q v a (by omega) v' (by simp only [hput])
                rw [hput] at hw2; dsimp only at hw2
                obtain ⟨l2, a2, b2', _, rfl, e2⟩ := hw2
                simp only [Gab'.wp_go, Gab'.wp_ret]
                intro u' hu'; cases hu'
                refine ⟨l2.trans l, a2, by omega, s ++ [87 + x % 16], ?_, by rw [e2, e, List.append_assoc]⟩
                have hhex : PageSpec.hexs many.toNat x = PageSpec.hexs (many - 1).toNat (x / 16) ++
                    [if x % 16 < 10 then 48 + x % 16 else 87 + x % 16] := by
                  rw [show many.toNat = (many - 1).toNat + 1 by omega]; rfl
                rw [hs, hhex, ite_eq_right hd]

theorem page_sixteens_wrote (x many : Int) (p : List Int) (u : Int) (hm : 0 ≤ many) (_hm8 : many ≤ 8)
    (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => s = PageSpec.hexs many.toNat x)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«sixteens» x many p u) :=
  hexdigits_wrote _ x many p u hm h0 h

theorem page_letters_wrote (N : PNames) (which : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = lettersText N which)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N which p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«letters»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  cases hall : Prog.«.scratch-syntax/lean-export/crates/page.page».«all»
      (Prog.«.scratch-syntax/lean-export/crates/program.program».«text_of» N.«p» which) p u with
  | mk r q =>
    cases r with
    | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
    | ok v =>
      have hw := page_all_wrote (Prog.«.scratch-syntax/lean-export/crates/program.program».«text_of» N.«p» which) p u h0 h v (by simp only [hall])
      rw [hall] at hw; dsimp only at hw
      obtain ⟨l, a, b2, _, rfl, e⟩ := hw
      simp only [Gab'.wp_go]
      by_cases ht : ((Prog.«.scratch-syntax/lean-export/crates/program.program».«text_of» N.«p» which = [98, 101, 108, 111, 119]) ∨
          (Prog.«.scratch-syntax/lean-export/crates/program.program».«text_of» N.«p» which = [114, 101, 99])) ∨
          (Prog.«.scratch-syntax/lean-export/crates/program.program».«text_of» N.«p» which = [109, 107])
      · rw [ite_eq_left ht]
        cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 39 q v with
        | mk r q' =>
          cases r with
          | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
          | ok v' =>
            have hw2 := page_put_wrote 39 q v a (by omega) v' (by simp only [hput])
            rw [hput] at hw2; dsimp only at hw2
            obtain ⟨l2, a2, b2', _, rfl, e2⟩ := hw2
            simp only [Gab'.wp_ret]
            intro u' hu'; cases hu'
            refine ⟨l2.trans l, a2, by omega, _, ?_, by rw [e2, e, List.append_assoc]⟩
            simp only [PageSpec.lettersText]; rw [ite_eq_left ht]
      · rw [ite_eq_right ht]
        simp only [Gab'.wp_go, Gab'.wp_ret]
        intro u' hu'; cases hu'
        refine ⟨l, a, b2, _, ?_, e⟩
        simp only [PageSpec.lettersText]; rw [ite_eq_right ht, List.append_nil]

theorem page_variable_wrote (N : PNames) (k : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => variableText N k = some s)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«variable» N k p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«variable»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  by_cases h1 : k ≥ N.«name».len ∨ k ≥ N.«serial».len
  · rw [ite_eq_left h1]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
  · rw [ite_eq_right h1]; simp only [Gab'.wp_go]
    by_cases hname0 : N.«name»[k]! = 0
    · rw [ite_eq_left hname0]
      cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 116 p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := page_put_wrote 116 p u h0 h v (by simp only [hput])
          rw [hput] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          simp only []
          cases hdec : Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal» N.«serial»[k]! 10 q v with
          | mk r q' =>
            cases r with
            | error e => simp only [Gab'.wp_next, Gab'.wp_go, hdec, Gab'.wp_ret]; intro u' hu'; cases hu'
            | ok v' =>
              have hw2 := page_decimal_wrote N.«serial»[k]! 10 q v (by omega) a (by omega) v' (by simp only [hdec])
              rw [hdec] at hw2; dsimp only at hw2
              obtain ⟨l2, a2, b2', s, hs, e2⟩ := hw2
              have hs' : Spec.decimal 10 N.«serial»[k]! = some s := hs
              simp only [Gab'.wp_next, Gab'.wp_go, hdec]
              cases hput2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 39 q' v' with
              | mk r q'' =>
                cases r with
                | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                | ok v'' =>
                  have hw3 := page_put_wrote 39 q' v' a2 (by omega) v'' (by simp only [hput2])
                  rw [hput2] at hw3; dsimp only at hw3
                  obtain ⟨l3, a3, b3, _, rfl, e3⟩ := hw3
                  simp only [Gab'.wp_go, Gab'.wp_ret]
                  intro u' hu'; cases hu'
                  refine ⟨l3.trans (l2.trans l), a3, by omega, [116] ++ s ++ [39], ?_, by
                    rw [e3, e2, e]; simp only [List.append_assoc]⟩
                  unfold PageSpec.variableText
                  rw [ite_eq_right h1, ite_eq_left hname0, hs']
                  rfl
    · rw [ite_eq_right hname0]; simp only [Gab'.wp_go]
      cases hall : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 171] p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := page_all_wrote [194, 171] p u h0 h v (by simp only [hall])
          rw [hall] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          simp only [Gab'.wp_go]
          cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N N.«name»[k]! q v with
          | mk r q' =>
            cases r with
            | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
            | ok v' =>
              have hw2 := page_letters_wrote N N.«name»[k]! q v a (by omega) v' (by simp only [hlet])
              rw [hlet] at hw2; dsimp only at hw2
              obtain ⟨l2, a2, b2', _, rfl, e2⟩ := hw2
              simp only [Gab'.wp_go]
              by_cases hn0 : N.«serial»[k]! ≠ 0
              · rw [ite_eq_left hn0]
                cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 39 q' v' with
                | mk r q'' =>
                  cases r with
                  | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok v'' =>
                    have hw3 := page_put_wrote 39 q' v' a2 (by omega) v'' (by simp only [hput])
                    rw [hput] at hw3; dsimp only at hw3
                    obtain ⟨l3, a3, b3, _, rfl, e3⟩ := hw3
                    simp only []
                    cases hdec : Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal» N.«serial»[k]! 10 q'' v'' with
                    | mk r q''' =>
                      cases r with
                      | error e => simp only [Gab'.wp_next, Gab'.wp_go, hdec, Gab'.wp_ret]; intro u' hu'; cases hu'
                      | ok v''' =>
                        have hw4 := page_decimal_wrote N.«serial»[k]! 10 q'' v'' (by omega) a3 (by omega) v''' (by simp only [hdec])
                        rw [hdec] at hw4; dsimp only at hw4
                        obtain ⟨l4, a4, b4, s, hs, e4⟩ := hw4
                        have hs' : Spec.decimal 10 N.«serial»[k]! = some s := hs
                        simp only [Gab'.wp_next, Gab'.wp_go, hdec]
                        cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] q''' v''' with
                        | mk r q'''' =>
                          cases r with
                          | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                          | ok v'''' =>
                            have hw5 := page_all_wrote [194, 187] q''' v''' a4 (by omega) v'''' (by simp only [hall2])
                            rw [hall2] at hw5; dsimp only at hw5
                            obtain ⟨l5, a5, b5, _, rfl, e5⟩ := hw5
                            simp only [Gab'.wp_go, Gab'.wp_ret]
                            intro u' hu'; cases hu'
                            refine ⟨l5.trans (l4.trans (l3.trans (l2.trans l))), a5, by omega,
                              [194, 171] ++ lettersText N N.«name»[k]! ++ ([39] ++ s) ++ [194, 187], ?_, by
                              rw [e5, e4, e3, e2, e]; simp only [List.append_assoc]⟩
                            unfold PageSpec.variableText
                            rw [ite_eq_right h1, ite_eq_right hname0, ite_eq_left hn0, hs']
                            rfl
              · rw [ite_eq_right hn0]; simp only [Gab'.wp_go]
                cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] q' v' with
                | mk r q'' =>
                  cases r with
                  | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok v'' =>
                    have hw3 := page_all_wrote [194, 187] q' v' a2 (by omega) v'' (by simp only [hall2])
                    rw [hall2] at hw3; dsimp only at hw3
                    obtain ⟨l3, a3, b3, _, rfl, e3⟩ := hw3
                    simp only [Gab'.wp_go, Gab'.wp_ret]
                    intro u' hu'; cases hu'
                    refine ⟨l3.trans (l2.trans l), a3, by omega,
                      [194, 171] ++ lettersText N N.«name»[k]! ++ [194, 187], ?_, by
                      rw [e3, e2, e]; simp only [List.append_assoc]⟩
                    unfold PageSpec.variableText
                    rw [ite_eq_right h1, ite_eq_right hname0, ite_eq_right hn0]
                    show some ([194, 171] ++ lettersText N N.«name»[k]! ++ [] ++ [194, 187]) =
                      some ([194, 171] ++ lettersText N N.«name»[k]! ++ [194, 187])
                    rw [List.append_nil]

theorem page_module_wrote (N : PNames) (file : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => moduleText N file = some s)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«module» N file p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«module»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  by_cases h1 : file ≥ Prog.«.scratch-syntax/lean-export/crates/program.tables».«FILES»
  · rw [ite_eq_left h1]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
  · rw [ite_eq_right h1]; simp only [Gab'.wp_go]
    cases hall : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [80, 114, 111, 103, 46, 194, 171] p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := page_all_wrote [80, 114, 111, 103, 46, 194, 171] p u h0 h v (by simp only [hall])
        rw [hall] at hw; dsimp only at hw
        obtain ⟨l, a, b2, _, rfl, e⟩ := hw
        simp only [Gab'.wp_go]
        cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N N.«p».«crate_of»[file]! q v with
        | mk r q' =>
          cases r with
          | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
          | ok v' =>
            have hw2 := page_letters_wrote N N.«p».«crate_of»[file]! q v a (by omega) v' (by simp only [hlet])
            rw [hlet] at hw2; dsimp only at hw2
            obtain ⟨l2, a2, b2', _, rfl, e2⟩ := hw2
            simp only [Gab'.wp_go]
            cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 46 q' v' with
            | mk r q'' =>
              cases r with
              | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
              | ok v'' =>
                have hw3 := page_put_wrote 46 q' v' a2 (by omega) v'' (by simp only [hput])
                rw [hput] at hw3; dsimp only at hw3
                obtain ⟨l3, a3, b3, _, rfl, e3⟩ := hw3
                simp only [Gab'.wp_go]
                cases hlet2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N N.«p».«module_of»[file]! q'' v'' with
                | mk r q''' =>
                  cases r with
                  | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok v''' =>
                    have hw4 := page_letters_wrote N N.«p».«module_of»[file]! q'' v'' a3 (by omega) v''' (by simp only [hlet2])
                    rw [hlet2] at hw4; dsimp only at hw4
                    obtain ⟨l4, a4, b4, _, rfl, e4⟩ := hw4
                    simp only [Gab'.wp_go]
                    cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187, 46, 194, 171] q''' v''' with
                    | mk r q'''' =>
                      cases r with
                      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                      | ok v'''' =>
                        have hw5 := page_all_wrote [194, 187, 46, 194, 171] q''' v''' a4 (by omega) v'''' (by simp only [hall2])
                        rw [hall2] at hw5; dsimp only at hw5
                        obtain ⟨l5, a5, b5, _, rfl, e5⟩ := hw5
                        simp only [Gab'.wp_go, Gab'.wp_ret]
                        intro u' hu'; cases hu'
                        refine ⟨l5.trans (l4.trans (l3.trans (l2.trans l))), a5, by omega,
                          [80, 114, 111, 103, 46, 194, 171] ++ lettersText N N.«p».«crate_of»[file]! ++ [46] ++
                            lettersText N N.«p».«module_of»[file]! ++ [194, 187, 46, 194, 171], ?_, by
                          rw [e5, e4, e3, e2, e]; simp only [List.append_assoc]⟩
                        unfold PageSpec.moduleText
                        rw [ite_eq_right h1]

theorem page_owner_wrote (N : PNames) (whose : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => ownerText N whose = some s)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«owner» N whose p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«owner»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  by_cases h1 : whose < Prog.«.scratch-syntax/lean-export/crates/program.tables».«NAMES»
  · rw [ite_eq_left h1]
    cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N whose p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := page_letters_wrote N whose p u h0 h v (by simp only [hlet])
        rw [hlet] at hw; dsimp only at hw
        obtain ⟨l, a, b2, _, rfl, e⟩ := hw
        simp only [Gab'.wp_ret]
        intro u' hu'; cases hu'
        refine ⟨l, a, b2, _, ?_, e⟩
        unfold PageSpec.ownerText
        rw [ite_eq_left h1]
  · rw [ite_eq_right h1]; simp only [Gab'.wp_go]
    by_cases h2 : whose - Prog.«.scratch-syntax/lean-export/crates/program.tables».«NAMES» ≥
        Prog.«.scratch-syntax/lean-export/crates/program.tables».«ITEMS»
    · rw [ite_eq_left h2]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
    · rw [ite_eq_right h2]
      cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters»
          N N.«p».«name»[(whose - Prog.«.scratch-syntax/lean-export/crates/program.tables».«NAMES»)]! p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := page_letters_wrote N N.«p».«name»[(whose - Prog.«.scratch-syntax/lean-export/crates/program.tables».«NAMES»)]! p u h0 h v (by simp only [hlet])
          rw [hlet] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          simp only [Gab'.wp_go, Gab'.wp_ret]
          intro u' hu'; cases hu'
          refine ⟨l, a, b2, _, ?_, e⟩
          unfold PageSpec.ownerText
          rw [ite_eq_right h1, ite_eq_right h2]

theorem page_bound_wrote (N : PNames) (k : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = boundText N k)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«bound» N k p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«bound»
  refine Gab'.body_of ?_
  cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N (Prog.«.scratch-syntax/lean-export/crates/program.program».«bound_name» N.«p» k 0) p u with
  | mk r q =>
    cases r with
    | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
    | ok v =>
      have hw := page_letters_wrote N (Prog.«.scratch-syntax/lean-export/crates/program.program».«bound_name» N.«p» k 0) p u h0 h v (by simp only [hlet])
      rw [hlet] at hw; dsimp only at hw
      obtain ⟨l, a, b2, _, rfl, e⟩ := hw
      simp only [Gab'.wp_next, Gab'.wp_go]
      refine Gab'.eachFlow_wp (a := 1) (b := 8) (s := (q, v)) (fun i (st : List Int × Int) => 0 ≤ i ∧ i ≤ 8 ∧ st.1.len = p.len ∧ 0 ≤ st.2 ∧
        st.2 ≤ p.len ∧ upto st.1 st.2 = upto p u ++ boundUpTo N k (i - 1).toNat)
        ⟨by omega, by omega, l, a, b2, e⟩ ?_ ?_
      · rintro i ⟨q', v'⟩ hi1 hi2 ⟨_, _, l', a', b', e'⟩
        dsimp only at l' a' b' e'
        simp only [Gab'.wp_next]
        by_cases hone : Prog.«.scratch-syntax/lean-export/crates/program.program».«bound_name» N.«p» k i ≠ 0
        · rw [ite_eq_left hone]
          cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 95 q' v' with
          | mk r q'' =>
            cases r with
            | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
            | ok v'' =>
              have hw2 := page_put_wrote 95 q' v' a' (by omega) v'' (by simp only [hput])
              rw [hput] at hw2; dsimp only at hw2
              obtain ⟨l2, a2, b2', _, rfl, e2⟩ := hw2
              simp only [Gab'.wp_go]
              cases hlet2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N (Prog.«.scratch-syntax/lean-export/crates/program.program».«bound_name» N.«p» k i) q'' v'' with
              | mk r q''' =>
                cases r with
                | error e => simp only [Gab'.wp_next, Gab'.wp_go, hlet2, Gab'.wp_ret]; intro u' hu'; cases hu'
                | ok v''' =>
                  have hw3 := page_letters_wrote N (Prog.«.scratch-syntax/lean-export/crates/program.program».«bound_name» N.«p» k i) q'' v'' a2 (by omega) v''' (by simp only [hlet2])
                  rw [hlet2] at hw3; dsimp only at hw3
                  obtain ⟨l3, a3, b3, _, rfl, e3⟩ := hw3
                  simp only [hlet2, Gab'.wp_next, Gab'.wp_go]
                  refine ⟨by omega, by omega, l3.trans (l2.trans l'), a3, by omega, ?_⟩
                  rw [e3, e2, e', show i + 1 - 1 = i by omega, show i.toNat = (i - 1).toNat + 1 by omega]
                  simp only [PageSpec.boundUpTo, PageSpec.boundSep]
                  rw [show (((i - 1).toNat : Int) + 1) = i by omega, ite_eq_right hone]
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
        · rw [ite_eq_right hone]
          simp only [Gab'.wp_go]
          refine ⟨by omega, by omega, l', a', b', ?_⟩
          rw [e', show i + 1 - 1 = i by omega, show i.toNat = (i - 1).toNat + 1 by omega]
          simp only [PageSpec.boundUpTo, PageSpec.boundSep]
          rw [show (((i - 1).toNat : Int) + 1) = i by omega, ite_eq_left (show Prog.«.scratch-syntax/lean-export/crates/program.program».«bound_name» N.«p» k i = 0 by omega), List.append_nil]
      · rintro ⟨q', v'⟩ ⟨_, _, l', a', b', e'⟩
        rw [show max 1 8 = 8 by omega] at e'
        simp only [Gab'.wp_ret]
        intro u' hu'; cases hu'
        exact ⟨l', a', b', _, rfl, e'⟩

theorem page_token_wrote (N : PNames) (k : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => tokenText N k = some s)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«token» N k p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«token»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  by_cases h1 : k ≥ Prog.«.scratch-syntax/lean-export/crates/syntax.syntax».«TOKENS»
  · rw [ite_eq_left h1]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
  · rw [ite_eq_right h1]; simp only [Gab'.wp_go]
    by_cases h2 : N.«p».«part».«start»[k]! > N.«p».«part».«stop»[k]! ∨ N.«p».«part».«stop»[k]! > N.«p».«bytes».len
    · rw [ite_eq_left h2]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
    · rw [ite_eq_right h2]; simp only [Gab'.wp_go]
      cases hall : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» N.«p».«bytes»[(N.«p».«part».«start»[k]!, N.«p».«part».«stop»[k]!)]! p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := page_all_wrote N.«p».«bytes»[(N.«p».«part».«start»[k]!, N.«p».«part».«stop»[k]!)]! p u h0 h v (by simp only [hall])
          rw [hall] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          simp only [Gab'.wp_go, Gab'.wp_ret]
          intro u' hu'; cases hu'
          refine ⟨l, a, b2, _, ?_, e⟩
          unfold PageSpec.tokenText
          rw [ite_eq_right h1, ite_eq_right h2]

theorem page_given_wrote (N : PNames) (g : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => givenText N g = some s)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«given» N g p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«given»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  by_cases h1 : g ≥ Prog.«.scratch-syntax/lean-export/crates/program.tables».«ITEMS»
  · rw [ite_eq_left h1]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
  · rw [ite_eq_right h1]; simp only [Gab'.wp_go]
    cases hmod : Prog.«.scratch-syntax/lean-export/crates/page.page».«module» N N.«p».«given_file»[g]! p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := page_module_wrote N N.«p».«given_file»[g]! p u h0 h v (by simp only [hmod])
        rw [hmod] at hw; dsimp only at hw
        obtain ⟨l, a, b2, m, hm, e⟩ := hw
        simp only [Gab'.wp_go]
        cases hall : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [105, 109, 112, 108, 101, 109, 101, 110, 116, 39] q v with
        | mk r q' =>
          cases r with
          | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
          | ok v' =>
            have hw2 := page_all_wrote [105, 109, 112, 108, 101, 109, 101, 110, 116, 39] q v a (by omega) v' (by simp only [hall])
            rw [hall] at hw2; dsimp only at hw2
            obtain ⟨l2, a2, b2', _, rfl, e2⟩ := hw2
            simp only [Gab'.wp_go]
            cases hdec : Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal» g 10 q' v' with
            | mk r q'' =>
              cases r with
              | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
              | ok v'' =>
                have hw3 := page_decimal_wrote g 10 q' v' (by omega) a2 (by omega) v'' (by simp only [hdec])
                rw [hdec] at hw3; dsimp only at hw3
                obtain ⟨l3, a3, b3, sdec, hsdec, e3⟩ := hw3
                have hsdec' : Spec.decimal 10 g = some sdec := hsdec
                simp only [Gab'.wp_go]
                cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] q'' v'' with
                | mk r q''' =>
                  cases r with
                  | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok v''' =>
                    have hw4 := page_all_wrote [194, 187] q'' v'' a3 (by omega) v''' (by simp only [hall2])
                    rw [hall2] at hw4; dsimp only at hw4
                    obtain ⟨l4, a4, b4, _, rfl, e4⟩ := hw4
                    simp only [Gab'.wp_go, Gab'.wp_ret]
                    intro u' hu'; cases hu'
                    refine ⟨l4.trans (l3.trans (l2.trans l)), a4, by omega,
                      m ++ [105, 109, 112, 108, 101, 109, 101, 110, 116, 39] ++ sdec ++ [194, 187], ?_, by
                      rw [e4, e3, e2, e]; simp only [List.append_assoc]⟩
                    unfold PageSpec.givenText
                    simp only [ite_eq_right h1, hm, hsdec']
                    rfl

theorem page_gap_wrote (code indent : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = betweenP code indent)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«gap» code indent p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«gap»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next, Gab'.wp_ite, Gab'.wp_go]
  refine ⟨fun hc59 => ?_, fun hn59 => ⟨fun hc95 => ?_, fun hn95 => ⟨fun hc46 => ?_, fun _ => ?_⟩⟩⟩
  · cases hline : Prog.«.scratch-syntax/lean-export/crates/page.page».«line» indent p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := page_line_wrote indent p u h0 h v (by simp only [hline])
        rw [hline] at hw; dsimp only at hw
        obtain ⟨l, a, b2, s, hs, e⟩ := hw
        have hb : betweenP code indent = newline indent := by
          unfold PageSpec.betweenP; rw [ite_eq_left hc59]
        simp only [Gab'.wp_ret]
        intro u' hu'; cases hu'
        exact ⟨l, a, b2, s, by rw [hb]; exact hs, e⟩
  · cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 32 p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := page_put_wrote 32 p u h0 h v (by simp only [hput])
        rw [hput] at hw; dsimp only at hw
        obtain ⟨l, a, b2, _, rfl, e⟩ := hw
        have hb : betweenP code indent = [32] := by
          unfold PageSpec.betweenP; rw [ite_eq_right hn59, ite_eq_left hc95]
        simp only [Gab'.wp_ret]
        intro u' hu'; cases hu'
        exact ⟨l, a, b2, _, by rw [hb], e⟩
  · have hb : betweenP code indent = ([] : List Int) := by
      unfold PageSpec.betweenP; rw [ite_eq_right hn59, ite_eq_right hn95, ite_eq_left hc46]
    intro u' hu'; cases hu'
    exact ⟨rfl, h0, h, _, by rw [hb], (List.append_nil _).symm⟩
  · refine ⟨fun hc120 => ?_, fun hn120 => ⟨fun hc97 => ?_, fun hn97 => ⟨fun hc111 => ?_, fun hn111 => ?_⟩⟩⟩
    · cases hall : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [32, 195, 151, 32] p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := page_all_wrote [32, 195, 151, 32] p u h0 h v (by simp only [hall])
          rw [hall] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          have hb : betweenP code indent = [32, 195, 151, 32] := by
            unfold PageSpec.betweenP
            rw [ite_eq_right hn59, ite_eq_right hn95, ite_eq_right (show ¬code = 46 by omega), ite_eq_left hc120]
          simp only [Gab'.wp_ret]
          intro u' hu'; cases hu'
          exact ⟨l, a, b2, _, by rw [hb], e⟩
    · cases hall : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [32, 226, 134, 146, 32] p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := page_all_wrote [32, 226, 134, 146, 32] p u h0 h v (by simp only [hall])
          rw [hall] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          have hb : betweenP code indent = [32, 226, 134, 146, 32] := by
            unfold PageSpec.betweenP
            rw [ite_eq_right hn59, ite_eq_right hn95, ite_eq_right (show ¬code = 46 by omega),
              ite_eq_right hn120, ite_eq_left hc97]
          simp only [Gab'.wp_ret]
          intro u' hu'; cases hu'
          exact ⟨l, a, b2, _, by rw [hb], e⟩
    · cases hall : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [32, 124, 32] p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := page_all_wrote [32, 124, 32] p u h0 h v (by simp only [hall])
          rw [hall] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          have hb : betweenP code indent = [32, 124, 32] := by
            unfold PageSpec.betweenP
            rw [ite_eq_right hn59, ite_eq_right hn95, ite_eq_right (show ¬code = 46 by omega),
              ite_eq_right hn120, ite_eq_right hn97, ite_eq_left hc111]
          simp only [Gab'.wp_ret]
          intro u' hu'; cases hu'
          exact ⟨l, a, b2, _, by rw [hb], e⟩
    · cases hall : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [44, 32] p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := page_all_wrote [44, 32] p u h0 h v (by simp only [hall])
          rw [hall] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          have hb : betweenP code indent = [44, 32] := by
            unfold PageSpec.betweenP
            rw [ite_eq_right hn59, ite_eq_right hn95, ite_eq_right (show ¬code = 46 by omega),
              ite_eq_right hn120, ite_eq_right hn97, ite_eq_right hn111]
          simp only [Gab'.wp_ret]
          intro u' hu'; cases hu'
          exact ⟨l, a, b2, _, by rw [hb], e⟩


theorem page_item_wrote (N : PNames) (i : Int) (writes : Bool) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => itemText N i writes = some s)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«item» N i writes p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«item»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  by_cases h1 : i ≥ Prog.«.scratch-syntax/lean-export/crates/program.tables».«ITEMS»
  · rw [ite_eq_left h1]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
  · rw [ite_eq_right h1]; simp only [Gab'.wp_go]
    cases hmod : Prog.«.scratch-syntax/lean-export/crates/page.page».«module» N N.«p».«file»[i]! p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := page_module_wrote N N.«p».«file»[i]! p u h0 h v (by simp only [hmod])
        rw [hmod] at hw; dsimp only at hw
        obtain ⟨l, a, b2, m, hm, e⟩ := hw
        simp only [Gab'.wp_go]
        by_cases hown : N.«p».«owner»[i]! ≠ 0 ∨ N.«p».«inside»[i]! ≠ 0
        · rw [ite_eq_left hown]
          by_cases hwhose : Prog.«.scratch-syntax/lean-export/crates/program.program».«whose» N.«p» i = Prog.«.scratch-syntax/lean-export/crates/words.words».«N_VALUE» ∧ N.«p».«inside»[i]! ≠ 0
          · rw [ite_eq_left hwhose]
            cases hbnd : Prog.«.scratch-syntax/lean-export/crates/page.page».«bound» N N.«p».«inside»[i]! q v with
            | mk r q2 =>
              cases r with
              | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
              | ok v2 =>
                have hw2 := page_bound_wrote N N.«p».«inside»[i]! q v a (by omega) v2 (by simp only [hbnd])
                rw [hbnd] at hw2; dsimp only at hw2
                obtain ⟨l2, a2, b2', _, rfl, e2⟩ := hw2
                simp only []
                cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 46 q2 v2 with
                | mk r q3 =>
                  cases r with
                  | error e => simp only [Gab'.wp_next, Gab'.wp_go, hput, Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok v3 =>
                    have hw3 := page_put_wrote 46 q2 v2 a2 (by omega) v3 (by simp only [hput])
                    rw [hput] at hw3; dsimp only at hw3
                    obtain ⟨l3, a3, b3, _, rfl, e3⟩ := hw3
                    simp only [hput, Gab'.wp_next, Gab'.wp_go]
                    by_cases hhead : N.«p».«inside»[i]! ≠ 0 ∧ Prog.«.scratch-syntax/lean-export/crates/syntax.syntax».«at» N.«p».«part» N.«p».«inside»[i]! = Prog.«.scratch-syntax/lean-export/crates/grammar.grammar».«RULE_IMPLEMENT_ITEM»
                    · rw [ite_eq_left hhead]
                      cases hown3 : Prog.«.scratch-syntax/lean-export/crates/page.page».«owner» N (Prog.«.scratch-syntax/lean-export/crates/program.program».«head» N.«p» N.«p».«file»[i]! (Prog.«.scratch-syntax/lean-export/crates/program.program».«given_face» N.«p» N.«p».«inside»[i]!)) q3 v3 with
                      | mk r q4 =>
                        cases r with
                        | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
                        | ok v4 =>
                          have hw4 := page_owner_wrote N (Prog.«.scratch-syntax/lean-export/crates/program.program».«head» N.«p» N.«p».«file»[i]! (Prog.«.scratch-syntax/lean-export/crates/program.program».«given_face» N.«p» N.«p».«inside»[i]!)) q3 v3 a3 (by omega) v4 (by simp only [hown3])
                          rw [hown3] at hw4; dsimp only at hw4
                          obtain ⟨l4, a4, b4, hh2, hh, e4⟩ := hw4
                          simp only []
                          cases hput2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 46 q4 v4 with
                          | mk r q5 =>
                            cases r with
                            | error e => simp only [Gab'.wp_next, Gab'.wp_go, hput2, Gab'.wp_ret]; intro u' hu'; cases hu'
                            | ok v5 =>
                              have hw5 := page_put_wrote 46 q4 v4 a4 (by omega) v5 (by simp only [hput2])
                              rw [hput2] at hw5; dsimp only at hw5
                              obtain ⟨l5, a5, b5, _, rfl, e5⟩ := hw5
                              simp only [hput2, Gab'.wp_next, Gab'.wp_go]
                              cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N N.«p».«name»[i]! q5 v5 with
                              | mk r qL =>
                                cases r with
                                | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                                | ok vL =>
                                  have hwL := page_letters_wrote N N.«p».«name»[i]! q5 v5 a5 (by omega) vL (by simp only [hlet])
                                  rw [hlet] at hwL; dsimp only at hwL
                                  obtain ⟨lL, aL, bL, _, rfl, eL⟩ := hwL
                                  simp only [Gab'.wp_go]
                                  by_cases hw2 : writes
                                  · rw [ite_eq_left hw2]
                                    cases hallw : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [95, 109, 117, 116] qL vL with
                                    | mk r qm =>
                                      cases r with
                                      | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
                                      | ok vm =>
                                        have hwm := page_all_wrote [95, 109, 117, 116] qL vL aL (by omega) vm (by simp only [hallw])
                                        rw [hallw] at hwm; dsimp only at hwm
                                        obtain ⟨lm, am, bm, _, rfl, em⟩ := hwm
                                        simp only []
                                        cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qm vm with
                                        | mk r qf =>
                                          cases r with
                                          | error e => simp only [Gab'.wp_next, Gab'.wp_go, hall2, Gab'.wp_ret]; intro u' hu'; cases hu'
                                          | ok vf =>
                                            have hwf := page_all_wrote [194, 187] qm vm am (by omega) vf (by simp only [hall2])
                                            rw [hall2] at hwf; dsimp only at hwf
                                            obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                                            simp only [hall2, Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]
                                            intro u' hu'; cases hu'
                                            refine ⟨lf.trans (lm.trans (lL.trans (l5.trans (l4.trans (l3.trans (l2.trans l)))))), af, by omega, m ++ (boundText N N.«p».«inside»[i]! ++ [46] ++ hh2 ++ [46]) ++ lettersText N N.«p».«name»[i]! ++ [95, 109, 117, 116] ++ [194, 187], ?_, by
                                              rw [ef, em, eL, e5, e4, e3, e2, e]; simp only [List.append_assoc]⟩
                                            unfold PageSpec.itemText
                                            simp only [ite_eq_right h1, hm, ite_eq_left hown, ite_eq_left hwhose, ite_eq_left hhead, hh, ite_eq_left hw2]
                                            rfl
                                  · rw [ite_eq_right hw2]
                                    simp only [Gab'.wp_go]
                                    cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qL vL with
                                    | mk r qf =>
                                      cases r with
                                      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                                      | ok vf =>
                                        have hwf := page_all_wrote [194, 187] qL vL aL (by omega) vf (by simp only [hall2])
                                        rw [hall2] at hwf; dsimp only at hwf
                                        obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                                        simp only [Gab'.wp_go, Gab'.wp_ret]
                                        intro u' hu'; cases hu'
                                        refine ⟨lf.trans (lL.trans (l5.trans (l4.trans (l3.trans (l2.trans l))))), af, by omega, m ++ (boundText N N.«p».«inside»[i]! ++ [46] ++ hh2 ++ [46]) ++ lettersText N N.«p».«name»[i]! ++ [194, 187], ?_, by
                                          rw [ef, eL, e5, e4, e3, e2, e]; simp only [List.append_assoc]⟩
                                        unfold PageSpec.itemText
                                        simp only [ite_eq_right h1, hm, ite_eq_left hown, ite_eq_left hwhose, ite_eq_left hhead, hh, ite_eq_right hw2, List.append_nil]
                                        rfl
                    · rw [ite_eq_right hhead]
                      simp only [Gab'.wp_go]
                      cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N N.«p».«name»[i]! q3 v3 with
                      | mk r qL =>
                        cases r with
                        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                        | ok vL =>
                          have hwL := page_letters_wrote N N.«p».«name»[i]! q3 v3 a3 (by omega) vL (by simp only [hlet])
                          rw [hlet] at hwL; dsimp only at hwL
                          obtain ⟨lL, aL, bL, _, rfl, eL⟩ := hwL
                          simp only [Gab'.wp_go]
                          by_cases hw2 : writes
                          · rw [ite_eq_left hw2]
                            cases hallw : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [95, 109, 117, 116] qL vL with
                            | mk r qm =>
                              cases r with
                              | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
                              | ok vm =>
                                have hwm := page_all_wrote [95, 109, 117, 116] qL vL aL (by omega) vm (by simp only [hallw])
                                rw [hallw] at hwm; dsimp only at hwm
                                obtain ⟨lm, am, bm, _, rfl, em⟩ := hwm
                                simp only []
                                cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qm vm with
                                | mk r qf =>
                                  cases r with
                                  | error e => simp only [Gab'.wp_next, Gab'.wp_go, hall2, Gab'.wp_ret]; intro u' hu'; cases hu'
                                  | ok vf =>
                                    have hwf := page_all_wrote [194, 187] qm vm am (by omega) vf (by simp only [hall2])
                                    rw [hall2] at hwf; dsimp only at hwf
                                    obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                                    simp only [hall2, Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]
                                    intro u' hu'; cases hu'
                                    refine ⟨lf.trans (lm.trans (lL.trans (l3.trans (l2.trans l)))), af, by omega, m ++ (boundText N N.«p».«inside»[i]! ++ [46]) ++ lettersText N N.«p».«name»[i]! ++ [95, 109, 117, 116] ++ [194, 187], ?_, by
                                      rw [ef, em, eL, e3, e2, e]; simp only [List.append_assoc]⟩
                                    unfold PageSpec.itemText
                                    simp only [ite_eq_right h1, hm, ite_eq_left hown, ite_eq_left hwhose, ite_eq_right hhead, ite_eq_left hw2]
                                    rfl
                          · rw [ite_eq_right hw2]
                            simp only [Gab'.wp_go]
                            cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qL vL with
                            | mk r qf =>
                              cases r with
                              | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                              | ok vf =>
                                have hwf := page_all_wrote [194, 187] qL vL aL (by omega) vf (by simp only [hall2])
                                rw [hall2] at hwf; dsimp only at hwf
                                obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                                simp only [Gab'.wp_go, Gab'.wp_ret]
                                intro u' hu'; cases hu'
                                refine ⟨lf.trans (lL.trans (l3.trans (l2.trans l))), af, by omega, m ++ (boundText N N.«p».«inside»[i]! ++ [46]) ++ lettersText N N.«p».«name»[i]! ++ [194, 187], ?_, by
                                  rw [ef, eL, e3, e2, e]; simp only [List.append_assoc]⟩
                                unfold PageSpec.itemText
                                simp only [ite_eq_right h1, hm, ite_eq_left hown, ite_eq_left hwhose, ite_eq_right hhead, ite_eq_right hw2, List.append_nil]
                                rfl

          · rw [ite_eq_right hwhose]
            cases hown2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«owner» N (Prog.«.scratch-syntax/lean-export/crates/program.program».«whose» N.«p» i) q v with
            | mk r q2 =>
              cases r with
              | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
              | ok v2 =>
                have hw2 := page_owner_wrote N (Prog.«.scratch-syntax/lean-export/crates/program.program».«whose» N.«p» i) q v a (by omega) v2 (by simp only [hown2])
                rw [hown2] at hw2; dsimp only at hw2
                obtain ⟨l2, a2, b2', o, ho, e2⟩ := hw2
                simp only []
                cases hput : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 46 q2 v2 with
                | mk r q3 =>
                  cases r with
                  | error e => simp only [Gab'.wp_next, Gab'.wp_go, hput, Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok v3 =>
                    have hw3 := page_put_wrote 46 q2 v2 a2 (by omega) v3 (by simp only [hput])
                    rw [hput] at hw3; dsimp only at hw3
                    obtain ⟨l3, a3, b3, _, rfl, e3⟩ := hw3
                    simp only [hput, Gab'.wp_next, Gab'.wp_go]
                    by_cases hhead : N.«p».«inside»[i]! ≠ 0 ∧ Prog.«.scratch-syntax/lean-export/crates/syntax.syntax».«at» N.«p».«part» N.«p».«inside»[i]! = Prog.«.scratch-syntax/lean-export/crates/grammar.grammar».«RULE_IMPLEMENT_ITEM»
                    · rw [ite_eq_left hhead]
                      cases hown3 : Prog.«.scratch-syntax/lean-export/crates/page.page».«owner» N (Prog.«.scratch-syntax/lean-export/crates/program.program».«head» N.«p» N.«p».«file»[i]! (Prog.«.scratch-syntax/lean-export/crates/program.program».«given_face» N.«p» N.«p».«inside»[i]!)) q3 v3 with
                      | mk r q4 =>
                        cases r with
                        | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
                        | ok v4 =>
                          have hw4 := page_owner_wrote N (Prog.«.scratch-syntax/lean-export/crates/program.program».«head» N.«p» N.«p».«file»[i]! (Prog.«.scratch-syntax/lean-export/crates/program.program».«given_face» N.«p» N.«p».«inside»[i]!)) q3 v3 a3 (by omega) v4 (by simp only [hown3])
                          rw [hown3] at hw4; dsimp only at hw4
                          obtain ⟨l4, a4, b4, hh2, hh, e4⟩ := hw4
                          simp only []
                          cases hput2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«put» 46 q4 v4 with
                          | mk r q5 =>
                            cases r with
                            | error e => simp only [Gab'.wp_next, Gab'.wp_go, hput2, Gab'.wp_ret]; intro u' hu'; cases hu'
                            | ok v5 =>
                              have hw5 := page_put_wrote 46 q4 v4 a4 (by omega) v5 (by simp only [hput2])
                              rw [hput2] at hw5; dsimp only at hw5
                              obtain ⟨l5, a5, b5, _, rfl, e5⟩ := hw5
                              simp only [hput2, Gab'.wp_next, Gab'.wp_go]
                              cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N N.«p».«name»[i]! q5 v5 with
                              | mk r qL =>
                                cases r with
                                | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                                | ok vL =>
                                  have hwL := page_letters_wrote N N.«p».«name»[i]! q5 v5 a5 (by omega) vL (by simp only [hlet])
                                  rw [hlet] at hwL; dsimp only at hwL
                                  obtain ⟨lL, aL, bL, _, rfl, eL⟩ := hwL
                                  simp only [Gab'.wp_go]
                                  by_cases hw2 : writes
                                  · rw [ite_eq_left hw2]
                                    cases hallw : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [95, 109, 117, 116] qL vL with
                                    | mk r qm =>
                                      cases r with
                                      | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
                                      | ok vm =>
                                        have hwm := page_all_wrote [95, 109, 117, 116] qL vL aL (by omega) vm (by simp only [hallw])
                                        rw [hallw] at hwm; dsimp only at hwm
                                        obtain ⟨lm, am, bm, _, rfl, em⟩ := hwm
                                        simp only []
                                        cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qm vm with
                                        | mk r qf =>
                                          cases r with
                                          | error e => simp only [Gab'.wp_next, Gab'.wp_go, hall2, Gab'.wp_ret]; intro u' hu'; cases hu'
                                          | ok vf =>
                                            have hwf := page_all_wrote [194, 187] qm vm am (by omega) vf (by simp only [hall2])
                                            rw [hall2] at hwf; dsimp only at hwf
                                            obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                                            simp only [hall2, Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]
                                            intro u' hu'; cases hu'
                                            refine ⟨lf.trans (lm.trans (lL.trans (l5.trans (l4.trans (l3.trans (l2.trans l)))))), af, by omega, m ++ (o ++ [46] ++ hh2 ++ [46]) ++ lettersText N N.«p».«name»[i]! ++ [95, 109, 117, 116] ++ [194, 187], ?_, by
                                              rw [ef, em, eL, e5, e4, e3, e2, e]; simp only [List.append_assoc]⟩
                                            unfold PageSpec.itemText
                                            simp only [ite_eq_right h1, hm, ite_eq_left hown, ite_eq_right hwhose, ho, ite_eq_left hhead, hh, ite_eq_left hw2]
                                            rfl
                                  · rw [ite_eq_right hw2]
                                    simp only [Gab'.wp_go]
                                    cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qL vL with
                                    | mk r qf =>
                                      cases r with
                                      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                                      | ok vf =>
                                        have hwf := page_all_wrote [194, 187] qL vL aL (by omega) vf (by simp only [hall2])
                                        rw [hall2] at hwf; dsimp only at hwf
                                        obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                                        simp only [Gab'.wp_go, Gab'.wp_ret]
                                        intro u' hu'; cases hu'
                                        refine ⟨lf.trans (lL.trans (l5.trans (l4.trans (l3.trans (l2.trans l))))), af, by omega, m ++ (o ++ [46] ++ hh2 ++ [46]) ++ lettersText N N.«p».«name»[i]! ++ [194, 187], ?_, by
                                          rw [ef, eL, e5, e4, e3, e2, e]; simp only [List.append_assoc]⟩
                                        unfold PageSpec.itemText
                                        simp only [ite_eq_right h1, hm, ite_eq_left hown, ite_eq_right hwhose, ho, ite_eq_left hhead, hh, ite_eq_right hw2, List.append_nil]
                                        rfl
                    · rw [ite_eq_right hhead]
                      simp only [Gab'.wp_go]
                      cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N N.«p».«name»[i]! q3 v3 with
                      | mk r qL =>
                        cases r with
                        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                        | ok vL =>
                          have hwL := page_letters_wrote N N.«p».«name»[i]! q3 v3 a3 (by omega) vL (by simp only [hlet])
                          rw [hlet] at hwL; dsimp only at hwL
                          obtain ⟨lL, aL, bL, _, rfl, eL⟩ := hwL
                          simp only [Gab'.wp_go]
                          by_cases hw2 : writes
                          · rw [ite_eq_left hw2]
                            cases hallw : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [95, 109, 117, 116] qL vL with
                            | mk r qm =>
                              cases r with
                              | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
                              | ok vm =>
                                have hwm := page_all_wrote [95, 109, 117, 116] qL vL aL (by omega) vm (by simp only [hallw])
                                rw [hallw] at hwm; dsimp only at hwm
                                obtain ⟨lm, am, bm, _, rfl, em⟩ := hwm
                                simp only []
                                cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qm vm with
                                | mk r qf =>
                                  cases r with
                                  | error e => simp only [Gab'.wp_next, Gab'.wp_go, hall2, Gab'.wp_ret]; intro u' hu'; cases hu'
                                  | ok vf =>
                                    have hwf := page_all_wrote [194, 187] qm vm am (by omega) vf (by simp only [hall2])
                                    rw [hall2] at hwf; dsimp only at hwf
                                    obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                                    simp only [hall2, Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]
                                    intro u' hu'; cases hu'
                                    refine ⟨lf.trans (lm.trans (lL.trans (l3.trans (l2.trans l)))), af, by omega, m ++ (o ++ [46]) ++ lettersText N N.«p».«name»[i]! ++ [95, 109, 117, 116] ++ [194, 187], ?_, by
                                      rw [ef, em, eL, e3, e2, e]; simp only [List.append_assoc]⟩
                                    unfold PageSpec.itemText
                                    simp only [ite_eq_right h1, hm, ite_eq_left hown, ite_eq_right hwhose, ho, ite_eq_right hhead, ite_eq_left hw2]
                                    rfl
                          · rw [ite_eq_right hw2]
                            simp only [Gab'.wp_go]
                            cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qL vL with
                            | mk r qf =>
                              cases r with
                              | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                              | ok vf =>
                                have hwf := page_all_wrote [194, 187] qL vL aL (by omega) vf (by simp only [hall2])
                                rw [hall2] at hwf; dsimp only at hwf
                                obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                                simp only [Gab'.wp_go, Gab'.wp_ret]
                                intro u' hu'; cases hu'
                                refine ⟨lf.trans (lL.trans (l3.trans (l2.trans l))), af, by omega, m ++ (o ++ [46]) ++ lettersText N N.«p».«name»[i]! ++ [194, 187], ?_, by
                                  rw [ef, eL, e3, e2, e]; simp only [List.append_assoc]⟩
                                unfold PageSpec.itemText
                                simp only [ite_eq_right h1, hm, ite_eq_left hown, ite_eq_right hwhose, ho, ite_eq_right hhead, ite_eq_right hw2, List.append_nil]
                                rfl
        · rw [ite_eq_right hown]; simp only [Gab'.wp_go]
          cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N N.«p».«name»[i]! q v with
          | mk r qL =>
            cases r with
            | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
            | ok vL =>
              have hwL := page_letters_wrote N N.«p».«name»[i]! q v a (by omega) vL (by simp only [hlet])
              rw [hlet] at hwL; dsimp only at hwL
              obtain ⟨lL, aL, bL, _, rfl, eL⟩ := hwL
              simp only [Gab'.wp_go]
              by_cases hw2 : writes
              · rw [ite_eq_left hw2]
                cases hallw : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [95, 109, 117, 116] qL vL with
                | mk r qm =>
                  cases r with
                  | error e => simp only [Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok vm =>
                    have hwm := page_all_wrote [95, 109, 117, 116] qL vL aL (by omega) vm (by simp only [hallw])
                    rw [hallw] at hwm; dsimp only at hwm
                    obtain ⟨lm, am, bm, _, rfl, em⟩ := hwm
                    simp only []
                    cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qm vm with
                    | mk r qf =>
                      cases r with
                      | error e => simp only [Gab'.wp_next, Gab'.wp_go, hall2, Gab'.wp_ret]; intro u' hu'; cases hu'
                      | ok vf =>
                        have hwf := page_all_wrote [194, 187] qm vm am (by omega) vf (by simp only [hall2])
                        rw [hall2] at hwf; dsimp only at hwf
                        obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                        simp only [hall2, Gab'.wp_next, Gab'.wp_go, Gab'.wp_ret]
                        intro u' hu'; cases hu'
                        refine ⟨lf.trans (lm.trans (lL.trans (l))), af, by omega, m ++ [] ++ lettersText N N.«p».«name»[i]! ++ [95, 109, 117, 116] ++ [194, 187], ?_, by
                          rw [ef, em, eL, e]; simp only [List.append_assoc, List.append_nil]⟩
                        unfold PageSpec.itemText
                        simp only [ite_eq_right h1, hm, ite_eq_right hown, ite_eq_left hw2]
                        rfl
              · rw [ite_eq_right hw2]
                simp only [Gab'.wp_go]
                cases hall2 : Prog.«.scratch-syntax/lean-export/crates/page.page».«all» [194, 187] qL vL with
                | mk r qf =>
                  cases r with
                  | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok vf =>
                    have hwf := page_all_wrote [194, 187] qL vL aL (by omega) vf (by simp only [hall2])
                    rw [hall2] at hwf; dsimp only at hwf
                    obtain ⟨lf, af, bf, _, rfl, ef⟩ := hwf
                    simp only [Gab'.wp_go, Gab'.wp_ret]
                    intro u' hu'; cases hu'
                    refine ⟨lf.trans (lL.trans (l)), af, by omega, m ++ [] ++ lettersText N N.«p».«name»[i]! ++ [] ++ [194, 187], ?_, by
                      rw [ef, eL, e]; simp only [List.append_assoc, List.append_nil]⟩
                    unfold PageSpec.itemText
                    simp only [ite_eq_right h1, hm, ite_eq_right hown, ite_eq_right hw2]
                    rfl

theorem page_value_wrote (N : PNames) (code x : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => valueText N code x = some s)
      (Prog.«.scratch-syntax/lean-export/crates/page.page».«value» N code x p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«value»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  by_cases hc118 : code = 118
  · rw [ite_eq_left hc118]
    cases hlet : Prog.«.scratch-syntax/lean-export/crates/page.page».«letters» N x p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := page_letters_wrote N x p u h0 h v (by simp only [hlet])
        rw [hlet] at hw; dsimp only at hw
        obtain ⟨l, a, b2, _, rfl, e⟩ := hw
        simp only [Gab'.wp_ret]
        intro u' hu'; cases hu'
        refine ⟨l, a, b2, lettersText N x, ?_, e⟩
        unfold PageSpec.valueText
        rw [ite_eq_left hc118]
  · rw [ite_eq_right hc118]; simp only [Gab'.wp_go]
    by_cases hc117 : code = 117
    · rw [ite_eq_left hc117]
      cases hvar : Prog.«.scratch-syntax/lean-export/crates/page.page».«variable» N x p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := page_variable_wrote N x p u h0 h v (by simp only [hvar])
          rw [hvar] at hw; dsimp only at hw
          obtain ⟨l, a, b2, sv, hs, e⟩ := hw
          simp only [Gab'.wp_ret]
          intro u' hu'; cases hu'
          refine ⟨l, a, b2, sv, ?_, e⟩
          unfold PageSpec.valueText
          rw [ite_eq_right hc118, ite_eq_left hc117, hs]
    · rw [ite_eq_right hc117]; simp only [Gab'.wp_go]
      by_cases hc104 : code = 104
      · rw [ite_eq_left hc104]
        cases hsix : Prog.«.scratch-syntax/lean-export/crates/page.page».«sixteens» x 2 p u with
        | mk r q =>
          cases r with
          | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
          | ok v =>
            have hw := page_sixteens_wrote x 2 p u (by omega) (by omega) h0 h v (by simp only [hsix])
            rw [hsix] at hw; dsimp only at hw
            obtain ⟨l, a, b2, _, rfl, e⟩ := hw
            simp only [Gab'.wp_ret]
            intro u' hu'; cases hu'
            refine ⟨l, a, b2, PageSpec.hexs 2 x, ?_, e⟩
            unfold PageSpec.valueText
            rw [ite_eq_right hc118, ite_eq_right hc117, ite_eq_left hc104]
      · rw [ite_eq_right hc104]; simp only [Gab'.wp_go]
        by_cases hc113 : code = 113
        · rw [ite_eq_left hc113]
          cases hsix : Prog.«.scratch-syntax/lean-export/crates/page.page».«sixteens» x 8 p u with
          | mk r q =>
            cases r with
            | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
            | ok v =>
              have hw := page_sixteens_wrote x 8 p u (by omega) (by omega) h0 h v (by simp only [hsix])
              rw [hsix] at hw; dsimp only at hw
              obtain ⟨l, a, b2, _, rfl, e⟩ := hw
              simp only [Gab'.wp_ret]
              intro u' hu'; cases hu'
              refine ⟨l, a, b2, PageSpec.hexs 8 x, ?_, e⟩
              unfold PageSpec.valueText
              rw [ite_eq_right hc118, ite_eq_right hc117, ite_eq_right hc104, ite_eq_left hc113]
        · rw [ite_eq_right hc113]; simp only [Gab'.wp_go]
          by_cases hc110 : code = 110
          · rw [ite_eq_left hc110]
            cases hdec : Prog.«.scratch-syntax/lean-export/crates/page.page».«decimal» x 10 p u with
            | mk r q =>
              cases r with
              | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
              | ok v =>
                have hw := page_decimal_wrote x 10 p u (by omega) h0 h v (by simp only [hdec])
                rw [hdec] at hw; dsimp only at hw
                obtain ⟨l, a, b2, sdec, hs, e⟩ := hw
                have hs' : Spec.decimal 10 x = some sdec := hs
                simp only [Gab'.wp_ret]
                intro u' hu'; cases hu'
                refine ⟨l, a, b2, sdec, ?_, e⟩
                unfold PageSpec.valueText
                rw [ite_eq_right hc118, ite_eq_right hc117, ite_eq_right hc104, ite_eq_right hc113,
                  ite_eq_left hc110, hs']
          · rw [ite_eq_right hc110]; simp only [Gab'.wp_go]
            by_cases hc107 : code = 107
            · rw [ite_eq_left hc107]
              cases htok : Prog.«.scratch-syntax/lean-export/crates/page.page».«token» N x p u with
              | mk r q =>
                cases r with
                | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
                | ok v =>
                  have hw := page_token_wrote N x p u h0 h v (by simp only [htok])
                  rw [htok] at hw; dsimp only at hw
                  obtain ⟨l, a, b2, st, hs, e⟩ := hw
                  simp only [Gab'.wp_ret]
                  intro u' hu'; cases hu'
                  refine ⟨l, a, b2, st, ?_, e⟩
                  unfold PageSpec.valueText
                  rw [ite_eq_right hc118, ite_eq_right hc117, ite_eq_right hc104, ite_eq_right hc113,
                    ite_eq_right hc110, ite_eq_left hc107, hs]
            · rw [ite_eq_right hc107]; simp only [Gab'.wp_go]
              by_cases hc103 : code = 103
              · rw [ite_eq_left hc103]
                cases hgiv : Prog.«.scratch-syntax/lean-export/crates/page.page».«given» N x p u with
                | mk r q =>
                  cases r with
                  | error e => simp only [Gab'.wp_next, Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok v =>
                    have hw := page_given_wrote N x p u h0 h v (by simp only [hgiv])
                    rw [hgiv] at hw; dsimp only at hw
                    obtain ⟨l, a, b2, sg, hs, e⟩ := hw
                    simp only [Gab'.wp_ret]
                    intro u' hu'; cases hu'
                    refine ⟨l, a, b2, sg, ?_, e⟩
                    unfold PageSpec.valueText
                    rw [ite_eq_right hc118, ite_eq_right hc117, ite_eq_right hc104, ite_eq_right hc113,
                      ite_eq_right hc110, ite_eq_right hc107, ite_eq_left hc103, hs]
              · rw [ite_eq_right hc103]
                cases hitm : Prog.«.scratch-syntax/lean-export/crates/page.page».«item» N x (Gab'.dec (code = 109)) p u with
                | mk r q =>
                  cases r with
                  | error e => simp only [Gab'.wp_go, hitm, Gab'.wp_ret]; intro u' hu'; cases hu'
                  | ok v =>
                    have hw := page_item_wrote N x (Gab'.dec (code = 109)) p u h0 h v (by simp only [hitm])
                    rw [hitm] at hw; dsimp only at hw
                    obtain ⟨l, a, b2, si, hs, e⟩ := hw
                    simp only [hitm, Gab'.wp_go, Gab'.wp_ret]
                    intro u' hu'; cases hu'
                    refine ⟨l, a, b2, si, ?_, e⟩
                    unfold PageSpec.valueText
                    rw [ite_eq_right hc118, ite_eq_right hc117, ite_eq_right hc104, ite_eq_right hc113,
                      ite_eq_right hc110, ite_eq_right hc107, ite_eq_right hc103]
                    exact hs
