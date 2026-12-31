import Base
import Floats
import Scalars
import self
import Wp
import Spec
import Words

/-! # The print crate of the new translator, proved step by step

`self` is the text the new translator writes of lean-export itself (the
`self` list), compiled as one module. What is proved here is about that
text, in the words of `proofs/Spec.lean` and `proofs/Print.lean` for the
old translator: a page being written holds its text behind the places
already written. The small functions of the print crate stand here
(`put`, `brace`, `line`, `all`, `decimal`, `name`, `gap`); `node` and
`write`, which turn a tree into its text, are in `Node.lean`.
-/
open Gab' Spec

abbrev upto {α : Type} (xs : List α) (u : Int) : List α := xs.take u.toNat

def Wrote {τ : Type} (p : List Int) (u : Int) (P : List Int → Prop) (r : Except τ Int × List Int) : Prop :=
  ∀ u', r.1 = .ok u' → r.2.len = p.len ∧ 0 ≤ u' ∧ u' ≤ p.len ∧ ∃ s, P s ∧ upto r.2 u' = upto p u ++ s

theorem set_len (xs : List Int) (i : Int) (v : Int) : (Gab'.set xs i v).len = xs.len :=
  congrArg Int.ofNat List.length_set

theorem upto_set (xs : List Int) {u : Int} (v : Int) (h0 : 0 ≤ u) (h : u < xs.len) :
    upto (Gab'.set xs u v) (u + 1) = upto xs u ++ [v] := by
  have h1 : u.toNat < xs.length := by
    have : (xs.len : Int) = xs.length := rfl
    omega
  unfold upto Gab'.set
  rw [show (u + 1).toNat = u.toNat + 1 by omega, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
    List.getElem?_set_self h1]; rfl

theorem put_eq (c : Int) (p : List Int) (u : Int) :
    Prog.«.scratch-syntax/lean-export/crates/print.print».«put» c p u =
      if u = p.len then ((.error Prog.«.scratch-syntax/lean-export/crates/tree.tree».Trouble.full), p)
      else ((.ok (u + 1)), Gab'.set p u c) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«put»
  by_cases he : u = p.len
  · simp only [he, Gab'.body, Gab'.next, ite_true]
  · simp only [he, Gab'.body, Gab'.next, ite_false]

theorem put_wrote (c : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = [c]) (Prog.«.scratch-syntax/lean-export/crates/print.print».«put» c p u) := by
  intro u' hu'
  rw [put_eq] at hu'
  by_cases he : u = p.len
  · rw [ite_eq_left he] at hu'; cases hu'
  · rw [ite_eq_right he] at hu'
    have hu1 : u' = u + 1 := by cases hu'; rfl
    rw [put_eq, ite_eq_right he, hu1]
    exact ⟨set_len .., by omega, by omega, _, rfl, upto_set p c h0 (by omega)⟩

theorem brace_eq (c : Int) :
    Prog.«.scratch-syntax/lean-export/crates/print.print».«brace» c = if c = 91 then 123 else 125 := by
  unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«brace»
  by_cases hc : c = 91 <;> simp only [hc, Gab'.body, Gab'.next, ite_true, ite_false]

theorem slice_eq {α : Type} (xs : List α) (a b : Int) : xs[(a, b)]! = (xs.take b.toNat).drop a.toNat := rfl

theorem slice_empty {α : Type} (xs : List α) {a b : Int} (h : b ≤ a) : xs[(a, b)]! = [] := by
  rw [slice_eq, List.drop_eq_nil_iff, List.length_take]; omega

theorem slice_succ {α : Type} [Inhabited α] (xs : List α) {a i : Int} (h0 : 0 ≤ a) (h1 : a ≤ i) (h2 : i < xs.len) :
    xs[(a, i + 1)]! = xs[(a, i)]! ++ [xs[i]!] := by
  have h3 : i.toNat < xs.length := by simp only [List.len] at h2; omega
  rw [slice_eq, slice_eq, show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, List.getElem?_eq_getElem h3,
    List.drop_append_of_le_length (by rw [List.length_take]; omega), get_eq _ (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h3]; rfl

theorem slice_all {α : Type} (xs : List α) : xs[((0 : Int), xs.len)]! = xs := by
  rw [slice_eq]; simp only [List.len, Int.toNat_natCast, List.take_length, Int.toNat_zero, List.drop_zero]

/-- The state of a loop that writes: the page is as long as before, and `s` stands behind its first `u` places. -/
def Page (p : List Int) (u : Int) (s : List Int) (v : Int) (q : List Int) : Prop :=
  q.len = p.len ∧ 0 ≤ v ∧ v ≤ p.len ∧ upto q v = upto p u ++ s

theorem Page.start {p : List Int} {u : Int} (h0 : 0 ≤ u) (h : u ≤ p.len) : Page p u [] u p :=
  ⟨rfl, h0, h, (List.append_nil _).symm⟩

theorem Page.ends {τ : Type} {p q : List Int} {u v : Int} {s : List Int} {P : List Int → Prop} (h : Page p u s v q) (hP : P s) :
    Wrote p u P ((.ok v, q) : Except τ Int × List Int) := by
  intro u' h'; cases h'; exact ⟨h.1, h.2.1, h.2.2.1, s, hP, h.2.2.2⟩

theorem line_wrote (indent : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = 10 :: List.replicate indent.toNat 32)
      (Prog.«.scratch-syntax/lean-export/crates/print.print».«line» indent p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«line»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  cases hput : Prog.«.scratch-syntax/lean-export/crates/print.print».«put» 10 p u with
  | mk r q =>
    cases r with
    | error e => intro u' hu'; cases hu'
    | ok v =>
      have hw := put_wrote 10 p u h0 h v (by simp only [hput])
      rw [hput] at hw; dsimp only at hw
      obtain ⟨l, a, b, _, rfl, e⟩ := hw
      simp only [Gab'.wp_go, Gab'.wp_ret]
      refine Gab'.eachFlow_wp (fun i (st : List Int × Int) => 0 ≤ i ∧ st.1.len = p.len ∧ 0 ≤ st.2 ∧ st.2 ≤ p.len ∧
        upto st.1 st.2 = upto p u ++ 10 :: List.replicate i.toNat 32)
        ⟨by omega, l, a, b, e⟩ ?_ ?_
      · rintro i ⟨q, v⟩ hi _ ⟨_, l, a, b, e⟩
        dsimp only at l a b e
        simp only [Gab'.wp_next]
        cases hput32 : Prog.«.scratch-syntax/lean-export/crates/print.print».«put» 32 q v with
        | mk r q' =>
          cases r with
          | error e => intro u' hu'; cases hu'
          | ok v' =>
            have hw := put_wrote 32 q v a (by omega) v' (by simp only [hput32])
            rw [hput32] at hw; dsimp only at hw
            obtain ⟨l', a', b', _, rfl, e'⟩ := hw
            simp only [Gab'.wp_go]
            refine ⟨by omega, l'.trans l, a', by omega, ?_⟩
            rw [e', e, show (i + 1).toNat = i.toNat + 1 by omega, List.replicate_succ', List.append_assoc]; rfl
      · rintro ⟨q, v⟩ ⟨_, l, a, b, e⟩
        rw [show (max 0 indent).toNat = indent.toNat by omega] at e
        intro u' hu'; cases hu'
        exact ⟨l, a, b, _, rfl, e⟩

theorem digits_wrote (m : Nat) : ∀ (n d : Int) (p : List Int) (u : Int), 0 ≤ d → 0 ≤ u → u ≤ p.len →
    Wrote p u (fun s => Spec.decimal d.toNat n = some s)
      ((Prog.«.scratch-syntax/lean-export/crates/print.print».«decimal».«level'» m).f'0 n d p u) := by
  induction m with
  | zero =>
    intro n d p u _ _ _ u' h; cases h
  | succ m ih =>
    intro n d p u hd h0 h
    have e : (Prog.«.scratch-syntax/lean-export/crates/print.print».«decimal».«level'» (m + 1)).f'0 =
        Prog.«.scratch-syntax/lean-export/crates/print.print».«decimal».«step'»
          (Prog.«.scratch-syntax/lean-export/crates/print.print».«decimal».«level'» m) := rfl
    rw [e]
    unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«decimal».«step'»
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
        cases hself : (Prog.«.scratch-syntax/lean-export/crates/print.print».«decimal».«level'» m).f'0 (n / 10) (d - 1) p u with
        | mk r q =>
          cases r with
          | error e => simp only [hself, Gab'.wp_ret]; intro u' hu'; cases hu'
          | ok v =>
            have hw := ih (n / 10) (d - 1) p u (by omega) h0 h v (by simp only [hself])
            rw [hself] at hw; dsimp only at hw
            obtain ⟨l, a, b, s, hs, e⟩ := hw
            simp only [Gab'.wp_go, Gab'.wp_next]
            simp only [hself, Gab'.wp_go]
            cases hput : Prog.«.scratch-syntax/lean-export/crates/print.print».«put» (48 + n % 10) q v with
            | mk r q' =>
              cases r with
              | error e => intro u' hu'; cases hu'
              | ok v' =>
                have hw2 := put_wrote (48 + n % 10) q v a (by omega) v' (by simp only [hput])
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
        cases hput : Prog.«.scratch-syntax/lean-export/crates/print.print».«put» (48 + n % 10) p u with
        | mk r q =>
          cases r with
          | error e => intro u' hu'; cases hu'
          | ok v =>
            have hw := put_wrote (48 + n % 10) p u h0 h v (by simp only [hput])
            rw [hput] at hw; dsimp only at hw
            obtain ⟨l, a, b, _, rfl, e⟩ := hw
            simp only [Gab'.wp_go, Gab'.wp_ret]
            intro u' hu'; cases hu'
            refine ⟨l, a, by omega, [48 + n % 10], ?_, e⟩
            rw [show d.toNat = (d - 1).toNat + 1 by omega]
            unfold Spec.decimal
            rw [ite_eq_left (by omega)]

theorem decimal_wrote (n d : Int) (p : List Int) (u : Int) (hd : 0 ≤ d) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => Spec.decimal d.toNat n = some s)
      (Prog.«.scratch-syntax/lean-export/crates/print.print».«decimal» n d p u) :=
  digits_wrote _ n d p u hd h0 h

theorem all_wrote (s p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = s) (Prog.«.scratch-syntax/lean-export/crates/print.print».«all» s p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«all»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next, Gab'.wp_ret]
  refine Gab'.eachFlow_wp (fun i (st : List Int × Int) => 0 ≤ i ∧ i ≤ s.len ∧ st.1.len = p.len ∧ 0 ≤ st.2 ∧
    st.2 ≤ p.len ∧ upto st.1 st.2 = upto p u ++ s[((0 : Int), i)]!)
    ⟨by omega, len_nonneg s, rfl, h0, h, by rw [slice_empty _ (Int.le_refl 0)]; exact (List.append_nil _).symm⟩ ?_ ?_
  · rintro i ⟨q, v⟩ hi hi' ⟨_, _, l, a, b, e⟩
    dsimp only at l a b e
    simp only [Gab'.wp_next]
    cases hput : Prog.«.scratch-syntax/lean-export/crates/print.print».«put» s[i]! q v with
    | mk r q' =>
    cases r with
    | error e => intro u' hu'; cases hu'
    | ok v' =>
      have hw := put_wrote s[i]! q v a (by omega) v' (by simp only [hput])
      rw [hput] at hw; dsimp only at hw
      obtain ⟨l', a', b', _, rfl, e'⟩ := hw
      simp only [Gab'.wp_go]
      refine ⟨by omega, by omega, l'.trans l, a', by omega, ?_⟩
      rw [e', e, slice_succ s (Int.le_refl 0) hi hi', List.append_assoc]
  · rintro ⟨q, v⟩ ⟨_, _, l, a, b, e⟩
    rw [show max 0 s.len = s.len by have := len_nonneg s; omega, slice_all] at e
    intro u' hu'; cases hu'
    exact ⟨l, a, b, _, rfl, e⟩

/-- `names N` as the `Spec.Names` of the description. -/
def names (N : Prog.«.scratch-syntax/lean-export/crates/print.print».«Names») : Spec.Names :=
  ⟨N.«start», N.«stop», N.«bytes»⟩

theorem name_wrote (N : Prog.«.scratch-syntax/lean-export/crates/print.print».«Names») (k : Int) (b : Bool)
    (p : List Int) (u : Int) (hN : ∀ i : Int, 0 ≤ N.«start»[i]!) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => ∃ t, (names N).name k = some t ∧ s = if b then parted t else t)
      (Prog.«.scratch-syntax/lean-export/crates/print.print».«name» N k b p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«name»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next]
  by_cases h1 : k ≥ N.«start».len ∨ k ≥ N.«stop».len
  · rw [ite_eq_left h1]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
  · rw [ite_eq_right h1]; simp only [Gab'.wp_go]
    by_cases h2 : N.«stop»[k]! > N.«bytes».len
    · rw [ite_eq_left h2]; simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
    · rw [ite_eq_right h2]; simp only [Gab'.wp_go, Gab'.wp_ret]
      have ht : (names N).name k = some N.«bytes»[(N.«start»[k]!, N.«stop»[k]!)]! :=
        ite_eq_left ⟨by show k < N.«start».len; omega, by show k < N.«stop».len; omega, by show N.«stop»[k]! ≤ N.«bytes».len; omega⟩
      have hf := hN k
      generalize N.«start»[k]! = a at *
      generalize N.«stop»[k]! = z at *
      refine Gab'.eachFlow_wp (fun i (st : List Int × Int) => a ≤ i ∧
          Page p u (if b then parted N.«bytes»[(a, i)]! else N.«bytes»[(a, i)]!) st.2 st.1)
        ⟨Int.le_refl a, by rw [slice_empty _ (Int.le_refl a)]; cases b <;> exact Page.start h0 h⟩ ?_ ?_
      · rintro i ⟨q, v⟩ hi hi' ⟨_, st⟩
        obtain ⟨stlen, st0, stle, ste⟩ := st
        dsimp only at stlen st0 stle ste
        have hz : z ≤ N.«bytes».len := by omega
        have hs := slice_succ N.«bytes» hf hi (by omega : i < N.«bytes».len)
        simp only [Gab'.wp_next]
        by_cases hc : b = true ∧ N.«bytes»[i]! = 46
        · rw [ite_eq_left hc]
          cases hall : Prog.«.scratch-syntax/lean-export/crates/print.print».«all» [194, 187, 46, 194, 171] q v with
          | mk r q' =>
            cases r with
            | error e => simp only []; intro u' hu'; cases hu'
            | ok v' =>
              have hw := all_wrote [194, 187, 46, 194, 171] q v st0 (by omega) v' (by simp only [hall])
              rw [hall] at hw; dsimp only at hw
              obtain ⟨l', a', b', _, rfl, e'⟩ := hw
              simp only [Gab'.wp_go]
              refine ⟨by omega, l'.trans stlen, a', by omega, ?_⟩
              rw [ite_eq_left hc.1] at ste ⊢
              rw [e', ste, hs]
              simp only [parted, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hc.2, ite_true,
                List.append_assoc, List.append_nil]
        · rw [ite_eq_right hc]
          cases hput : Prog.«.scratch-syntax/lean-export/crates/print.print».«put» N.«bytes»[i]! q v with
          | mk r q' =>
            cases r with
            | error e => simp only []; intro u' hu'; cases hu'
            | ok v' =>
              have hw := put_wrote N.«bytes»[i]! q v st0 (by omega) v' (by simp only [hput])
              rw [hput] at hw; dsimp only at hw
              obtain ⟨l', a', b', _, rfl, e'⟩ := hw
              simp only [Gab'.wp_go]
              refine ⟨by omega, l'.trans stlen, a', by omega, ?_⟩
              have hc' := hc
              rw [e', ste, hs]
              cases b with
              | false => rw [ite_eq_right (show ¬((false : Bool) = true) by decide), ite_eq_right (show ¬((false : Bool) = true) by decide), List.append_assoc]
              | true =>
                have h46 : N.«bytes»[i]! ≠ 46 := fun h46 => hc' ⟨rfl, h46⟩
                simp only [ite_true, parted, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, h46,
                  ite_false, List.append_nil, List.append_assoc]
      · rintro ⟨q, v⟩ ⟨_, st⟩
        obtain ⟨stlen, st0, stle, ste⟩ := st
        dsimp only at stlen st0 stle ste
        have hmax : N.«bytes»[(a, max a z)]! = N.«bytes»[(a, z)]! := by
          by_cases haz : a ≤ z
          · rw [show max a z = z by omega]
          · rw [show max a z = a by omega, slice_empty _ (show z ≤ a by omega), slice_empty _ (Int.le_refl a)]
        rw [hmax] at ste
        intro u' hu'; cases hu'
        exact ⟨stlen, st0, stle, _, ⟨_, ht, rfl⟩, ste⟩

theorem gap_wrote (c indent : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = between c indent)
      (Prog.«.scratch-syntax/lean-export/crates/print.print».«gap» c indent p u) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«gap»
  refine Gab'.body_of ?_
  simp only [Gab'.wp_next, Gab'.wp_ite, Gab'.wp_go]
  refine ⟨fun hc => ?_, fun hn59 => ⟨fun hc95 => ?_, fun hn95 => ⟨fun hc46 => ?_, fun _ => ?_⟩⟩⟩
  · cases hline : Prog.«.scratch-syntax/lean-export/crates/print.print».«line» indent p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := line_wrote indent p u h0 h v (by simp only [hline])
        rw [hline] at hw; dsimp only at hw
        obtain ⟨l, a, b2, s, hs, e⟩ := hw
        have hb : between c indent = newline indent := by
          unfold Spec.between; rw [ite_eq_left hc]
        simp only [Gab'.wp_ret]
        intro u' hu'; cases hu'
        exact ⟨l, a, b2, s, by rw [hb]; exact hs, e⟩
  · cases hput : Prog.«.scratch-syntax/lean-export/crates/print.print».«put» 32 p u with
    | mk r q =>
      cases r with
      | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
      | ok v =>
        have hw := put_wrote 32 p u h0 h v (by simp only [hput])
        rw [hput] at hw; dsimp only at hw
        obtain ⟨l, a, b2, _, rfl, e⟩ := hw
        have hb : between c indent = [32] := by
          unfold Spec.between; rw [ite_eq_right hn59, ite_eq_left hc95]
        simp only [Gab'.wp_ret]
        intro u' hu'; cases hu'
        exact ⟨l, a, b2, _, by rw [hb], e⟩
  · have hb : between c indent = ([] : List Int) := by
      unfold Spec.between; rw [ite_eq_right hn59, ite_eq_right hn95, ite_eq_left hc46]
    intro u' hu'; cases hu'
    exact ⟨rfl, h0, h, _, by rw [hb], (List.append_nil _).symm⟩
  · refine ⟨fun hc120 => ?_, fun hc120' => ⟨fun hc97 => ?_, fun hc97' => ?_⟩⟩
    · cases hall : Prog.«.scratch-syntax/lean-export/crates/print.print».«all» [32, 195, 151, 32] p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := all_wrote [32, 195, 151, 32] p u h0 h v (by simp only [hall])
          rw [hall] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          have hb : between c indent = [32, 195, 151, 32] := by
            unfold Spec.between
            rw [ite_eq_right hn59, ite_eq_right hn95, ite_eq_right (show ¬c = 46 by omega), ite_eq_left hc120]
          simp only [Gab'.wp_ret]
          intro u' hu'; cases hu'
          exact ⟨l, a, b2, _, by rw [hb], e⟩
    · cases hall : Prog.«.scratch-syntax/lean-export/crates/print.print».«all» [32, 226, 134, 146, 32] p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := all_wrote [32, 226, 134, 146, 32] p u h0 h v (by simp only [hall])
          rw [hall] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          have hb : between c indent = [32, 226, 134, 146, 32] := by
            unfold Spec.between
            rw [ite_eq_right hn59, ite_eq_right hn95, ite_eq_right (show ¬c = 46 by omega),
              ite_eq_right hc120', ite_eq_left hc97]
          simp only [Gab'.wp_ret]
          intro u' hu'; cases hu'
          exact ⟨l, a, b2, _, by rw [hb], e⟩
    · cases hall : Prog.«.scratch-syntax/lean-export/crates/print.print».«all» [44, 32] p u with
      | mk r q =>
        cases r with
        | error e => simp only [Gab'.wp_ret]; intro u' hu'; cases hu'
        | ok v =>
          have hw := all_wrote [44, 32] p u h0 h v (by simp only [hall])
          rw [hall] at hw; dsimp only at hw
          obtain ⟨l, a, b2, _, rfl, e⟩ := hw
          have hb : between c indent = [44, 32] := by
            unfold Spec.between
            rw [ite_eq_right hn59, ite_eq_right hn95, ite_eq_right (show ¬c = 46 by omega),
              ite_eq_right hc120', ite_eq_right hc97']
          simp only [Gab'.wp_ret]
          intro u' hu'; cases hu'
          exact ⟨l, a, b2, _, by rw [hb], e⟩
