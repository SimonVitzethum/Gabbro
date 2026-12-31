import Words
/-! # What the small functions of `print` write -/
open Gab' Spec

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

@[elab_as_elim]
theorem Wrote.next {τ : Type} {p p0 : List Int} {u u0 : Int} {s : List Int} {P : List Int → Prop}
    {x : Except τ Int × List Int} {Q : Except τ Int × List Int → Prop} (h : Wrote p u P x) (h0 : Page p0 u0 s u p)
    (he : ∀ e q, Q (.error e, q)) (hk : ∀ v q t, P t → Page p0 u0 (s ++ t) v q → Q (.ok v, q)) : Q x :=
  h.past he fun v q ⟨⟨t, a, b⟩, c, d, e⟩ => hk v q t a
    ⟨c.trans h0.1, d, h0.1 ▸ e, by rw [b, h0.2.2.2, List.append_assoc]⟩

/-- Past a call that writes on the page of `h`: its value, the page, the text, what is known of it, the new state. -/
macro "call " t:term " on " h:term " with " v:ident q:ident s:ident p:rcasesPat h':ident : tactic => `(tactic|
  (tidy; refine Wrote.next $t $h (fun e' q' => ?_) (fun $v:ident $q:ident $s:ident hh' $h':ident => ?_)
   · intro _ h'; cases h'
   obtain $p:rcasesPat := id hh'; tidy))

theorem all_wrote (s p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = s) (Prog.print.all s p u) := by
  unfold Prog.print.all
  refine body_of ?_
  tidy
  refine eachFlow_wp (fun i (st : Int × List Int) => 0 ≤ i ∧ i ≤ s.len ∧ Page p u s[((0 : Int), i)]! st.1 st.2)
    ⟨by omega, len_nonneg s, by rw [slice_empty _ (Int.le_refl 0)]; exact .start h0 h⟩ ?_ ?_
  · rintro i ⟨v, q⟩ hi hi' ⟨_, _, st⟩
    call put_wrote s[i]! q v st.2.1 (st.1 ▸ st.2.2.1) on st with v' q' t rfl st'
    exact ⟨by omega, by omega, by rw [slice_succ s (Int.le_refl 0) hi hi']; exact st'⟩
  · rintro ⟨v, q⟩ ⟨_, _, st⟩
    rw [show max 0 s.len = s.len by have := len_nonneg s; omega, slice_all] at st
    exact st.ends rfl

theorem gap_wrote (c n : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = between c n) (Prog.print.gap c n p u) := by
  unfold Prog.print.gap between
  refine body_of ?_
  have st := Page.start h0 h
  simp only [wp_ite]
  refine ⟨fun e => ?_, fun e1 => ⟨fun e => ?_, fun e2 => ⟨fun e => ?_, fun e3 => ⟨fun e => ?_, fun e4 =>
    ⟨fun e => ?_, fun e5 => ?_⟩⟩⟩⟩⟩
  · call line_wrote n p u h0 h on st with v q s rfl st'; exact st'.ends (by rw [e]; rfl)
  · call put_wrote 32 p u h0 h on st with v q s rfl st'; exact st'.ends (by rw [e]; rfl)
  · tidy; exact st.ends (by rw [e]; rfl)
  · call all_wrote _ p u h0 h on st with v q s rfl st'
    exact st'.ends (by rw [e]; rfl)
  · call all_wrote _ p u h0 h on st with v q s rfl st'
    exact st'.ends (by rw [e]; rfl)
  · call all_wrote _ p u h0 h on st with v q s rfl st'
    exact st'.ends (by simp only [e1, e2, e3, e4, e5, ite_false]; rfl)

theorem digits_wrote (m : Nat) : ∀ (n d : Int) (p : List Int) (u : Int), 0 ≤ d → 0 ≤ u → u ≤ p.len →
    Wrote p u (fun s => decimal d.toNat n = some s) (Prog.print.decimal.tie' m n d p u) := by
  induction m with
  | zero => intro n d p u _ _ _ u' h; cases h
  | succ m ih =>
    intro n d p u hd h0 h
    unfold Prog.print.decimal.tie'
    refine body_of ?_
    have st := Page.start h0 h
    rw [wp_ite]
    refine ⟨fun _ => ?_, fun hd' => ?_⟩
    · intro u' h; cases h
    tidy
    rw [wp_ite, show d.toNat = (d - 1).toNat + 1 by omega]
    unfold decimal
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · call ih (n / 10) (d - 1) p u (by omega) h0 h on st with v q s hs st'
      call put_wrote (48 + n % 10) q v st'.2.1 (st'.1 ▸ st'.2.2.1) on st' with v' q' s' rfl st''
      exact st''.ends (by rw [ite_eq_right (by omega), hs]; rfl)
    · tidy
      call put_wrote (48 + n % 10) p u h0 h on st with v' q' s' rfl st''
      exact st''.ends (by rw [ite_eq_left (by omega)]; rfl)

theorem decimal_wrote (n d : Int) (p : List Int) (u : Int) (hd : 0 ≤ d) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => decimal d.toNat n = some s) (Prog.print.decimal n d p u) := digits_wrote _ n d p u hd h0 h

/-- The names of the program as those of the description. -/
def names (N : Prog.print.Names) : Names := ⟨N.start, N.stop, N.bytes⟩

theorem name_wrote (N : Prog.print.Names) (k : Int) (b : Bool) (p : List Int) (u : Int) (hN : ∀ i : Int, 0 ≤ N.start[i]!)
    (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (fun s => ∃ t, (names N).name k = some t ∧ s = if b then parted t else t) (Prog.print.name N k b p u) := by
  unfold Prog.print.name
  refine body_of ?_
  tidy
  rw [wp_ite]
  refine ⟨fun _ => ?_, fun h1 => ?_⟩
  · intro u' h; cases h
  rw [wp_ite]
  refine ⟨fun _ => ?_, fun h2 => ?_⟩
  · intro u' h; cases h
  have hf := hN k
  have ht : (names N).name k = some N.bytes[(N.start[k]!, N.stop[k]!)]! :=
    ite_eq_left ⟨by show k < N.start.len; omega, by show k < N.stop.len; omega, by show N.stop[k]! ≤ N.bytes.len; omega⟩
  generalize N.start[k]! = a at *
  generalize N.stop[k]! = z at *
  tidy
  refine eachFlow_wp (fun i (st : Int × List Int) => a ≤ i ∧
      Page p u (if b then parted N.bytes[(a, i)]! else N.bytes[(a, i)]!) st.1 st.2)
    ⟨Int.le_refl a, by rw [slice_empty _ (Int.le_refl a)]; cases b <;> exact .start h0 h⟩ ?_ ?_
  · rintro i ⟨v, q⟩ hi hi' ⟨_, st⟩
    have hs := slice_succ N.bytes hf hi (by omega)
    tidy
    rw [wp_ite]
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · call all_wrote _ q v st.2.1 (st.1 ▸ st.2.2.1) on st with v' q' t rfl st'
      refine ⟨by omega, ?_⟩
      rw [hs]; rw [h3.1] at st' ⊢
      simp only [ite_true, parted, List.flatMap_append] at st' ⊢
      rw [h3.2]; exact st'
    · call put_wrote N.bytes[i]! q v st.2.1 (st.1 ▸ st.2.2.1) on st with v' q' t rfl st'
      refine ⟨by omega, ?_⟩
      rw [hs]
      cases b with
      | false => exact st'
      | true =>
        have h4 : N.bytes[i]! ≠ 46 := fun h => h3 ⟨rfl, h⟩
        simp only [ite_true, parted, List.flatMap_append, List.flatMap_cons, h4, ite_false] at st' ⊢; exact st'
  · rintro ⟨v, q⟩ ⟨_, st⟩
    refine st.ends ⟨_, ht, ?_⟩
    by_cases h5 : a ≤ z
    · rw [show max a z = z by omega]
    · rw [slice_empty _ (by omega), slice_empty _ (by omega)]
