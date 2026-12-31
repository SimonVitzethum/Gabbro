import Wp
import Prog.print
/-! # Lists that are filled from the front, and the words of a tree -/
open Gab'

/-- What stands in the first `u` places. -/
abbrev upto {α : Type} (xs : List α) (u : Int) : List α := xs.take u.toNat

theorem len_nonneg {α : Type} (xs : List α) : 0 ≤ xs.len := Int.natCast_nonneg _

theorem get_eq {α : Type} [Inhabited α] (xs : List α) {i : Int} (h : 0 ≤ i) : xs[i]! = xs.getD i.toNat default := by
  show (if 0 ≤ i then xs[i.toNat]? else none).getD default = _
  rw [ite_eq_left h]; exact (List.getD_eq_getElem?_getD ..).symm

theorem set_len {α : Type} (xs : List α) (i : Int) (v : α) : (Gab'.set xs i v).len = xs.len :=
  congrArg Int.ofNat List.length_set

/-- One more value behind the others. -/
theorem upto_set {α : Type} (xs : List α) {u : Int} (v : α) (h0 : 0 ≤ u) (h : u < xs.len) :
    upto (Gab'.set xs u v) (u + 1) = upto xs u ++ [v] := by
  have h1 : u.toNat < xs.length := by unfold List.len at h; omega
  unfold upto Gab'.set
  rw [show (u + 1).toNat = u.toNat + 1 by omega, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
    List.getElem?_set_self h1]; rfl

/-- What a call owes that writes `s` on a page behind its first `u` places. -/
def Wrote {τ : Type} (p : List Int) (u : Int) (P : List Int → Prop) (r : Except τ Int × List Int) : Prop :=
  ∀ u', r.1 = .ok u' → r.2.len = p.len ∧ 0 ≤ u' ∧ u' ≤ p.len ∧ ∃ s, P s ∧ upto r.2 u' = upto p u ++ s

@[elab_as_elim]
theorem Wrote.past {τ : Type} {p : List Int} {u : Int} {P : List Int → Prop} {x : Except τ Int × List Int}
    {Q : Except τ Int × List Int → Prop} (h : Wrote p u P x) (he : ∀ e q, Q (.error e, q))
    (hk : ∀ v q, (∃ s, P s ∧ upto q v = upto p u ++ s) ∧ q.len = p.len ∧ 0 ≤ v ∧ v ≤ p.len → Q (.ok v, q)) : Q x := by
  obtain ⟨r, q⟩ := x
  rcases r with e | v
  · exact he e q
  · obtain ⟨a, b, c, s, d, e⟩ := h v rfl; exact hk v q ⟨⟨s, d, e⟩, a, b, c⟩

/-- One step on where the text says itself what follows. -/
macro "tidy" : tactic => `(tactic|
  try simp only [wp_next, wp_go, wp_again, wp_stop, wp_ret, wp_must_ok])

/-- Past a call that writes on a page: its value, the page, and what `Wrote.past` says of them. -/
macro "call " h:term " with " v:ident q:ident p:rcasesPat : tactic => `(tactic|
  (tidy; refine Wrote.past $h (fun e' q' => ?_) (fun $v:ident $q:ident hh' => ?_)
   · intro _ h'; cases h'
   obtain $p:rcasesPat := hh'; tidy))

theorem put_wrote (c : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = [c]) (Prog.print.put c p u) := by
  unfold Prog.print.put
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => ?_, fun h1 => ?_⟩
  · intro u' h2; cases h2
  · intro u' h2; cases h2
    exact ⟨set_len .., by omega, by omega, _, rfl, upto_set p c h0 (by omega)⟩

theorem line_wrote (n : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = 10 :: List.replicate n.toNat 32) (Prog.print.line n p u) := by
  unfold Prog.print.line
  refine body_of ?_
  call put_wrote 10 p u h0 h with v q ⟨⟨_, rfl, e⟩, l, a, b⟩
  tidy
  refine eachFlow_wp (fun i (st : Int × List Int) => 0 ≤ i ∧ st.2.len = p.len ∧ 0 ≤ st.1 ∧ st.1 ≤ p.len ∧
    upto st.2 st.1 = upto p u ++ 10 :: List.replicate i.toNat 32) ⟨by omega, l, a, b, e⟩ ?_ ?_
  · rintro i ⟨v, q⟩ hi _ ⟨_, l, a, b, e⟩
    dsimp only at l a b e
    call put_wrote 32 q v a (by omega) with v' q' ⟨⟨_, rfl, e'⟩, l', a', b'⟩
    refine ⟨by omega, l'.trans l, a', by omega, ?_⟩
    rw [e', e, show (i + 1).toNat = i.toNat + 1 by omega, List.replicate_succ', List.append_assoc]; rfl
  · rintro ⟨v, q⟩ ⟨_, l, a, b, e⟩ u' h; cases h
    exact ⟨l, a, b, _, by rw [show (max 0 n).toNat = n.toNat by omega], e⟩
