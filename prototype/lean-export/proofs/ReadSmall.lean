import ReadParts
import GrammarOfStatements
import Unique
import Ends
import Prog.parse.statements
/-! # Names, measures and calls that a statement starts with -/
open Gab' Spec Source Grammar


/-- What a call owes that reads one thing and makes new variables: as `Gets`, but the variables `M` came. -/
def GetsMore {τ α : Type} (L : Env) (o0 : Wds) (s : List Int) (words : α → List Int) (P : α → Env → Int → Prop)
    (x : Except Failure τ × Reading × Wds) : Prop :=
  Owes x fun _ s' => ∃ a M j, P a M j ∧ Stand (L ++ M) j s'.1 ∧ Since o0 (s ++ words a) s'.2

theorem Since.back {o q p : Wds} {ws xs : List Int} (h : Since o ws q) (g : Since q xs p) :
    Since o ws { p with used := q.used } := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := g
  have h3 := h1.len
  have h4 := g1.len
  have h5 := len_nonneg xs
  have h6 : p.all.len = q.all.len + xs.len := by rw [g2, len_append]
  refine ⟨⟨g1.1, h1.2.1, h1.2.2⟩, ?_⟩
  rw [← h2]
  have h7 : p.all.take q.used.toNat = q.all := by
    rw [g2, ← h3]; simp only [List.len, Int.toNat_natCast, List.take_left]
  rw [← h7]
  show p.word.take q.used.toNat = (p.word.take p.used.toNat).take q.used.toNat
  rw [List.take_take, Nat.min_eq_left (by have := h1.2.1; omega)]

theorem Stand.nil {L : Env} {i : Int} {r : Reading} (h : Stand L i r) : Stand (L ++ []) i r := by rwa [List.append_nil]

section
variable {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk)
include h

theorem binder_gets {o0 o : Wds} {s : List Int} (hs : Since o0 s o) :
    Owes (Prog.«parse.statements».binder D r o) fun (_ : Unit) s' => ∃ x, BinderAt D i x ∧ Stand L (i + 1) s'.1 ∧
      Since o0 (s ++ (Source.binder x).words) s'.2 := by
  unfold Prog.«parse.statements».binder
  refine owes_body ?_
  read may_owes h D Prog.desk.UNUSED with b r1 hb
  rcases hb with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · rw [ite_eq_left rfl]
    read leaf_owes hs _ _ with u q h3
    done; exact ⟨none, .inl ⟨h1, rfl⟩, h2, h3⟩
  · rw [ite_eq_right Bool.false_ne_true]
    read take_owes h2 D Prog.desk.NAME with x r2 ⟨rfl, h3, h4⟩
    read leaf_owes hs _ _ with u q h5
    done; exact ⟨some x, .inr ⟨h3, rfl⟩, h4, h5⟩

theorem known_owes {k : Int} {x : Option Name} (hx : BinderAt D k x) :
    Owes (Prog.«parse.statements».known D r k) fun (_ : Unit) r' => Stand (L ++ news x) i r' ∧ Fresh D L x := by
  unfold Prog.«parse.statements».known
  refine owes_body ?_
  room
  rcases hx with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · rw [ite_eq_right (by show ¬ kind D.t k = _; rw [h1]; exact of_decide_eq_true rfl)]
    done; exact ⟨h.nil, fun _ h => nomatch h⟩
  · rw [ite_eq_left h1]
    read declare_owes h D k false with u r1 ⟨h2, h3⟩
    done; exact ⟨h2, fun y hy => by cases hy; exact h3⟩

/-- What `effect` gives: the function that is called and fails or writes, or `ITEMS`. -/
theorem effect_is : (Prog.«parse.statements».effect D r < Prog.desk.ITEMS ∧
    Effect D L i (Prog.«parse.statements».effect D r)) ∨
    (Prog.«parse.statements».effect D r = Prog.desk.ITEMS ∧ NoEffect D L i) := by
  unfold Prog.«parse.statements».effect
  refine body_of (Q := fun x => (x < _ ∧ Effect D L i x) ∨ (x = _ ∧ _)) ?_
  have hc := called_is h D
  generalize Prog.«parse.values».called D r = c at hc ⊢
  dsimp only
  rcases hc with ⟨h1, k, h2⟩ | ⟨h1, h2⟩
  · rw [wp_ite]; refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · tidy; refine .inr ⟨by trivial, fun f k => ?_⟩
      obtain ⟨⟨j, k1⟩, k2, _⟩ := k
      obtain ⟨rfl, -⟩ := h2.det k1
      rcases h3 with h3 | h3
      · omega
      · exact h3 k2
    · rw [not_or, Decidable.not_not] at h3
      rw [wp_ite]; refine ⟨fun h4 => ?_, fun h4 => ?_⟩
      · tidy; exact .inl ⟨h1, ⟨k, h2⟩, h3.2, h4⟩
      · tidy; refine .inr ⟨by trivial, fun f k => ?_⟩
        obtain ⟨⟨j, k1⟩, _, k2⟩ := k
        obtain ⟨rfl, -⟩ := h2.det k1; exact h4 k2
  · rw [ite_eq_left (.inl h1)]; tidy
    exact .inr ⟨by trivial, fun f k => by obtain ⟨⟨j, k1⟩, _⟩ := k; exact h2 _ _ k1⟩

theorem behind_owes : Owes (Prog.«parse.statements».effect_behind D r) fun c r' => Stand L i r' ∧
    ((c < Prog.desk.ITEMS ∧ Effect D L (i + 1) c) ∨ (c = Prog.desk.ITEMS ∧ NoEffect D L (i + 1))) := by
  unfold Prog.«parse.statements».effect_behind
  refine owes_body ?_
  read step_owes h D with u r1 ⟨-, h1⟩
  done
  refine ⟨?_, effect_is h1 D⟩
  rw [h.place]; exact h1.move i h.from0

theorem clause_owes : Owes (Prog.«parse.statements».clause D r) fun (_ : Unit) r' =>
    ∃ j, SkipAt D (i + 1) j ∧ Stand L j r' := by
  unfold Prog.«parse.statements».clause
  refine owes_body ?_
  read step_owes h D with u r1 ⟨-, h1⟩
  rw [h1.peek D]
  refine loop_wp (fun y : Int × Reading × Int => ∃ j, y.2.2 = kind D.t j ∧ Stand L j y.2.1 ∧
    ∀ e, SkipAt D j e → SkipAt D (i + 1) e) ⟨_, rfl, h1, fun _ l => l⟩ ?_ ?_
  · intro ⟨c, r, k⟩ ⟨j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    subst k1
    have k4 := of_decide_eq_true k4
    rw [k2.place] at k4
    room
    read step_owes k2 D with u r2 ⟨-, k5⟩
    refine ⟨⟨_, k5.peek D, k5, fun e l => k3 _ (.next ?_ l)⟩, by omega⟩
    rintro (l | l | l | l | l | ⟨l, l'⟩)
    · exact k4.1 l
    · exact k4.2.1 l
    · exact k4.2.2.1 l
    · exact k4.2.2.2.1 l
    · exact k4.2.2.2.2.1 l
    · exact k4.2.2.2.2.2.elim (fun k => k l) (fun k => l' k)
  · intro ⟨c, r, k⟩ ⟨j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    subst k1
    have k4 := of_decide_eq_false k4
    rw [k2.place] at k4
    done; refine ⟨j, k3 _ (.stop (Classical.not_not.1 fun l => k4 ?_)), k2⟩
    unfold ClauseEnd at l
    refine ⟨fun k => l (.inl k), fun k => l (.inr (.inl k)), fun k => l (.inr (.inr (.inl k))),
      fun k => l (.inr (.inr (.inr (.inl k)))), fun k => l (.inr (.inr (.inr (.inr (.inl k))))), ?_⟩
    by_cases k : kind D.t j = Prog.desk.OTHER
    · exact .inr (Classical.not_not.1 fun k' => l (.inr (.inr (.inr (.inr (.inr ⟨k, k'⟩))))))
    · exact .inl k

theorem measure_owes {o0 o : Wds} {s : List Int} (hs : Since o0 s o) (deep : Int) :
    Owes (Prog.«parse.statements».measure D r o deep) fun b s' => ∃ m j, MeasureAt D L i m j ∧ Stand L j s'.1 ∧
      Since o0 (s ++ forest (m.map Expr.tree).toList) s'.2 ∧ b = m.isSome := by
  unfold Prog.«parse.statements».measure
  refine owes_body ?_
  room
  tidy
  refine loop_wp (fun y : Int × Reading × Wds × Bool => ∃ (m : Option Expr) (j : Int), Stand L j y.2.1 ∧
    Since o0 (s ++ forest (m.map Expr.tree).toList) y.2.2.1 ∧ y.2.2.2 = m.isSome ∧
    (∀ e, MeasureAt D L j none e → MeasureAt D L i m e) ∧
    (m = none → ∀ m' e, MeasureAt D L j m' e → MeasureAt D L i m' e))
    ⟨none, i, h, by rw [show forest _ = [] from rfl, List.append_nil]; exact hs, rfl, fun _ l => l, fun _ _ _ l => l⟩ ?_ ?_
  · intro ⟨c, r, o, b⟩ ⟨m, j, k1, k2, k3, k4, k5⟩ k6
    dsimp only at k1 k2 k3 k4 k5 k6 ⊢
    subst k3
    room
    read may_owes k1 D Prog.desk.DECREASES with b r2 hb
    rcases hb with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
    · rw [ite_eq_left rfl, wp_ite]
      refine ⟨fun _ => by done, fun k7 => ?_⟩
      cases m with
      | some m => exact absurd rfl k7
      | none =>
        rw [show forest _ = [] from rfl, List.append_nil] at k2
        read expression_gets D (deep - 1) h4 k2 with u ⟨r3, q⟩ ⟨e, j2, l1, l2, l3⟩
        refine ⟨⟨some e, j2, l2, ?_, rfl, fun e' l => k5 rfl _ _ (.measure h3 l1 l), fun l => nomatch l⟩, by omega⟩
        rw [show forest _ = e.tree.words from List.append_nil _]; exact l3
    · rw [ite_eq_right Bool.false_ne_true]
      rw [h4.peek D]; tidy
      rw [wp_ite]; refine ⟨fun _ => by done, fun k7 => ?_⟩
      have k8 : kind D.t j = Prog.desk.INVARIANT ∨ kind D.t j = Prog.desk.REQUIRES ∨ kind D.t j = Prog.desk.ENSURES := by
        refine Decidable.not_not.1 fun l => k7 ?_
        rw [not_or, not_or] at l; exact l
      read clause_owes h4 D with u r3 ⟨j2, l1, l2⟩
      exact ⟨⟨m, j2, l2, k2, rfl, fun e l => k4 _ (.clause k8 l1 l), fun l' m' e l => k5 l' _ _ (.clause k8 l1 l)⟩, by omega⟩
  · intro ⟨c, r, o, b⟩ ⟨m, j, k1, k2, k3, k4, k5⟩ k6
    dsimp only at k1 k2 k3 k4 k5 k6 ⊢
    rw [k1.peek D] at k6
    have k6 : kind D.t j = 123 := Decidable.not_not.1 (of_decide_eq_false k6)
    done; exact ⟨m, j, k4 _ (.done k6), k1, k2, k3⟩
end

theorem named_owes {D : Desk} {k : Int} {x : Option Name} (hx : BinderAt D k x) {o0 o : Wds} {s : List Int}
    (hs : Since o0 s o) :
    Owes (Prog.«parse.statements».named D o k) fun (_ : Unit) q => Since o0 (s ++ (Source.binder x).words) q := by
  unfold Prog.«parse.statements».named
  refine owes_body ?_
  room
  rcases hx with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · rw [ite_eq_right (by show ¬ kind D.t k = _; rw [h1]; exact of_decide_eq_true rfl)]
    read leaf_owes hs _ _ with u q h3
    done; exact h3
  · rw [ite_eq_left h1]
    read leaf_owes hs _ _ with u q h3
    done; exact h3

theorem operated_is (t : Int) : (∃ s, Compound t s ∧ Prog.«parse.statements».operated t = Prog.source.PLUS + s.val) ∨
    Prog.«parse.statements».operated t = Prog.source.EXPRESSION := by
  unfold Prog.«parse.statements».operated
  refine body_of (Q := fun x => (∃ s : Fin 18, Compound t s ∧ x = Prog.source.PLUS + s.val) ∨ x = Prog.source.EXPRESSION) ?_
  rw [wp_ite]; refine ⟨fun h => ?_, fun h => ?_⟩
  · exact .inl ⟨0, .inl ⟨h, rfl⟩, rfl⟩
  rw [wp_ite]; refine ⟨fun h => ?_, fun h => ?_⟩
  · exact .inl ⟨1, .inr (.inl ⟨h, rfl⟩), rfl⟩
  rw [wp_ite]; refine ⟨fun h => ?_, fun h => ?_⟩
  · exact .inl ⟨2, .inr (.inr (.inl ⟨h, rfl⟩)), rfl⟩
  rw [wp_ite]; refine ⟨fun h => ?_, fun h => ?_⟩
  · exact .inl ⟨3, .inr (.inr (.inr ⟨h, rfl⟩)), rfl⟩
  exact .inr rfl
