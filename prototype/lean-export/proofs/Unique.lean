import Leaves
/-!
# The grammar reads a token in one way only

Two readings that start at the same token are the same and end at the same token.
-/
open Gab' Source

namespace Grammar

/-- The token kinds as numbers. -/
macro "kinds" : tactic => `(tactic| simp only [show code ['!'] = 33 from rfl, show code ['&'] = 38 from rfl,
  show code ['*'] = 42 from rfl, show code ['('] = 40 from rfl, show code [')'] = 41 from rfl,
  show code ['['] = 91 from rfl, show code [']'] = 93 from rfl, show code ['.'] = 46 from rfl,
  show code [','] = 44 from rfl, show code [';'] = 59 from rfl, show code [':'] = 58 from rfl,
  show code ['.', '.', '<'] = 3943982 from rfl,
  show Prog.desk.NAME = 1 from rfl, show Prog.desk.NUMBER = 2 from rfl, show Prog.desk.LETTER = 3 from rfl,
  show Prog.desk.STRING = 4 from rfl, show Prog.desk.AS = 26 from rfl, show Prog.desk.MUT = 7 from rfl,
  Plain, ne_eq] at *)

/-- Two different kinds for one token. -/
macro "clash" : tactic => `(tactic| (exfalso; first | (kinds <;> omega) | contradiction))

theorem Comma.det {D : Desk} {t i j j' : Int} (h : Comma D t i j) (h' : Comma D t i j') : j = j' := by
  rcases h with ⟨a, b⟩ | ⟨a, -, b⟩ <;> rcases h' with ⟨c, d⟩ | ⟨c, -, d⟩ <;> first | omega | contradiction

theorem May.det {D : Desk} {t i j j' : Int} (h : May D t i j) (h' : May D t i j') : j = j' := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨c, d⟩ | ⟨c, d⟩ <;> first | omega | contradiction

theorem Label.det {D : Desk} {p i j j' : Int} (h : Label D p i j) (h' : Label D p i j') : j = j' := by
  rcases h with ⟨a, a', _, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨c, c', _, d⟩ | ⟨c, d⟩ <;>
    first | omega | exact absurd ⟨‹_›, ‹_›⟩ ‹¬ (_ ∧ _)›

theorem Means.ne {D : Desk} {L : Env} {i c j : Int} (h : Means D L i c j) (h' : MeansNone D L i) : False := h' _ _ h
theorem Called.ne {D : Desk} {L : Env} {i c j : Int} (h : Called D L i c j) (h' : CalledNone D L i) : False := h' _ _ h

theorem Called.det {D : Desk} {L : Env} {i c c' j j' : Int} (h : Called D L i c j) (h' : Called D L i c' j') :
    c = c' ∧ j = j' := h.1.det h'.1

theorem LengthAt.det {D : Desk} {L : Env} {i j j' : Int} (h : LengthAt D L i j) (h' : LengthAt D L i j') : j = j' := by
  cases h <;> cases h' <;> first | rfl | contradiction | (unfold Long at *; clash)

theorem TypeAt.det {D : Desk} {L : Env} {i j : Int} {t : Ty} (h : TypeAt D L i t j) : ∀ {t' j'}, TypeAt D L i t' j' →
    t = t' ∧ j = j' := by
  induction h with
  | borrow a _ ih => intro t' j' h'; cases h' with
    | borrow _ b => exact ih b
    | _ => clash
  | list a b _ _ ih => intro t' j' h'; cases h' with
    | list _ b' _ c => have := b.det b'; subst this; obtain ⟨rfl, rfl⟩ := ih c; exact ⟨rfl, rfl⟩
    | _ => clash
  | named a b c => intro t' j' h'; cases h' with
    | named _ _ c' => obtain ⟨rfl, rfl⟩ := c.det c'; exact ⟨rfl, rfl⟩
    | bool _ _ c' => exact (c' _ _ c).elim
    | integer _ _ c' => exact (c' _ _ c).elim
    | _ => clash
  | bool a b c => intro t' j' h'; cases h' with
    | named _ _ c' => exact (c _ _ c').elim
    | bool => exact ⟨rfl, rfl⟩
    | _ => clash
  | integer a b c => intro t' j' h'; cases h' with
    | named _ _ c' => exact (c _ _ c').elim
    | integer => exact ⟨rfl, rfl⟩
    | _ => clash

theorem Codes.det {t : Bool} {bs cs : List Int} (h : Codes t bs cs) : ∀ {cs'}, Codes t bs cs' → cs = cs' := by
  have hx : Grammar.single (code ['x']) = none := rfl
  induction h with
  | done => intro _ h'; cases h'; rfl
  | plain a b _ ih => intro _ h'; cases h' with
    | plain _ _ c => rw [ih c]
    | single | hex => exact absurd rfl a
  | single a _ ih => intro _ h'; cases h' with
    | plain c => exact absurd rfl c
    | single c d => rw [ih d, Option.some.inj (a.symm.trans c)]
    | hex => rw [hx] at a; cases a
  | hex a b _ ih => intro _ h'; cases h' with
    | plain c => exact absurd rfl c
    | single c => rw [hx] at c; cases c
    | hex c d e => rw [ih e, Option.some.inj (a.symm.trans c), Option.some.inj (b.symm.trans d)]

theorem IsSign.det {t : Int} {s s' : Fin 18} (h : IsSign t s) (h' : IsSign t s') : s = s' := by
  have h1 := (sign_is t s h).symm.trans (sign_is t s' h')
  exact Fin.ext (by omega)

/-- The two readings of a family: they are the same one. -/
abbrev Same {α : Type} (P : α → Int → Prop) (a : α) (j : Int) : Prop := ∀ {a' j'}, P a' j' → a = a' ∧ j = j'

variable {D : Desk} {L : Env}

theorem as_no_sign {t : Int} {s : Fin 18} (h : t = Prog.desk.AS) (k : IsSign t s) : False := by
  subst h; revert k; unfold IsSign; revert s; decide

theorem way_inj {a b : Way} (h : a.step = b.step) : a = b := by cases a <;> cases b <;> cases h <;> rfl

theorem place_inj {s s' : Spot} (h : s.place = s'.place) : s = s' := by
  obtain ⟨x, a⟩ := s; obtain ⟨y, b⟩ := s'
  unfold Spot.place at h
  injection h with _ h1 h2
  dsimp only at h1 h2
  rw [h1, (List.map_inj_right fun _ _ l => way_inj l).1 h2]

mutual
theorem ExprAt.det : ∀ {i e j}, ExprAt D L i e j → Same (ExprAt D L i) e j
  | _, _, _, .of a b, _, _, .of c d => by
    obtain ⟨rfl, rfl⟩ := a.det c
    obtain ⟨rfl, rfl⟩ := b.det d
    exact ⟨rfl, rfl⟩
termination_by structural _ _ _ h => h
theorem RestAt.det : ∀ {b i ps j}, RestAt D L b i ps j → Same (RestAt D L b i) ps j
  | _, _, _, _, .stop a b, _, _, h => by
    cases h with
    | stop => exact ⟨rfl, rfl⟩
    | cast c => exact absurd c a
    | claim c => exact absurd c (b _)
    | sign c => exact absurd c (b _)
  | _, _, _, _, .cast a _ c, _, _, h => by
    cases h with
    | stop d => exact absurd a d
    | cast _ _ d => exact c.det d
    | claim d => exact (as_no_sign a d).elim
    | sign d => exact (as_no_sign a d).elim
  | _, _, _, _, .claim a b c d, _, _, h => by
    cases h with
    | stop _ e => exact absurd a (e _)
    | cast e => exact (as_no_sign e a).elim
    | claim e _ f g => obtain rfl := a.det e; obtain ⟨rfl, rfl⟩ := c.det f; obtain ⟨rfl, rfl⟩ := d.det g; exact ⟨rfl, rfl⟩
    | sign e f => obtain rfl := a.det e; omega
  | _, _, _, _, .sign a b _ c d, _, _, h => by
    cases h with
    | stop _ e => exact absurd a (e _)
    | cast e => exact (as_no_sign e a).elim
    | claim e f => obtain rfl := a.det e; omega
    | sign e _ _ f g => obtain rfl := a.det e; obtain ⟨rfl, rfl⟩ := c.det f; obtain ⟨rfl, rfl⟩ := d.det g; exact ⟨rfl, rfl⟩
termination_by structural _ _ _ _ h => h
theorem PartAt.det : ∀ {i e j}, PartAt D L i e j → Same (PartAt D L i) e j
  | _, _, _, .not a b, _, _, h => by
    cases h with
    | not _ c => obtain ⟨rfl, rfl⟩ := b.det c; exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .borrow a b c, _, _, h => by
    cases h with
    | borrow _ _ d => exact c.det d
    | borrowed _ d => rw [b] at d; cases d
    | _ => clash
  | _, _, _, .borrowed a b c, _, _, h => by
    cases h with
    | borrow _ d => rw [b] at d; cases d
    | borrowed _ _ d => obtain ⟨rfl, rfl⟩ := c.det d; exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .number a b, _, _, h => by
    cases h with
    | number => exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .letter a b, _, _, h => by
    cases h with
    | letter _ c => cases b.det c; exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .text a b, _, _, h => by
    cases h with
    | text _ c => cases b.det c; exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .group a b c, _, _, h => by
    cases h with
    | group _ d => obtain ⟨rfl, rfl⟩ := b.det d; exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .one a b c, _, _, h => by
    cases h with
    | one _ d => obtain ⟨rfl, rfl⟩ := b.det d; exact ⟨rfl, rfl⟩
    | array _ d => obtain ⟨rfl, rfl⟩ := b.det d; clash
    | repeated _ d => obtain ⟨rfl, rfl⟩ := b.det d; clash
    | _ => clash
  | _, _, _, .array a b c d, _, _, h => by
    cases h with
    | one _ e => obtain ⟨rfl, rfl⟩ := b.det e; clash
    | array _ e _ f => obtain ⟨rfl, rfl⟩ := b.det e; obtain ⟨rfl, rfl⟩ := d.det f; exact ⟨rfl, rfl⟩
    | repeated _ e => obtain ⟨rfl, rfl⟩ := b.det e; clash
    | _ => clash
  | _, _, _, .repeated a b c d _, _, _, h => by
    cases h with
    | one _ e => obtain ⟨rfl, rfl⟩ := b.det e; clash
    | array _ e => obtain ⟨rfl, rfl⟩ := b.det e; clash
    | repeated _ e _ f => obtain ⟨rfl, rfl⟩ := b.det e; obtain ⟨rfl, rfl⟩ := d.det f; exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .case a b c, _, _, h => by
    cases h with
    | case => exact ⟨rfl, rfl⟩
    | cases _ _ d => exact absurd d c
    | _ => clash
  | _, _, _, .cases a b c d, _, _, h => by
    cases h with
    | case _ _ e => exact absurd c e
    | cases _ _ _ e => obtain ⟨rfl, rfl⟩ := d.det e; exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .yes a b, _, _, h => by
    cases h with
    | yes => exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .no a b c, _, _, h => by
    cases h with
    | no => exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .place a b c d _ e, _, _, h => by
    cases h with
    | place _ _ _ _ _ f => obtain ⟨rfl, rfl⟩ := e.det f; exact ⟨rfl, rfl⟩
    | made _ _ _ f => exact (f.ne d).elim
    | call _ _ _ _ _ _ f => cases f with | of f => exact (f.ne d).elim
    | _ => clash
  | _, _, _, .made a b c d e f, _, _, h => by
    cases h with
    | place _ _ _ g => exact (d.ne g).elim
    | made _ _ _ g _ k => obtain ⟨rfl, rfl⟩ := d.det g; obtain ⟨rfl, rfl⟩ := f.det k; exact ⟨rfl, rfl⟩
    | call _ _ _ k _ _ g => cases g with | of g => obtain ⟨rfl, rfl⟩ := d.det g; rw [e] at k; exact absurd k (by decide)
    | _ => clash
  | _, _, _, .call (as := as) a b c d e f g, _, _, h => by
    cases h with
    | place _ _ _ k => cases g with | of g => exact (g.ne k).elim
    | made _ _ _ k l => cases g with | of g => obtain ⟨rfl, rfl⟩ := g.det k; rw [d] at l; exact absurd l (by decide)
    | call _ _ _ _ _ _ k =>
      obtain ⟨rfl, l, rfl⟩ := g.det k
      exact ⟨by rw [(List.map_inj_right fun _ _ l => by cases l; rfl).1 l], rfl⟩
    | _ => clash
termination_by structural _ _ _ h => h
theorem ListAt.det : ∀ {t i es j}, ListAt D L t i es j → Same (ListAt D L t i) es j
  | _, _, _, _, .done a, _, _, h => by
    cases h with
    | done => exact ⟨rfl, rfl⟩
    | more b => exact absurd a b
  | _, _, _, _, .more a b c d, _, _, h => by
    cases h with
    | done e => exact absurd e a
    | more _ e f g =>
      obtain ⟨rfl, rfl⟩ := b.det e; obtain rfl := c.det f; obtain ⟨rfl, rfl⟩ := d.det g; exact ⟨rfl, rfl⟩
termination_by structural _ _ _ _ h => h
theorem FieldsAt.det : ∀ {i es j}, FieldsAt D L i es j → Same (FieldsAt D L i) es j
  | _, _, _, .done a, _, _, h => by
    cases h with
    | done => exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .named a a' b c d, _, _, h => by
    cases h with
    | named _ _ e f g =>
      obtain ⟨rfl, rfl⟩ := b.det e; obtain rfl := c.det f; obtain ⟨rfl, rfl⟩ := d.det g; exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .short a a' _ _ c d, _, _, h => by
    cases h with
    | short _ _ _ _ f g => obtain rfl := c.det f; obtain ⟨rfl, rfl⟩ := d.det g; exact ⟨rfl, rfl⟩
    | _ => clash
termination_by structural _ _ _ h => h
theorem PlaceAt.det : ∀ {i p j}, PlaceAt D L i p j → Same (PlaceAt D L i) p j
  | _, _, _, .constant a _ b, _, _, h => by
    cases h with
    | constant c _ d => obtain ⟨rfl, rfl⟩ := a.det c; obtain ⟨rfl, rfl⟩ := b.det d; exact ⟨rfl, rfl⟩
    | name c => exact (a.ne c).elim
  | _, _, _, .name a _ _ b, _, _, h => by
    cases h with
    | constant c => exact (c.ne a).elim
    | name _ _ _ d => obtain ⟨rfl, rfl⟩ := b.det d; exact ⟨rfl, rfl⟩
termination_by structural _ _ _ h => h
theorem StepsAt.det : ∀ {i ss j}, StepsAt D L i ss j → Same (StepsAt D L i) ss j
  | _, _, _, .stop a b, _, _, h => by
    cases h with
    | stop => exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .field a _ _ b, _, _, h => by
    cases h with
    | field _ _ _ c => obtain ⟨rfl, rfl⟩ := b.det c; exact ⟨rfl, rfl⟩
    | _ => clash
  | _, _, _, .index a b _ c, _, _, h => by
    cases h with
    | index _ d _ e => obtain ⟨rfl, rfl⟩ := b.det d; obtain ⟨rfl, rfl⟩ := c.det e; exact ⟨rfl, rfl⟩
    | range _ d => obtain ⟨rfl, rfl⟩ := b.det d; clash
    | _ => clash
  | _, _, _, .range a b _ c _ d, _, _, h => by
    cases h with
    | index _ e => obtain ⟨rfl, rfl⟩ := b.det e; clash
    | range _ e _ f _ g =>
      obtain ⟨rfl, rfl⟩ := b.det e; obtain ⟨rfl, rfl⟩ := c.det f; obtain ⟨rfl, rfl⟩ := d.det g; exact ⟨rfl, rfl⟩
    | _ => clash
termination_by structural _ _ _ h => h
theorem CallAt.det : ∀ {i f as j}, CallAt D L i f as j → ∀ {f' as' j'}, CallAt D L i f' as' j' → f = f' ∧ as = as' ∧ j = j'
  | _, _, _, _, .of a b, _, _, _, .of c d => by
    obtain ⟨rfl, rfl⟩ := a.det c; obtain ⟨rfl, rfl⟩ := b.det d; exact ⟨rfl, rfl, rfl⟩
termination_by structural _ _ _ _ h => h
theorem ArgsAt.det : ∀ {p b i as j}, ArgsAt D L p b i as j → Same (ArgsAt D L p b i) as j
  | _, _, _, _, _, .done a, _, _, h => by
    cases h with
    | done => exact ⟨rfl, rfl⟩
    | _ => contradiction
  | _, _, _, _, _, .value a b c d e f, _, _, h => by
    cases h with
    | value _ b' _ d' e' f' =>
      obtain rfl := b.det b'; obtain ⟨rfl, rfl⟩ := d.det d'; obtain rfl := e.det e'; obtain ⟨rfl, rfl⟩ := f.det f'
      exact ⟨rfl, rfl⟩
    | _ => contradiction
  | _, _, _, _, _, .lent a b c d e f g k, _, _, h => by
    cases h with
    | lent _ b' _ d' e' f' g' k' =>
      obtain rfl := b.det b'; obtain rfl := d.det d'; obtain rfl := e.det e'; obtain ⟨rfl, rfl⟩ := f.det f'
      obtain rfl := g.det g'; obtain ⟨rfl, rfl⟩ := k.det k'; exact ⟨rfl, rfl⟩
    | _ => contradiction
termination_by structural _ _ _ _ _ h => h
theorem ValueAt.det : ∀ {i e j}, ValueAt D L i e j → Same (ValueAt D L i) e j
  | _, _, _, .own a b, _, _, h => by
    cases h with
    | own => exact ⟨rfl, rfl⟩
    | of c => exact absurd ⟨a, b⟩ c
  | _, _, _, .of a b, _, _, h => by
    cases h with
    | own c d => exact absurd ⟨c, d⟩ a
    | of _ c => exact b.det c
termination_by structural _ _ _ h => h
theorem ChangedAt.det : ∀ {i p j}, ChangedAt D L i p j → Same (ChangedAt D L i) p j
  | _, _, _, .of (s := s) a _ b, _, _, .of (s := s') c _ d => by
    obtain rfl := a.det c
    obtain ⟨k, rfl⟩ := b.det d
    exact ⟨place_inj k, rfl⟩
termination_by structural _ _ _ h => h
end

#print axioms ChangedAt.det
end Grammar
