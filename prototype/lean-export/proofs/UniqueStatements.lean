import Unique
import GrammarOfItems
/-! # The grammar reads statements and declarations in one way only -/
open Gab' Source

namespace Grammar

/-- The token kinds of statements and declarations as numbers. -/
macro "words" : tactic => `(tactic| simp only [show code ['{'] = 123 from rfl, show code ['}'] = 125 from rfl,
  show code ['='] = 61 from rfl, show code [';'] = 59 from rfl, show code ['?'] = 63 from rfl,
  show code [':'] = 58 from rfl, show code ['('] = 40 from rfl, show code [')'] = 41 from rfl,
  show code ['+', '='] = 15659 from rfl, show code ['-', '='] = 15661 from rfl, show code ['*', '='] = 15658 from rfl,
  show code ['/', '='] = 15663 from rfl, show code ['['] = 91 from rfl, show code [']'] = 93 from rfl,
  show Prog.desk.NAME = 1 from rfl, show Prog.desk.UNUSED = 29 from rfl, show Prog.desk.LET = 6 from rfl,
  show Prog.desk.MUT = 7 from rfl, show Prog.desk.IF = 8 from rfl, show Prog.desk.ELSE = 9 from rfl,
  show Prog.desk.WHILE = 10 from rfl, show Prog.desk.FOR = 11 from rfl, show Prog.desk.RETURN = 13 from rfl,
  show Prog.desk.FAIL = 14 from rfl, show Prog.desk.BREAK = 15 from rfl, show Prog.desk.CONTINUE = 16 from rfl,
  show Prog.desk.REQUIRES = 22 from rfl, show Prog.desk.ENSURES = 23 from rfl, show Prog.desk.INVARIANT = 24 from rfl,
  show Prog.desk.DECREASES = 25 from rfl, show Prog.desk.END = 0 from rfl, show Prog.desk.MODULE = 28 from rfl,
  show Prog.desk.FN = 5 from rfl, show Prog.desk.RECORD = 18 from rfl, show Prog.desk.UNION = 19 from rfl,
  show Prog.desk.CONST = 17 from rfl, Open, Opens, Closes, Ends, ne_eq] at *)

/-- Two different kinds for one token. -/
macro "differ" : tactic => `(tactic| (exfalso; first | contradiction | (words; omega)))

variable {D : Desk} {L : Env}

theorem BinderAt.det {i : Int} {x x' : Option Name} (h : BinderAt D i x) (h' : BinderAt D i x') : x = x' := by
  rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases h' with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> first | rfl | differ

theorem TypedAt.det {i : Int} {t : Option Ty} {j : Int} (h : TypedAt D L i t j) : Same (TypedAt D L i) t j := by
  intro t' j' h'
  rcases h with ⟨a, x, rfl, b⟩ | ⟨a, rfl, rfl⟩ <;> rcases h' with ⟨c, y, rfl, d⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := b.det d; exact ⟨rfl, rfl⟩
  · exact absurd a c
  · exact absurd c a
  · exact ⟨rfl, rfl⟩

theorem BehindAt.det {t i : Int} {ty : Option Ty} {j : Int} (h : BehindAt D L t i ty j) : Same (BehindAt D L t i) ty j := by
  intro t' j' h'
  rcases h with ⟨a, x, rfl, b⟩ | ⟨a, rfl, rfl⟩ <;> rcases h' with ⟨c, y, rfl, d⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := b.det d; exact ⟨rfl, rfl⟩
  · exact absurd a c
  · exact absurd c a
  · exact ⟨rfl, rfl⟩

theorem CatchAt.det {i : Int} {x : Option Name} {j : Int} (h : CatchAt D i x j) : Same (CatchAt D i) x j := by
  intro t' j' h'
  rcases h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;> rcases h' with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ <;>
    first | exact ⟨rfl, rfl⟩ | contradiction

theorem Effect.det {i : Int} {f f' : Item} (h : Effect D L i f) (h' : Effect D L i f') : f = f' := by
  obtain ⟨⟨k, a⟩, -⟩ := h; obtain ⟨⟨k', b⟩, -⟩ := h'
  exact (a.det b).1

theorem Compound.det {t : Int} {s s' : Fin 18} (h : Compound t s) (h' : Compound t s') : s = s' := by
  unfold Compound at h h'
  rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases h' with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    first | rfl | differ

theorem Compound.ne {t : Int} {s : Fin 18} (h : Compound t s) (h' : t = code ['=']) : False := by
  unfold Compound at h
  rcases h with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> differ

theorem SkipAt.det {i j : Int} (h : SkipAt D i j) : ∀ {j'}, SkipAt D i j' → j = j' := by
  induction h with
  | stop a => intro _ h'; cases h' with
    | stop => rfl
    | next b => exact absurd a b
  | next a _ ih => intro _ h'; cases h' with
    | stop b => exact absurd b a
    | next _ c => exact ih c

theorem MeasureAt.det {i : Int} {m : Option Expr} {j : Int} (h : MeasureAt D L i m j) : Same (MeasureAt D L i) m j := by
  suffices ∀ m' j', MeasureAt D L i m' j' → m = m' ∧ j = j' from fun {_ _} h => this _ _ h
  induction h with
  | done a => intro _ _ h'; cases h' with
    | done => exact ⟨rfl, rfl⟩
    | measure b => differ
    | clause b => rcases b with b | b | b <;> differ
  | measure a b _ ih => intro _ _ h'; cases h' with
    | done c => differ
    | measure _ c d => obtain ⟨rfl, rfl⟩ := b.det c; exact ⟨rfl, (ih _ _ d).2⟩
    | clause c => rcases c with c | c | c <;> differ
  | clause a b _ ih => intro _ _ h'; cases h' with
    | done c => rcases a with a | a | a <;> differ
    | measure c => rcases a with a | a | a <;> differ
    | clause _ c d => obtain rfl := b.det c; exact ih _ _ d

theorem apart {t u v : Int} (h : t = u) (h' : t = v) (n : decide (u = v) = false) : False :=
  of_decide_eq_false n (h.symm.trans h')

instance (t : Int) : Decidable (Open t) := by unfold Open; infer_instance

theorem not_open {t u : Int} (h : Open t) (h' : t = u) (n : decide (Open u) = false) : False :=
  of_decide_eq_false n (h' ▸ h)

/-- Two lines that start with different words. -/
macro "others " a:ident : tactic => `(tactic| (exfalso; first
  | (refine not_open $a (u := ?u) ?h ?n
     case h => assumption
     case n => rfl)
  | exact not_open (by assumption) $a rfl
  | (refine apart $a (v := ?v) ?h ?n
     case h => assumption
     case n => rfl)))

/-- Two readings of a line: the same statements, the same new variables, the same end. -/
abbrev SameLine (D : Desk) (L : Env) (i : Int) (ss : List Stmt) (M : Env) (j : Int) : Prop :=
  ∀ {ss' M' j'}, LineAt D L i ss' M' j' → ss = ss' ∧ M = M' ∧ j = j'

mutual
theorem LineAt.det : ∀ {L i ss M j}, LineAt D L i ss M j → SameLine D L i ss M j
  | _, _, _, _, _, .bind a b c d e f g _ _, _, _, _, h => by
    cases h with
    | bind _ b' c' d' e' _ g' =>
      obtain rfl := b.det b'; obtain rfl := c.det c'; obtain ⟨rfl, rfl⟩ := d.det d'; obtain ⟨rfl, rfl⟩ := g.det g'
      exact ⟨rfl, rfl, rfl⟩
    | bindCall _ b' c' d' _ f' => obtain rfl := b.det b'; obtain ⟨rfl, rfl⟩ := d.det d'; exact absurd f' (f _)
    | _ => others a
  | _, _, _, _, _, .bindCall a b c d e f g k _ _, _, _, _, h => by
    cases h with
    | bind _ b' c' d' _ f' => obtain rfl := b.det b'; obtain ⟨rfl, rfl⟩ := d.det d'; exact absurd f (f' _)
    | bindCall _ b' c' d' e' f' g' k' =>
      obtain rfl := b.det b'; obtain rfl := c.det c'; obtain ⟨rfl, rfl⟩ := d.det d'; obtain ⟨rfl, rfl, rfl⟩ := g.det g'
      obtain ⟨rfl, rfl⟩ := k.det k'; exact ⟨rfl, rfl, rfl⟩
    | _ => others a
  | _, _, _, _, _, .when a b, _, _, _, h => by
    cases h with
    | when _ b' => obtain ⟨rfl, rfl⟩ := b.det b'; exact ⟨rfl, rfl, rfl⟩
    | _ => others a
  | _, _, _, _, _, .while a b c d, _, _, _, h => by
    cases h with
    | «while» _ b' c' d' =>
      obtain ⟨rfl, rfl⟩ := b.det b'; obtain ⟨k, rfl⟩ := c.det c'; cases k; obtain ⟨rfl, rfl⟩ := d.det d'; exact ⟨rfl, rfl, rfl⟩
    | _ => others a
  | _, _, _, _, _, .for a b c d e f g k _, _, _, _, h => by
    cases h with
    | «for» _ b' _ d' _ f' g' k' =>
      obtain rfl := b.det b'; obtain ⟨rfl, rfl⟩ := d.det d'; obtain ⟨rfl, rfl⟩ := f.det f'; obtain ⟨rfl, rfl⟩ := g.det g'
      obtain ⟨rfl, rfl⟩ := k.det k'; exact ⟨rfl, rfl, rfl⟩
    | each _ _ _ d' e' => obtain ⟨rfl, rfl⟩ := d.det d'; exact absurd e e'
    | _ => others a
  | _, _, _, _, _, .each a b c d e g k _, _, _, _, h => by
    cases h with
    | «for» _ _ _ d' e' => obtain ⟨rfl, rfl⟩ := d.det d'; exact absurd e' e
    | each _ b' _ d' _ g' k' =>
      obtain rfl := b.det b'; obtain ⟨rfl, rfl⟩ := d.det d'; obtain ⟨rfl, rfl⟩ := g.det g'
      obtain ⟨rfl, rfl⟩ := k.det k'; exact ⟨rfl, rfl, rfl⟩
    | _ => others a
  | _, _, _, _, _, .retCall a b c d _, _, _, _, h => by
    cases h with
    | retCall _ _ c' d' => obtain ⟨rfl, rfl, rfl⟩ := c.det c'; obtain ⟨rfl, rfl⟩ := d.det d'; exact ⟨rfl, rfl, rfl⟩
    | ret _ b' => exact absurd b (b' _)
    | leave _ b' => exact absurd b (b' _)
    | _ => others a
  | _, _, _, _, _, .ret a b c d _, _, _, _, h => by
    cases h with
    | retCall _ b' => exact absurd b' (b _)
    | ret _ _ _ d' => obtain ⟨rfl, rfl⟩ := d.det d'; exact ⟨rfl, rfl, rfl⟩
    | leave _ _ c' => exact absurd c' c
    | _ => others a
  | _, _, _, _, _, .leave a b c, _, _, _, h => by
    cases h with
    | retCall _ b' => exact absurd b' (b _)
    | ret _ _ c' => exact absurd c c'
    | leave => exact ⟨rfl, rfl, rfl⟩
    | _ => others a
  | _, _, _, _, _, .fail a b _, _, _, _, h => by
    cases h with
    | fail _ b' => obtain ⟨rfl, rfl⟩ := b.det b'; exact ⟨rfl, rfl, rfl⟩
    | _ => others a
  | _, _, _, _, _, .stop a _, _, _, _, h => by
    cases h with
    | stop => exact ⟨rfl, rfl, rfl⟩
    | _ => others a
  | _, _, _, _, _, .again a _, _, _, _, h => by
    cases h with
    | again => exact ⟨rfl, rfl, rfl⟩
    | _ => others a
  | _, _, _, _, _, .inside a b, _, _, _, h => by
    cases h with
    | inside _ b' => obtain ⟨rfl, rfl⟩ := b.det b'; exact ⟨rfl, rfl, rfl⟩
    | _ => others a
  | _, _, _, _, _, .call a b c d _, _, _, _, h => by
    cases h with
    | call _ _ c' d' => obtain ⟨rfl, rfl, rfl⟩ := c.det c'; obtain ⟨rfl, rfl⟩ := d.det d'; exact ⟨rfl, rfl, rfl⟩
    | set _ b' => exact absurd b (b' _)
    | compound _ b' => exact absurd b (b' _)
    | setCall _ b' => exact absurd b (b' _)
    | _ => others a
  | _, _, _, _, _, .set a b c d e f _, _, _, _, h => by
    cases h with
    | call _ b' => exact absurd b' (b _)
    | set _ _ c' _ _ f' => obtain ⟨rfl, rfl⟩ := c.det c'; obtain ⟨rfl, rfl⟩ := f.det f'; exact ⟨rfl, rfl, rfl⟩
    | compound _ _ c' d' => obtain ⟨rfl, rfl⟩ := c.det c'; exact (d'.ne d).elim
    | setCall _ _ c' _ e' => obtain ⟨rfl, rfl⟩ := c.det c'; exact absurd e' (e _)
    | _ => others a
  | _, _, _, _, _, .compound a b c d e _, _, _, _, h => by
    cases h with
    | call _ b' => exact absurd b' (b _)
    | set _ _ c' d' => obtain ⟨rfl, rfl⟩ := c.det c'; exact (d.ne d').elim
    | compound _ _ c' d' e' =>
      obtain ⟨rfl, rfl⟩ := c.det c'; obtain rfl := d.det d'; obtain ⟨rfl, rfl⟩ := e.det e'; exact ⟨rfl, rfl, rfl⟩
    | setCall _ _ c' d' => obtain ⟨rfl, rfl⟩ := c.det c'; exact (d.ne d').elim
    | _ => others a
  | _, _, _, _, _, .setCall a b c d e f g _, _, _, _, h => by
    cases h with
    | call _ b' => exact absurd b' (b _)
    | set _ _ c' _ e' => obtain ⟨rfl, rfl⟩ := c.det c'; exact absurd e (e' _)
    | compound _ _ c' d' => obtain ⟨rfl, rfl⟩ := c.det c'; exact (d'.ne d).elim
    | setCall _ _ c' _ _ f' g' =>
      obtain ⟨rfl, rfl⟩ := c.det c'; obtain ⟨rfl, rfl, rfl⟩ := f.det f'; obtain ⟨rfl, rfl⟩ := g.det g'; exact ⟨rfl, rfl, rfl⟩
    | _ => others a
termination_by structural _ _ _ _ _ h => h

theorem IfAt.det : ∀ {L i s j}, IfAt D L i s j → Same (IfAt D L i) s j
  | _, _, _, _, .when a b c, _, _, h => by
    cases h with
    | when a' b' => obtain ⟨rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; exact ⟨rfl, rfl⟩
    | choose a' b' c' => obtain ⟨rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; exact absurd c' c
    | chain a' b' c' => obtain ⟨rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; exact absurd c' c
  | _, _, _, _, .choose a b c d e, _, _, h => by
    cases h with
    | when a' b' c' => obtain ⟨rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; exact absurd c c'
    | choose a' b' _ _ e' =>
      obtain ⟨rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; obtain ⟨rfl, rfl⟩ := e.det e'; exact ⟨rfl, rfl⟩
    | chain a' b' _ d' => obtain ⟨rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; exact absurd d' d
  | _, _, _, _, .chain a b c d e, _, _, h => by
    cases h with
    | when a' b' c' => obtain ⟨rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; exact absurd c c'
    | choose a' b' _ d' => obtain ⟨rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; exact absurd d d'
    | chain a' b' _ _ e' =>
      obtain ⟨rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; obtain ⟨rfl, rfl⟩ := e.det e'; exact ⟨rfl, rfl⟩
termination_by structural _ _ _ _ h => h

theorem HandlerAt.det : ∀ {L f i n j}, HandlerAt D L f i n j → Same (HandlerAt D L f i) n j
  | _, _, _, _, _, .none a _, _, _, h => by
    cases h with
    | none => exact ⟨rfl, rfl⟩
    | pass b => rw [a] at b; cases b
    | other b => rw [a] at b; cases b
  | _, _, _, _, _, .pass a b _, _, _, h => by
    cases h with
    | none c => rw [a] at c; cases c
    | pass => exact ⟨rfl, rfl⟩
    | other _ c => exact absurd b c
  | _, _, _, _, _, .other a b _ c d _ _, _, _, h => by
    cases h with
    | none c => rw [a] at c; cases c
    | pass _ c => exact absurd c b
    | other _ _ _ c' d' => obtain ⟨rfl, rfl⟩ := c.det c'; obtain ⟨rfl, rfl⟩ := d.det d'; exact ⟨rfl, rfl⟩
termination_by structural _ _ _ _ _ h => h

theorem BodyAt.det : ∀ {L i b j}, BodyAt D L i b j → Same (BodyAt D L i) b j
  | _, _, _, _, .block a b, _, _, h => by
    cases h with
    | block _ b' => exact b.det b'
    | one a' => exact absurd a a'
  | _, _, _, _, .one a b, _, _, h => by
    cases h with
    | block a' => exact absurd a' a
    | one _ b' => obtain ⟨rfl, -, rfl⟩ := b.det b'; exact ⟨rfl, rfl⟩
termination_by structural _ _ _ _ h => h

theorem BlockAt.det : ∀ {L i b j}, BlockAt D L i b j → Same (BlockAt D L i) b j
  | _, _, _, _, .of a, _, _, h => by
    cases h with
    | of a' => obtain ⟨rfl, rfl⟩ := a.det a'; exact ⟨rfl, rfl⟩
termination_by structural _ _ _ _ h => h

theorem InsideAt.det : ∀ {L i ss j}, InsideAt D L i ss j → Same (InsideAt D L i) ss j
  | _, _, _, _, .of _ a, _, _, h => by
    cases h with
    | of _ a' => exact a.det a'
termination_by structural _ _ _ _ h => h

theorem LinesAt.det : ∀ {L i ss j}, LinesAt D L i ss j → Same (LinesAt D L i) ss j
  | _, _, _, _, .done a, _, _, h => by
    cases h with
    | done => exact ⟨rfl, rfl⟩
    | more a' => exact absurd a a'
  | _, _, _, _, .more a b c, _, _, h => by
    cases h with
    | done a' => exact absurd a' a
    | more _ b' c' => obtain ⟨rfl, rfl, rfl⟩ := b.det b'; obtain ⟨rfl, rfl⟩ := c.det c'; exact ⟨rfl, rfl⟩
termination_by structural _ _ _ _ h => h
end

theorem PassAt.det {n : Nat} {i j : Int} (h : PassAt D n i j) : ∀ {j'}, PassAt D n i j' → j = j' := by
  induction h with
  | over a => intro _ h'; cases h' with
    | over => rfl
    | «in» b => rcases a with a | a <;> rcases b with b | b | b <;> differ
    | out b => rcases a with a | a <;> rcases b with b | b | b <;> differ
    | last b => rcases a with a | a <;> differ
    | semicolon b => rcases a with a | a <;> differ
    | other b => exact absurd a b
  | «in» a _ ih => intro _ h'; cases h' with
    | over b => rcases b with b | b <;> rcases a with a | a | a <;> differ
    | «in» _ b => exact ih b
    | out b => rcases a with a | a | a <;> rcases b with b | b | b <;> differ
    | last b => rcases a with a | a | a <;> differ
    | semicolon b => rcases a with a | a | a <;> differ
    | other _ b => exact absurd a b
  | out a c _ ih => intro _ h'; cases h' with
    | over b => rcases b with b | b <;> rcases a with a | a | a <;> differ
    | «in» b => rcases a with a | a | a <;> rcases b with b | b | b <;> differ
    | out _ _ b => exact ih b
    | last b => exact absurd ⟨rfl, b⟩ c
    | other _ _ b => exact absurd a b
  | last a => intro _ h'; cases h' with
    | over b => rcases b with b | b <;> differ
    | «in» b => rcases b with b | b | b <;> differ
    | out _ b => exact absurd ⟨rfl, a⟩ b
    | last => rfl
    | other _ _ b => exact absurd (.inr (.inr a)) b
  | semicolon a => intro _ h'; cases h' with
    | over b => rcases b with b | b <;> differ
    | «in» b => rcases b with b | b | b <;> differ
    | semicolon => rfl
    | other _ _ _ b => exact absurd ⟨rfl, a⟩ b
  | other a b c d _ ih => intro _ h'; cases h' with
    | over a' => exact absurd a' a
    | «in» b' => exact absurd b' b
    | out c' => exact absurd c' c
    | last b' => exact absurd (.inr (.inr b')) c
    | semicolon b' => exact absurd ⟨rfl, b'⟩ d
    | other _ _ _ _ e => exact ih e

theorem LentAt.det {i : Int} {b : Bool} {j : Int} (h : LentAt D i b j) : Same (LentAt D i) b j := by
  intro _ _ h'
  rcases h with ⟨a, b, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;> rcases h' with ⟨c, d, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd ⟨a, b⟩ c
  · exact absurd ⟨c, d⟩ a
  · exact ⟨rfl, rfl⟩

theorem ParamsAt.det {i : Int} {ps : List Param} {M : Env} {j : Int} (h : ParamsAt D L i ps M j) :
    ∀ {ps' M' j'}, ParamsAt D L i ps' M' j' → ps = ps' ∧ M = M' ∧ j = j' := by
  induction h with
  | done a => intro _ _ _ h'; cases h' with
    | done => exact ⟨rfl, rfl, rfl⟩
    | more b => differ
  | more a b c d e _ _ ih => intro _ _ _ h'; cases h' with
    | done b => differ
    | more _ _ c' d' e' _ f' =>
      obtain ⟨rfl, rfl⟩ := c.det c'; obtain ⟨rfl, rfl⟩ := d.det d'; obtain rfl := e.det e'
      obtain ⟨rfl, rfl, rfl⟩ := ih f'; exact ⟨rfl, rfl, rfl⟩

theorem FunctionAt.det {i c : Int} {f f' : Function} (h : FunctionAt D i c f) (h' : FunctionAt D i c f') : f = f' := by
  obtain ⟨_, _, _, a, b, d, _, e, g⟩ := h
  obtain ⟨_, _, _, a', b', d', _, e', g'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := a.det a'; obtain ⟨rfl, rfl⟩ := b.det b'; obtain ⟨rfl, rfl⟩ := d.det d'
  obtain ⟨rfl, rfl⟩ := e.det e'; obtain ⟨rfl, rfl⟩ := g.det g'; rfl

theorem MembersAt.det {i : Int} {ms : List (Name × Ty)} {j : Int} (h : MembersAt D i ms j) :
    ∀ {ms' j'}, MembersAt D i ms' j' → ms = ms' ∧ j = j' := by
  induction h with
  | done a => intro _ _ h'; cases h' with
    | done => exact ⟨rfl, rfl⟩
    | invariant b => differ
    | member b => exact absurd a b
  | invariant a b _ ih => intro _ _ h'; cases h' with
    | done c => differ
    | invariant _ b' c' => obtain rfl := b.det b'; exact ih c'
    | member _ c => exact absurd a c
  | member a b c _ _ d _ _ ih => intro _ _ h'; cases h' with
    | done a' => exact absurd a' a
    | invariant b' => exact absurd b' b
    | member _ _ c' _ _ d' _ e' =>
      obtain rfl := c.det c'; obtain ⟨rfl, rfl⟩ := d.det d'; obtain ⟨rfl, rfl⟩ := ih e'; exact ⟨rfl, rfl⟩

theorem CarriedAt.det {i : Int} {ts : List Ty} {j : Int} (h : CarriedAt D i ts j) :
    ∀ {ts' j'}, CarriedAt D i ts' j' → ts = ts' ∧ j = j' := by
  induction h with
  | done a => intro _ _ h'; cases h' with
    | done => exact ⟨rfl, rfl⟩
    | more b => exact absurd a b
  | more a _ b c _ ih => intro _ _ h'; cases h' with
    | done a' => exact absurd a' a
    | more _ _ b' c' d' =>
      obtain ⟨rfl, rfl⟩ := b.det b'; obtain rfl := c.det c'; obtain ⟨rfl, rfl⟩ := ih d'; exact ⟨rfl, rfl⟩

theorem CasesAt.det {i : Int} {cs : List (Name × List Ty)} {j : Int} (h : CasesAt D i cs j) :
    ∀ {cs' j'}, CasesAt D i cs' j' → cs = cs' ∧ j = j' := by
  induction h with
  | done a => intro _ _ h'; cases h' with
    | done => exact ⟨rfl, rfl⟩
    | bare b => differ
    | carries b => differ
  | bare a b _ ih => intro _ _ h'; cases h' with
    | done a' => differ
    | bare _ _ c' => obtain ⟨rfl, rfl⟩ := ih c'; exact ⟨rfl, rfl⟩
    | carries _ b' => differ
  | carries a b c _ _ ih => intro _ _ h'; cases h' with
    | done a' => differ
    | bare _ b' => differ
    | carries _ _ c' _ d' => obtain ⟨rfl, rfl⟩ := c.det c'; obtain ⟨rfl, rfl⟩ := ih d'; exact ⟨rfl, rfl⟩

/-- **One declaration, one tree.** -/
theorem DeclAt.det {i c : Int} {d d' : Decl} (h : DeclAt D i c d) (h' : DeclAt D i c d') : d = d' := by
  cases h with
  | function a b => cases h' with
    | function _ b' => rw [b.det b']
    | record a' => differ
    | union a' => differ
    | constant a' => differ
  | record a _ _ _ b => cases h' with
    | function a' => differ
    | record _ _ _ _ b' => rw [(b.det b').1]
    | union a' => differ
    | constant a' => differ
  | union a _ _ _ b => cases h' with
    | function a' => differ
    | record a' => differ
    | union _ _ _ _ b' => rw [(b.det b').1]
    | constant a' => differ
  | constant a _ _ _ b _ e => cases h' with
    | function a' => differ
    | record a' => differ
    | union a' => differ
    | constant _ _ _ _ b' _ e' => obtain ⟨rfl, rfl⟩ := b.det b'; rw [(e.det e').1]

#print axioms DeclAt.det

end Grammar
