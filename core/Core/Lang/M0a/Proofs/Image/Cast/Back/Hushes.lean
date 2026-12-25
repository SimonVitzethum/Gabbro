module

public import Core.Lang.M0a.Proofs.Image.Cast.Parts

/-
  The steps of the lines no instruction shows (`Hush`) are the same on every way, and end before a look for an answer:
  so machine A can go ahead to such a look, and machine S comes to it too. And what is told of the lines goes on along
  them with their exchanges (`Told`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {u v w m : Mid} {G : List Exchange → Atom → Regs → Prop} {t : List Exchange}

/-- The lines are at a look for the answer to `q`. -/
def Mid.Looks (u : Mid) (q : Nat) : Prop :=
  u.over = false ∧ ∃ m p k, u.now = .atom (.take m p) k ∧ u.regs.num p = q

theorem quiet_same {e e' : Option Deed} (h : u.Step e v) (h' : u.Step e' w) (hq : Quiet e) (hq' : Quiet e') :
    v = w := by
  cases h with
  | pop | set | present | payload | stop | noRoom | ask => cases h' <;> first | rfl | exact hq'.elim
  | room | drop | send | take | held => exact hq.elim
  | load h1 h2 =>
    cases h' with
    | load h3 h4 =>
      cases h1.symm.trans h3
      cases h2.symm.trans h4
      rfl
  | store h1 _ =>
    cases h' with
    | store h3 _ =>
      cases h1.symm.trans h3
      rfl
  | skip h1 => cases h' with
    | skip => rfl
    | enter h2 => exact absurd h1 h2
  | enter h1 => cases h' with
    | skip h2 => exact absurd h2 h1
    | enter => rfl
  | other h1 => cases h' with
    | other => rfl
    | one h2 => exact absurd h1 h2
  | one h1 => cases h' with
    | other h2 => exact absurd h2 h1
    | one => rfl
  | leave h1 => cases h' with
    | leave => rfl
    | again h2 => exact absurd h1 h2
  | again h1 => cases h' with
    | leave h2 => exact absurd h2 h1
    | again => rfl

/-- There is one way on that no instruction shows. -/
theorem Hush.same (h : Hush u v) (h' : Hush u w) : v = w := by
  cases h with
  | quiet h1 h2 =>
    cases h' with
    | quiet h3 h4 => exact quiet_same h1 h3 h2 h4
    | pick => cases h1
  | pick h1 =>
    cases h' with
    | quiet h3 _ => cases h3
    | pick h3 =>
      cases h1
      cases h3
      rfl

/-- A step of the lines is that no instruction shows, or no such step leaves the same line. -/
theorem Mid.Looks.no {q : Nat} (h : u.Looks q) : ¬ Hush u v := fun hu => by
  obtain ⟨_, _, _, _, h1, _⟩ := h
  cases hu with
  | quiet h2 h3 =>
    cases h2 <;> cases h1
    exact h3
  | pick => cases h1

/-- Where a step shows a look, the lines are at it. -/
theorem Mid.Step.looks {q : Nat} {x : Option Nat} (h : u.Step (some (.look q x)) v) : u.Looks q := by
  cases h
  exact ⟨rfl, _, _, _, rfl, rfl⟩

/-- A look the lines are at finds what it finds. -/
theorem Mid.Looks.step {q : Nat} {x : Option Nat} (h : u.Looks q) (hx : ∀ y ∈ x, y < wordBound) :
    ∃ v, u.Step (some (.look q x)) v ∧ v.over = false := by
  obtain ⟨R, B, L, n, K, o⟩ := u
  obtain ⟨rfl, _, _, _, h1, rfl⟩ := h
  cases (h1 : n = _)
  exact ⟨_, .take hx, rfl⟩

/-- Who went ahead to a look is ahead of all others on the way. -/
theorem hushes_meet {q : Nat} (h : Relation.ReflTransGen Hush u v) (h' : Relation.ReflTransGen Hush u m)
    (hm : m.Looks q) : Relation.ReflTransGen Hush v m := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact h'
  | head h1 _ ih =>
    rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨_, h2, h3⟩
    · exact absurd h1 hm.no
    · exact ih (h1.same h2 ▸ h3)

/-- Two looks on the way are the same. -/
theorem hushes_look {q r : Nat} (h : Relation.ReflTransGen Hush u v) (h' : Relation.ReflTransGen Hush u m)
    (hv : v.Looks r) (hm : m.Looks q) : v = m := by
  rcases Relation.ReflTransGen.cases_head (hushes_meet h h' hm) with h1 | ⟨_, h2, _⟩
  · exact h1
  · exact absurd h2 hv.no

end Gabbro.Core.Lang.M0a.OnS
