module

public import Core.Beobachtung.SchrankenBeweise.Kosten.AufrufEbenen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private def deckt (small large : Option Nat) : Prop :=
  ∀ {a}, small = some a → ∃ b, large = some b ∧ a ≤ b

private theorem deckt_refl (cost : Option Nat) : deckt cost cost :=
  fun same => ⟨_, same, le_rfl⟩

private theorem deckt_some (larger : a ≤ b) : deckt (some a) (some b) := by
  intro n found
  cases found
  exact ⟨b, rfl, larger⟩

private theorem deckt_bind {small large : Option Nat} {f g : Nat → Option Nat}
    (first : deckt small large) (rest : ∀ a b, a ≤ b → deckt (f a) (g b)) :
    deckt (small.bind f) (large.bind g) := by
  intro n cost
  cases lower : small with
  | none => rw [lower, Option.bind_none] at cost; cases cost
  | some a =>
    obtain ⟨b, upper, le⟩ := first lower
    rw [lower, Option.bind_some] at cost
    rw [upper, Option.bind_some]
    exact rest a b le cost

variable {klein gross : Identifier → Nat → Option Nat}

private theorem braced_deckt (oracle : ∀ name site, deckt (klein name site) (gross name site))
    (tree : BracedBlock result before) :
    deckt (schaetzeBracedBlock klein tree) (schaetzeBracedBlock gross tree) := by
  refine @BracedBlock.rec result
    (fun _ _ t => deckt (schaetzeStmt klein t) (schaetzeStmt gross t))
    (fun _ _ t => deckt (schaetzeBlock klein t) (schaetzeBlock gross t))
    (fun _ t => deckt (schaetzeBracedBlock klein t) (schaetzeBracedBlock gross t))
    (fun _ _ _ _ t => deckt (schaetzeArme klein t) (schaetzeArme gross t))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ before tree
  all_goals
    intros
    simp only [schaetzeStmt, schaetzeBlock, schaetzeBracedBlock, schaetzeArme,
      Option.bind_eq_bind, Option.pure_def]
  all_goals first | exact deckt_refl _ | apply oracle | assumption | skip
  · rename_i yesBudget noBudget
    apply deckt_bind yesBudget
    intro y y' hy
    apply deckt_bind noBudget
    intro n n' hn
    refine deckt_some ?_
    omega
  · rename_i bound _ _ _ _ bodyBudget
    apply deckt_bind bodyBudget
    intro n n' le
    have lower := Nat.mul_le_mul_left (boundSchranke bound)
      (Nat.add_le_add_right le Wirkungsklasse.lokal.kostenZeile.kosten)
    intro ticks found
    cases found
    refine ⟨_, rfl, ?_⟩
    omega
  · rename_i lo hi _ _ _ bodyBudget
    apply deckt_bind bodyBudget
    intro n n' le
    have lower := Nat.mul_le_mul_left (forSchranke lo hi)
      (Nat.add_le_add_right le Wirkungsklasse.lokal.kostenZeile.kosten)
    intro ticks found
    cases found
    refine ⟨_, rfl, ?_⟩
    omega
  · rename_i armsBudget
    apply deckt_bind armsBudget
    intro _ _ le
    exact deckt_some (Nat.add_le_add_left le _)
  · rename_i firstBudget restBudget
    apply deckt_bind firstBudget
    intro a a' ha
    apply deckt_bind restBudget
    intro b b' hb
    exact deckt_some (Nat.add_le_add ha hb)
  · rename_i bodyBudget
    apply deckt_bind bodyBudget
    intro a b le
    exact deckt_some
      (Nat.add_le_add_right le Wirkungsklasse.lokal.kostenZeile.kosten)
  · rename_i bodyBudget restBudget
    apply deckt_bind bodyBudget
    intro a a' ha
    apply deckt_bind restBudget
    intro b b' hb
    refine deckt_some ?_
    omega
  · rename_i bodyBudget restBudget
    apply deckt_bind bodyBudget
    intro a a' ha
    apply deckt_bind restBudget
    intro b b' hb
    refine deckt_some ?_
    omega

/-- Enlarging the call oracle preserves defined body costs and only increases
    their numeric results, including costs under branches and loop multipliers. -/
theorem schaetzeBracedBlock_monoton
    (oracle : ∀ name site a, klein name site = some a →
      ∃ b, gross name site = some b ∧ a ≤ b)
    (tree : BracedBlock result before) (cost : schaetzeBracedBlock klein tree = some a) :
    ∃ b, schaetzeBracedBlock gross tree = some b ∧ a ≤ b :=
  braced_deckt (fun name site _ found => oracle name site _ found) tree cost

end Gabbro.Core.Beobachtung
