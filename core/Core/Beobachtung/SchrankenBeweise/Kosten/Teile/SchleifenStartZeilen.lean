module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The largest static pass bound recorded at a test address. -/
def grenzenMax : List (Nat × SchleifenGrenze) → Nat → Nat
  | [], _ => 0
  | (pc, bound) :: rest, target => max (if pc = target then bound.paesse else 0) (grenzenMax rest target)

theorem grenzenMax_mem {table : List (Nat × SchleifenGrenze)} {pc : Nat}
    {bound : SchleifenGrenze} (mem : (pc, bound) ∈ table) :
    bound.paesse ≤ grenzenMax table pc := by
  induction table with
  | nil => cases mem
  | cons head tail ih =>
    rcases head with ⟨q, row⟩
    simp only [List.mem_cons] at mem
    simp only [grenzenMax]
    rcases mem with same | tail
    · cases same
      rw [if_pos rfl]
      exact Nat.le_max_left _ _
    · exact (ih tail).trans (Nat.le_max_right _ _)

theorem grenzenMax_append (a b : List (Nat × SchleifenGrenze)) (pc : Nat) :
    grenzenMax (a ++ b) pc = max (grenzenMax a pc) (grenzenMax b pc) := by
  induction a with
  | nil => simp only [List.nil_append, grenzenMax, Nat.zero_max]
  | cons head tail ih =>
    rcases head with ⟨q, row⟩
    simp only [List.cons_append, grenzenMax, ih]
    exact (max_assoc _ _ _).symm

theorem grenzenMax_shift (a : List (Nat × SchleifenGrenze)) (pc shift : Nat) :
    grenzenMax (a.map (fun (q, row) => (q + shift, row))) (pc + shift) = grenzenMax a pc := by
  induction a with
  | nil => simp only [List.map_nil, grenzenMax]
  | cons head tail ih =>
    rcases head with ⟨q, row⟩
    simp only [List.map_cons, grenzenMax]
    by_cases h : q = pc
    · subst q
      rw [if_pos rfl, if_pos rfl, ih]
    · have hne : q + shift ≠ pc + shift := by omega
      rw [if_neg hne, if_neg h, ih]

end Gabbro.Core.Beobachtung
