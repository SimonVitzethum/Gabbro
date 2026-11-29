module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Ast.Semantik.Elaborierung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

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


/-- The setup reservation is read before the last initialisation tick. The
    installed counter then prices the condition and the test at their exact
    emitted offsets. The number of body ticks is a cost, separate from offsets. -/
theorem schleifenRestZeilen_startTest (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) (nonempty : 0 < init) :
    let layout := schleifenRestZeilen tail test init condition body cleanup passes
    let atTest : KostenRestZeile :=
      ⟨1 + cleanup + tail.fest, (test, body + 1 + condition + 1) :: tail.paesse⟩
    layout.1[init - 1]? =
      some (tail.zahle (condition + schleifenTestRest condition body cleanup passes + 1)) ∧
    layout.1[init]? = some (atTest.zahle condition) ∧
    layout.1[init + condition]? = some atTest := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · let setup := tail.zahle (condition + schleifenTestRest condition body cleanup passes)
    change ((setup.vor init ++ _) ++ _)[init - 1]? =
      some (tail.zahle (condition + schleifenTestRest condition body cleanup passes + 1))
    have inside : init - 1 < init := by omega
    rw [List.append_assoc, List.getElem?_append_left (by rwa [KostenRestZeile.vor_laenge]),
      KostenRestZeile.vor_an _ _ _ inside, show init - (init - 1) = 1 by omega]
    simp only [setup, KostenRestZeile.zahle]
    congr 2 <;> omega
  · unfold schleifenRestZeilen
    dsimp only
    rw [List.append_assoc,
      List.getElem?_append_right (by rw [KostenRestZeile.vor_laenge]),
      KostenRestZeile.vor_laenge, Nat.sub_self]
    by_cases nonzero : 0 < condition
    · rw [List.getElem?_append_left (by rwa [KostenRestZeile.vor_laenge]),
        KostenRestZeile.vor_an _ _ _ nonzero, Nat.sub_zero]
    · have zero : condition = 0 := by omega
      subst condition
      simp only [KostenRestZeile.vor, List.range_zero, List.map_nil, List.nil_append,
        List.getElem?_cons_zero, KostenRestZeile.zahle, Nat.zero_add]
  · unfold schleifenRestZeilen
    dsimp only
    rw [List.getElem?_append_right (by
        simp only [List.length_append, KostenRestZeile.vor_laenge]
        exact le_rfl),
      List.length_append, KostenRestZeile.vor_laenge, KostenRestZeile.vor_laenge,
      Nat.sub_self, List.getElem?_cons_zero]

end Gabbro.Core.Beobachtung
