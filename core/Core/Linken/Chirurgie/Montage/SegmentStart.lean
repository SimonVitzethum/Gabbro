module

public import Core.Linken.Chirurgie.Montage.Band

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The segment predicate at a cut `i`: from `i` through `t` the acting context stays running in
    the band, is never poised at the generated bridge, and no tick in `[i,t)` crashes. -/
def segmentPredicate (plan : Bauplan) (m : Modul) (off : Nat) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (t i : Nat) : Prop :=
  (∀ j, i ≤ j → j ≤ t →
      off ≤ ((ρ.zeit.zustand j).lokal c).pc ∧
      ((ρ.zeit.zustand j).lokal c).pc < off + m.fragment.code.length ∧
      (ρ.zeit.zustand j).status c = .laeuft ∧
      ¬ (((ρ.zeit.zustand j).lokal c).pc = off + m.fragment.code.length - 1 ∧
          kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand j) c = some (.springe 1))) ∧
  (∀ j, i ≤ j → j < t →
      ¬ AbsturzAngeboten ((verknuepfteFragmente plan).einheit plan.plattform).katalog ρ.hw j)

/-- The guard cut satisfies the segment predicate: the guard use fixes the band, a head makes the
    context running, and a guarded instruction is never the bridge. -/
theorem segmentPredicate_bei_guard (plan : Bauplan) (m : Modul) (off : Nat) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (t : Nat)
    (hoffle : off ≤ ((ρ.zeit.zustand t).lokal c).pc)
    (hofflt : ((ρ.zeit.zustand t).lokal c).pc < off + m.fragment.code.length)
    (hstatus : (ρ.zeit.zustand t).status c = .laeuft)
    (hnotbridge : kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand t) c ≠ some (.springe 1)) :
    segmentPredicate plan m off c ρ t t := by
  refine ⟨?_, ?_⟩
  · intro j hj hj'
    have hjt : j = t := by omega
    subst j
    refine ⟨hoffle, hofflt, hstatus, ?_⟩
    intro h
    exact hnotbridge h.2
  · intro j hj hj'
    omega

/-- The minimal segment start exists and is either cut zero or preceded by a cut at which the
    predicate fails. This is the arithmetic half of the boundary analysis. -/
theorem segment_start_existiert (plan : Bauplan) (m : Modul) (off : Nat) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (t : Nat)
    (ht : segmentPredicate plan m off c ρ t t) :
    ∃ i₀, i₀ ≤ t ∧ segmentPredicate plan m off c ρ t i₀ ∧
      (i₀ = 0 ∨ ∀ k, k < i₀ → ¬ segmentPredicate plan m off c ρ t k) := by
  classical
  let P := segmentPredicate plan m off c ρ t
  have hex : ∃ i, P i := ⟨t, ht⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ht, Nat.find_spec hex, ?_⟩
  by_cases h : Nat.find hex = 0
  · exact Or.inl h
  · exact Or.inr (fun k hk => Nat.find_min hex hk)

/-- The forward data a segment start supplies for the assembly lemma. -/
theorem segmentPredicate_daten (plan : Bauplan) (m : Modul) (off : Nat) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (t i₀ : Nat)
    (hP : segmentPredicate plan m off c ρ t i₀) :
    (∀ j, i₀ ≤ j → j ≤ t →
      off ≤ ((ρ.zeit.zustand j).lokal c).pc ∧
      ((ρ.zeit.zustand j).lokal c).pc < off + m.fragment.code.length) ∧
    (∀ j, i₀ ≤ j → j ≤ t → (ρ.zeit.zustand j).status c = .laeuft) ∧
    (∀ j, i₀ ≤ j → j ≤ t →
      ¬ (((ρ.zeit.zustand j).lokal c).pc = off + m.fragment.code.length - 1 ∧
          kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand j) c = some (.springe 1))) ∧
    (∀ j, i₀ ≤ j → j < t →
      ¬ AbsturzAngeboten ((verknuepfteFragmente plan).einheit plan.plattform).katalog ρ.hw j) := by
  refine ⟨?_, ?_, ?_, hP.2⟩
  · intro j hj hj'
    exact ⟨(hP.1 j hj hj').1, (hP.1 j hj hj').2.1⟩
  · intro j hj hj'
    exact (hP.1 j hj hj').2.2.1
  · intro j hj hj'
    exact (hP.1 j hj hj').2.2.2

end Gabbro.Core.Linken
