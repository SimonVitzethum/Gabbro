module

public import Core.Linken.Montage.Grenze
public import Core.Linken.Chirurgie.SegmentDaten

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- At the minimal segment start, the predecessor cut fails the segment predicate at its own index.
    The predicate over the later cuts already holds, so the failure is local to that predecessor. -/
theorem grenz_ausfall (plan : Bauplan) (m : Modul) (off : Nat) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (t k : Nat)
    (hkt : k < t)
    (hspaeter : ∀ j, k + 1 ≤ j → j ≤ t →
      off ≤ ((ρ.zeit.zustand j).lokal c).pc ∧
      ((ρ.zeit.zustand j).lokal c).pc < off + m.fragment.code.length ∧
      (ρ.zeit.zustand j).status c = .laeuft ∧
      ¬ (((ρ.zeit.zustand j).lokal c).pc = off + m.fragment.code.length - 1 ∧
          kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand j) c = some (.springe 1)))
    (hspaeterCrash : ∀ j, k + 1 ≤ j → j < t →
      ¬ AbsturzAngeboten ((verknuepfteFragmente plan).einheit plan.plattform).katalog ρ.hw j)
    (hfail : ¬ segmentPredicate plan m off c ρ t k) :
    ¬ (off ≤ ((ρ.zeit.zustand k).lokal c).pc) ∨
    ¬ (((ρ.zeit.zustand k).lokal c).pc < off + m.fragment.code.length) ∨
    ¬ ((ρ.zeit.zustand k).status c = .laeuft) ∨
    (((ρ.zeit.zustand k).lokal c).pc = off + m.fragment.code.length - 1 ∧
      kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c = some (.springe 1)) ∨
    AbsturzAngeboten ((verknuepfteFragmente plan).einheit plan.plattform).katalog ρ.hw k := by
  classical
  by_contra h
  apply hfail
  constructor
  · intro j hj hjle
    by_cases hjk : j = k
    · subst j
      have h1 : off ≤ ((ρ.zeit.zustand k).lokal c).pc := by
        by_contra hpc
        exact h (Or.inl hpc)
      have h2 : ((ρ.zeit.zustand k).lokal c).pc < off + m.fragment.code.length := by
        by_contra hpc
        exact h (Or.inr (Or.inl hpc))
      have h3 : (ρ.zeit.zustand k).status c = .laeuft := by
        by_contra hs
        exact h (Or.inr (Or.inr (Or.inl hs)))
      have h4 : ¬ (((ρ.zeit.zustand k).lokal c).pc = off + m.fragment.code.length - 1 ∧
          kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c = some (.springe 1)) := by
        intro hb
        exact h (Or.inr (Or.inr (Or.inr (Or.inl hb))))
      exact ⟨h1, h2, h3, h4⟩
    · have hjge : k + 1 ≤ j := by omega
      exact hspaeter j hjge hjle
  · intro j hj hjlt
    by_cases hjk : j = k
    · subst j
      intro hcrash
      exact h (Or.inr (Or.inr (Or.inr (Or.inr hcrash))))
    · have hjge : k + 1 ≤ j := by omega
      exact hspaeterCrash j hjge hjlt

end Gabbro.Core.Linken
