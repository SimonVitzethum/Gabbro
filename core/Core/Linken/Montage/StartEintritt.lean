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

/-- A pause at the predecessor cut cannot be the boundary of the segment: with an unchanged state,
    the predicate would hold there too. A crash offer is likewise impossible at a pause, because an
    offer forces the crash step. -/
theorem grenz_nicht_pause (plan : Bauplan) (m : Modul) (off : Nat) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (t k : Nat)
    (hkt : k < t)
    (hfail : ¬ segmentPredicate plan m off c ρ t k)
    (hP : segmentPredicate plan m off c ρ t (k + 1)) :
    ρ.zeit.spur k ≠ none := by
  intro hnone
  cases ρ.zeit.takt k with
  | schritt label step =>
    rw [hnone] at label
    cases label
  | wartet label eq hp =>
    apply hfail
    constructor
    · intro j hj hjle
      by_cases hjk : j = k
      · subst j
        rw [← eq]
        exact (hP.1 (k + 1) (by omega) (by omega))
      · have hjge : k + 1 ≤ j := by omega
        exact hP.1 j hjge hjle
    · intro j hj hjlt
      by_cases hjk : j = k
      · subst j
        exact hp
      · have hjge : k + 1 ≤ j := by omega
        exact hP.2 j hjge hjlt

/-- A crash offer at the predecessor cut supplies the entry state of the next cut through the
    restart: the acting context is running there and its position lies in the module band. -/
theorem grenz_eintrag_nach_absturz (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag) (m : Modul) (hm : m ∈ plan.module)
    (off : Nat) (c : Kontext)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (k : Nat)
    (hcrash : AbsturzAngeboten (frag.einheit plan.plattform).katalog ρ.hw k)
    (hstatus : (ρ.zeit.zustand (k + 1)).status c = .laeuft)
    (hpc : off ≤ ((ρ.zeit.zustand (k + 1)).lokal c).pc ∧
      ((ρ.zeit.zustand (k + 1)).lokal c).pc < off + m.fragment.code.length) :
    Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand (k + 1))) := by
  obtain ⟨crashSpur, hstep⟩ :=
    Gabbro.Core.Maschine.I.absturz_am_schnitt (E := frag.einheit plan.plattform) ρ hcrash
  exact eintrittszustand_nach_absturz_band plan frag ρ k _ hstep hlink m off c hstatus hpc

end Gabbro.Core.Linken
