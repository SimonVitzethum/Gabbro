/-
  File:      core/Core/Katalog/Rows/RiscV/Erlaubt.lean
  Subject:   The allowed outcomes of RVWMO as exhibited consistent candidate executions. Each is a
             small finite graph over the shared event structure, with every per-event fact decided
             by `decide` on the finite case; no per-program witness runs a checker or the compiler.
-/
module

public import Core.Katalog.Rows.RiscV.Beweise
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph

/-! ## Store buffering: both reads take the initial value -/

/-- The six events: initial writes, then `a₁; b₁` and `a₂; b₂`. -/
inductive SbRvEv where
  | ix | iy | a1 | b1 | a2 | b2
  deriving DecidableEq, Repr

open SbRvEv

instance : Fintype SbRvEv where
  elems := {ix, iy, a1, b1, a2, b2}
  complete := by intro x; cases x <;> simp

abbrev sbRvLab : SbRvEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | a1 => ⟨.schreiben, false, .rlx, 0, 1⟩
  | b1 => ⟨.lesen, true, .rlx, 0, 0⟩
  | a2 => ⟨.schreiben, true, .rlx, 0, 1⟩
  | b2 => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev sbRvPo (a b : SbRvEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
  (a = a1 ∧ b = b1) ∨ (a = a2 ∧ b = b2)

abbrev sbRvRf (a b : SbRvEv) : Prop := (a = iy ∧ b = b1) ∨ (a = ix ∧ b = b2)

abbrev sbRvMo (a b : SbRvEv) : Prop := (a = ix ∧ b = a1) ∨ (a = iy ∧ b = a2)

abbrev sbRvGraph : Graph SbRvEv Bool Nat := ⟨sbRvLab, sbRvPo, sbRvRf, sbRvMo⟩

theorem sbRvWf : sbRvGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; cases a <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, sbRvGraph, sbRvLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    cases a <;> simp only [Graph.istRmw, sbRvGraph, sbRvLab, reduceCtorEq] at h

/-- Initial writes on hart 0, the two threads on harts 1 and 2. -/
def sbRvHart : SbRvEv → Nat
  | ix => 0
  | iy => 0
  | a1 => 1
  | b1 => 1
  | a2 => 2
  | b2 => 2

abbrev sbRvWelt : Welt SbRvEv := Welt.einfach sbRvHart

/-- Initial writes before the reads, reads before the writes they miss. -/
def sbRvRang : SbRvEv → Nat
  | ix => 0
  | iy => 0
  | b1 => 1
  | b2 => 1
  | a1 => 2
  | a2 => 2

/-- The from-read edges of this graph, in closed form. -/
theorem sbRvRb {r w : SbRvEv} (h : Gabbro.Core.Speicher.Graph.rb sbRvGraph r w) :
    (r = b1 ∧ w = a2) ∨ (r = b2 ∧ w = a1) := by
  rcases h with ⟨w', f, m, _⟩
  revert f m
  cases w' <;> cases r <;> cases w <;> simp only [sbRvGraph, sbRvRf, sbRvMo] <;> decide

/-- The program-order-at-one-location edges of this graph. -/
theorem sbRvPoLoc {a b : SbRvEv} (h : poLoc sbRvGraph sbRvWelt a b) :
    (a = ix ∧ b = a1) ∨ (a = iy ∧ b = a2) := by
  rcases h with ⟨p, o⟩
  revert p o
  cases a <;> cases b <;> simp only [sbRvGraph, sbRvPo, sbRvLab, sbRvWelt, Welt.einfach] <;> decide

/-- With relaxed modes, no fences and no dependencies only rule 1 remains. -/
theorem sbRvPpo {a b : SbRvEv} (h : ppo sbRvGraph sbRvWelt a b) :
    (a = ix ∧ b = a1) ∨ (a = iy ∧ b = a2) := by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · exact sbRvPoLoc h1.2.1
  · rcases h2 with ⟨_, _, hp, _⟩
    exact False.elim (by
      rcases hp with ⟨p, _⟩
      have := sbRvPoLoc ⟨p, (by
        revert p
        cases a <;> cases b <;> simp only [sbRvGraph, sbRvPo, sbRvLab] <;> decide)⟩
      cases this with
      | inl h => exact (by cases h with | intro hi ha => simp only [sbRvWelt, Welt.einfach] at hi ha <;> contradiction)
      | inr h => exact (by cases h with | intro hi ha => simp only [sbRvWelt, Welt.einfach] at hi ha <;> contradiction))
  · exact False.elim (by
      rcases h3 with ⟨h3a, _, _⟩
      cases h3a with
      | inl ha => simp only [sbRvGraph, sbRvLab] at ha
      | inr hb => cases hb with | intro r _ => simp only [sbRvWelt, Welt.einfach] at r)
  · exact False.elim (by
      rcases h4 with (h | h | h | h | h | h | h | h | h | h)
      all_goals rcases h with ⟨z, _, hz, _⟩ <;> simp only [sbRvWelt, Welt.einfach] at hz)
  · exact False.elim (by
      rcases h5 with ⟨he, _, _⟩
      simp only [sbRvGraph, sbRvLab] at he
      cases he with
      | inl h => contradiction
      | inr h => contradiction)
  · exact False.elim (by
      rcases h6 with ⟨_, _, hf⟩
      simp only [sbRvGraph, sbRvLab, sbRvWelt, Welt.einfach] at hf
      cases hf with
      | inl h => contradiction
      | inr h => contradiction)
  · exact False.elim (by
      rcases h7 with ⟨hc, _, _⟩
      simp only [sbRvGraph, sbRvLab] at hc)
  · exact False.elim (by
      simp only [sbRvWelt, Welt.einfach] at h8)
  · exact False.elim (by
      rcases h9 with ⟨_, hd, _⟩
      simp only [sbRvWelt, Welt.einfach] at hd)
  · exact False.elim (by
      rcases h10 with ⟨_, hd, _⟩
      simp only [sbRvWelt, Welt.einfach] at hd)
  · exact False.elim (by
      rcases h11 with ⟨_, hd, _⟩
      simp only [sbRvWelt, Welt.einfach] at hd)
  · exact False.elim (by
      rcases h12 with ⟨_, hd, _⟩
      cases hd with
      | inl hd => simp only [sbRvWelt, Welt.einfach] at hd
      | inr hd => simp only [sbRvWelt, Welt.einfach] at hd)
  · exact False.elim (by
      rcases h13 with ⟨_, hd, _, _, _⟩
      simp only [sbRvWelt, Welt.einfach] at hd)

theorem sbRvKonsistent : RvwmoKonsistent sbRvGraph sbRvWelt := by
  apply konsistentVonRang sbRvGraph sbRvWelt sbRvRang sbRvWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases sbRvRb hrb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases sbRvPoLoc hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrfe with ⟨hrf, _⟩
      rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases sbRvRb hrb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases sbRvPpo hppo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r w x hp
    exact False.elim hp

/-- **Store buffering is allowed** below `RCsc` and without a fence: the two reads take the
    initial values. -/
def SbErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ a₁ b₁ a₂ b₂ : E, G.po a₁ b₁ ∧ G.po a₂ b₂ ∧ G.rb b₁ a₂ ∧ G.rb b₂ a₁

theorem sb_erlaubt : SbErlaubtAussage := by
  refine ⟨SbRvEv, Bool, Nat, sbRvGraph, sbRvWelt, sbRvKonsistent, a1, b1, a2, b2, ?_, ?_, ?_, ?_⟩
  · show sbRvPo a1 b1
    decide
  · show sbRvPo a2 b2
    decide
  · exact ⟨iy, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨ix, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

end Gabbro.Core.Katalog.Rows.RiscV

example (a b : SbRvEv) : Decidable (∃ w' : SbRvEv, sbRvRf w' a ∧ sbRvMo w' b) := by infer_instance
example (a b : SbRvEv) : Decidable (∃ w' : SbRvEv, sbRvGraph.rf w' a ∧ sbRvGraph.mo w' b) := by infer_instance
