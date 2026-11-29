/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/AussenEigenschaft.lean
  Subject:   The outer case of the program-wide expression cut as a property of
             span-carrying fragments: a jump emitted at a position outside every
             recorded span never targets the strict interior of a recorded span.
             The predicate carries an offset, so it composes under append without
             ever shifting a target backwards. No definition, model or pinned
             statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanCode
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A fragment is outer-safe at an offset `n` when every jump of a command at a
    position in no recorded span has all its absolute targets outside the strict
    interior of every absolutely placed recorded span. -/
def CutFragment.aussen (f : CutFragment) : Prop :=
  ∀ (n : Nat) (i : Nat) (cmd : Befehl) (t : Nat),
    f.code[i]? = some cmd →
    t ∈ schnittSprungZiele cmd (n + i) →
    (∀ s ∈ f.spans, ¬(s.start ≤ i ∧ i < s.stop)) →
    ∀ s ∈ f.spans, t ≤ n + s.start ∨ n + s.stop ≤ t

/-- Every command position of the fragment lies strictly inside one of its
    spans. This discharges the cross-appended side of the outer property
    vacuously. -/
def CutFragment.ganzInSpannen (f : CutFragment) : Prop :=
  ∀ i cmd, f.code[i]? = some cmd → ∃ s ∈ f.spans, s.start ≤ i ∧ i < s.stop

/-- No jump of the fragment targets a position before the fragment's own start.
    This is the back-edge validity of the generated code, lifted to an offset. -/
def CutFragment.keinRueckAus (f : CutFragment) : Prop :=
  ∀ (n : Nat) (i : Nat) (cmd : Befehl) (t : Nat),
    f.code[i]? = some cmd →
    t ∈ schnittSprungZiele cmd (n + i) → n ≤ t

theorem CutFragment.aussen.keineSpannen {f : CutFragment} (h : f.spans = []) : f.aussen := by
  intro n i cmd t lookup ht hfrei s hs
  rw [h] at hs
  cases hs

theorem CutFragment.aussen.leer : CutFragment.leer.aussen := by
  apply CutFragment.aussen.keineSpannen
  rfl

theorem CutFragment.aussen.einzel (b : Befehl) : (CutFragment.einzel b).aussen := by
  apply CutFragment.aussen.keineSpannen
  rfl

theorem CutFragment.aussen.vonFragment (f : Fragment) : (CutFragment.vonFragment f).aussen := by
  apply CutFragment.aussen.keineSpannen
  rfl

theorem CutFragment.aussen.ausdruck (slot : Nat) {scope : Scope} {ty : Ty .value}
    (tree : Expr scope ty) : (CutFragment.ausdruck slot tree).aussen := by
  intro n i cmd t lookup ht hfrei s hs
  simp only [CutFragment.ausdruck, List.mem_singleton] at hs
  rcases hs with rfl
  have hi : i < (expr slot tree).code.length := (List.getElem?_eq_some_iff.mp lookup).1
  exfalso
  exact hfrei ⟨scope, ty, tree, slot, 0, (expr slot tree).code.length⟩
    (by simp only [CutFragment.ausdruck, List.mem_singleton]) ⟨Nat.zero_le _, hi⟩

theorem CutFragment.ganzInSpannen.ausdruck (slot : Nat) {scope : Scope} {ty : Ty .value}
    (tree : Expr scope ty) : (CutFragment.ausdruck slot tree).ganzInSpannen := by
  intro i cmd lookup
  have hi : i < (expr slot tree).code.length := (List.getElem?_eq_some_iff.mp lookup).1
  exact ⟨⟨scope, ty, tree, slot, 0, (expr slot tree).code.length⟩,
    by simp only [CutFragment.ausdruck, List.mem_singleton], Nat.zero_le _, hi⟩

/-- When the left fragment is fully covered by its spans, no jump of it can be
    emitted outside all spans, so it cannot target a span of the right part. -/
theorem CutFragment.hkL_vonGanzInSpannen {a b : CutFragment} (h : a.ganzInSpannen) :
    ∀ (n : Nat) (i : Nat) (cmd : Befehl) (t : Nat),
      a.code[i]? = some cmd → t ∈ schnittSprungZiele cmd (n + i) →
      (∀ s ∈ a.spans, ¬(s.start ≤ i ∧ i < s.stop)) →
      ∀ s ∈ b.spans, t ≤ n + a.code.length + s.start ∨ n + a.code.length + s.stop ≤ t := by
  intro n i cmd t lookup ht hfrei s hs
  rcases h i cmd lookup with ⟨s', hs'a, hin⟩
  exact False.elim (hfrei s' hs'a hin)

/-- When no jump of the right fragment leaves it backwards, every target lies
    at or after the right fragment's start, hence past every span of the left
    fragment. -/
theorem CutFragment.hkR_vonKeinRueckAus {a b : CutFragment} (h : b.keinRueckAus) :
    ∀ (n : Nat) (i : Nat) (cmd : Befehl) (t : Nat),
      b.code[i]? = some cmd → t ∈ schnittSprungZiele cmd (n + a.code.length + i) →
      (∀ s ∈ b.spans, ¬(s.start ≤ i ∧ i < s.stop)) →
      ∀ s ∈ a.spans, t ≤ n + s.start ∨ n + s.stop ≤ t := by
  intro n i cmd t lookup ht hfrei s hs
  have ht0 : t ∈ schnittSprungZiele cmd ((n + a.code.length) + i) := by
    simpa only [Nat.add_assoc] using ht
  have hn : n + a.code.length ≤ t := h (n + a.code.length) i cmd t lookup ht0
  have hsStop : s.stop ≤ a.code.length := (a.innen s hs).2
  exact Or.inr (by omega)

/-- Append preserves the outer property once the two cross-part obligations are
    supplied. The offset form means no target ever has to be shifted backwards. -/
theorem CutFragment.aussen.anhaengen {a b : CutFragment}
    (ha : a.aussen) (hb : b.aussen)
    (hkL : ∀ (n : Nat) (i : Nat) (cmd : Befehl) (t : Nat),
      a.code[i]? = some cmd → t ∈ schnittSprungZiele cmd (n + i) →
      (∀ s ∈ a.spans, ¬(s.start ≤ i ∧ i < s.stop)) →
      ∀ s ∈ b.spans, t ≤ n + a.code.length + s.start ∨ n + a.code.length + s.stop ≤ t)
    (hkR : ∀ (n : Nat) (i : Nat) (cmd : Befehl) (t : Nat),
      b.code[i]? = some cmd → t ∈ schnittSprungZiele cmd (n + a.code.length + i) →
      (∀ s ∈ b.spans, ¬(s.start ≤ i ∧ i < s.stop)) →
      ∀ s ∈ a.spans, t ≤ n + s.start ∨ n + s.stop ≤ t) :
    (a.anhaengen b).aussen := by
  intro n i cmd t lookup ht hfrei s hs
  simp only [CutFragment.code_anhaengen] at lookup
  simp only [CutFragment.spans_anhaengen, List.mem_append, List.mem_map] at hs
  by_cases hleft : i < a.code.length
  · have inA : a.code[i]? = some cmd := (List.getElem?_append_left hleft).symm.trans lookup
    have hfreiA : ∀ s ∈ a.spans, ¬(s.start ≤ i ∧ i < s.stop) := by
      intro s hsA h
      exact hfrei s (List.mem_append_left _ hsA) h
    rcases hs with hsA | ⟨s', hsB, rfl⟩
    · exact ha n i cmd t inA ht hfreiA s hsA
    · have hout := hkL n i cmd t inA ht hfreiA s' hsB
      simp only [SpanEntry.verschiebe]
      omega
  · have ile : a.code.length ≤ i := Nat.le_of_not_gt hleft
    let j := i - a.code.length
    have iEq : i = a.code.length + j := by omega
    have inB : b.code[j]? = some cmd := by
      rw [List.getElem?_append_right ile] at lookup
      exact lookup
    have ht' : t ∈ schnittSprungZiele cmd (n + a.code.length + j) := by
      have eqpos : n + i = n + a.code.length + j := by omega
      simpa only [eqpos] using ht
    have hfreiB : ∀ s ∈ b.spans, ¬(s.start ≤ j ∧ j < s.stop) := by
      intro s hsB h
      have hsShift : SpanEntry.verschiebe a.code.length s ∈
          b.spans.map (SpanEntry.verschiebe a.code.length) := List.mem_map.mpr ⟨s, hsB, rfl⟩
      apply hfrei (SpanEntry.verschiebe a.code.length s) (List.mem_append_right _ hsShift)
      simp only [SpanEntry.verschiebe]
      omega
    rcases hs with hsA | ⟨s', hsB, rfl⟩
    · exact hkR n j cmd t inB ht' hfreiB s hsA
    · have hbout := hb (n + a.code.length) j cmd t inB ht' hfreiB s' hsB
      simp only [SpanEntry.verschiebe]
      rcases hbout with hle | hge' <;> omega

end Gabbro.Core.Ast.InternalState
