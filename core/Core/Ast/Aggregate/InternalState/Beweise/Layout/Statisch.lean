/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Statisch.lean
  Subject:   Static alignment of elaborated code: each instruction keeps the live
             local stack at the height of the innermost source scope at its position,
             including branch targets, loop back edges and saved continuations.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.ScopeSpans

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The live local height matches the innermost source scope at the frame's position. -/
def HeightOK (p : Fragment) (pc0 : Nat) (r : Rahmen) : Prop :=
  ∀ j, r.pc = pc0 + j → j < p.code.length →
    ∀ S, p.quellScopeAt j = some S → r.lokale.length = S.length

/-- Every saved continuation has the height its resume position expects. A result
    binding occupies one additional slot at the resume point. -/
def ContOK (p : Fragment) (pc0 exit : Nat) (r : Rahmen) : Prop :=
  ∀ k ∈ r.fortsetzungen, ∀ j, k.pc = pc0 + j →
    (j < p.code.length → ∀ S, p.quellScopeAt j = some S →
       k.lokale.length + (if k.eingang.isSome then 1 else 0) = S.length) ∧
    (j = p.code.length →
       k.lokale.length + (if k.eingang.isSome then 1 else 0) = exit)

/-- The step part of alignment. `entry` and `exit` are the local heights at the
    fragment's boundaries; `pc0` is its absolute start position. -/
def AlignedSchritt (p : Fragment) (pc0 entry exit : Nat) : Prop :=
  ∀ i b (hcode : p.code[i]? = some b) (r : Rahmen) (live : Nat → Bool),
    r.pc = pc0 + i → r.stopp = none →
    (i = 0 → r.lokale.length = entry) →
    (∀ S, p.quellScopeAt i = some S → r.lokale.length = S.length) →
    ((b.auswerten r live).stopp = none →
       HeightOK p pc0 (b.auswerten r live) ∧
       (∀ j, (b.auswerten r live).pc = pc0 + j → p.code.length ≤ j → j = p.code.length) ∧
       ((b.auswerten r live).pc = pc0 + p.code.length →
          (b.auswerten r live).lokale.length = exit)) ∧
    ContOK p pc0 exit (b.auswerten r live) ∧
    (∀ k ∈ (b.auswerten r live).fortsetzungen, ∀ j, k.pc = pc0 + j →
       p.code.length ≤ j → j = p.code.length)

/-- Every instruction position of a wrapped fragment carries a scope. -/
def ScopesComplete (p : Fragment) : Prop :=
  ∀ i, i < p.code.length → ∃ S, p.quellScopeAt i = some S

/-- The height of the innermost scope at the fragment's entry. -/
def ScopeEntry (p : Fragment) (entry : Nat) : Prop :=
  ∀ S, p.quellScopeAt 0 = some S → S.length = entry

theorem scopesComplete_anhaengen {a b : Fragment}
    (ha : ScopesComplete a) (hb : ScopesComplete b)
    (haBounded : ScopesBounded a) (hbBounded : ScopesBounded b)
    (haEmpty : a.code.length ≠ 0) (hbEmpty : b.code.length ≠ 0) :
    ScopesComplete (a.anhaengen b) := by
  intro i hi
  change i < (a.anhaengen b).code.length at hi
  rw [show (a.anhaengen b).code.length = a.code.length + b.code.length by
    simp only [Fragment.anhaengen, List.length_append]] at hi
  by_cases left : i < a.code.length
  · obtain ⟨S, found⟩ := ha i left
    exact ⟨S, by rw [quellScopeAt_anhaengen_links hbBounded left]; exact found⟩
  · obtain ⟨S, found⟩ := hb (i - a.code.length) (by omega)
    refine ⟨S, ?_⟩
    have eqs : (a.anhaengen b).quellScopeAt i = b.quellScopeAt (i - a.code.length) := by
      have : i = a.code.length + (i - a.code.length) := by omega
      rw [this]
      simpa only [Nat.add_sub_cancel_left] using
        (quellScopeAt_anhaengen_rechts (a := a) (b := b) (i := i - a.code.length) haBounded (by omega))
    rw [eqs]
    exact found

theorem scopeEntry_anhaengen {a b : Fragment} {entry : Nat}
    (ha : ScopeEntry a entry) (hbBounded : ScopesBounded b)
    (haEmpty : a.code.length ≠ 0) :
    ScopeEntry (a.anhaengen b) entry := by
  intro S found
  have eqs : (a.anhaengen b).quellScopeAt 0 = a.quellScopeAt 0 :=
    quellScopeAt_anhaengen_links hbBounded (by simpa only using Nat.zero_lt_of_ne_zero haEmpty)
  rw [eqs] at found
  exact ha S found

private theorem anhaengen_boundary_height {a b : Fragment} {mid height : Nat} {S : Scope}
    (hbComplete : ScopesComplete b) (bEntry : ScopeEntry b mid)
    (haBounded : ScopesBounded a) (hbEmpty : b.code.length ≠ 0)
    (found : (a.anhaengen b).quellScopeAt a.code.length = some S)
    (hheight : height = mid) : height = S.length := by
  obtain ⟨S0, found0⟩ := hbComplete 0 (by simpa only using Nat.zero_lt_of_ne_zero hbEmpty)
  have eqs : (a.anhaengen b).quellScopeAt a.code.length = b.quellScopeAt 0 := by
    rw [show a.code.length = a.code.length + 0 by omega]
    exact quellScopeAt_anhaengen_rechts haBounded (by omega)
  have foundB : b.quellScopeAt 0 = some S := by rw [← eqs]; exact found
  have same : S = S0 := Option.some.inj (foundB.symm.trans found0)
  subst S
  rw [hheight]
  exact (bEntry S0 found0).symm


theorem alignedSchritt_anhaengen {a b : Fragment} {pc0 entry mid exit : Nat}
    (ha : AlignedSchritt a pc0 entry mid)
    (hb : AlignedSchritt b (pc0 + a.code.length) mid exit)
    (haBounded : ScopesBounded a) (hbBounded : ScopesBounded b)
    (hbComplete : ScopesComplete b) (bEntry : ScopeEntry b mid)
    (haEmpty : a.code.length ≠ 0) (hbEmpty : b.code.length ≠ 0) :
    AlignedSchritt (a.anhaengen b) pc0 entry exit := by
  intro i cmd hcode r live hpc hstop hentry hheight
  have hlen : (a.anhaengen b).code.length = a.code.length + b.code.length := by
    simp only [Fragment.anhaengen, List.length_append]
  by_cases left : i < a.code.length
  · have lookup : a.code[i]? = some cmd := by
      simpa only [Fragment.anhaengen, List.getElem?_append_left left] using hcode
    have haHeight : ∀ S, a.quellScopeAt i = some S → r.lokale.length = S.length := by
      intro S found
      have eqs : (a.anhaengen b).quellScopeAt i = a.quellScopeAt i :=
        quellScopeAt_anhaengen_links hbBounded left
      exact hheight S (by rw [eqs]; exact found)
    have step := ha i cmd lookup r live hpc hstop hentry haHeight
    refine ⟨?_, ?_, ?_⟩
    · intro noStop
      refine ⟨?_, ?_, ?_⟩
      · intro j hj hjlt S found
        by_cases ja : j < a.code.length
        · exact (step.1 noStop).1 j hj ja S
            (by rw [← quellScopeAt_anhaengen_links hbBounded ja]; exact found)
        · have jmid : j = a.code.length := by
            have := (step.1 noStop).2.1 j hj
            omega
          subst j
          have atExit := (step.1 noStop).2.2 (by omega)
          have hbnd := anhaengen_boundary_height hbComplete bEntry haBounded hbEmpty found rfl
          omega
      · intro j hj hjge
        have := (step.1 noStop).2.1 j hj
        rw [hlen] at hjge
        omega
      · intro heq
        have hcontra : b.code.length = 0 := by
          have := (step.1 noStop).2.1 ((a.anhaengen b).code.length) (by simpa only [hlen] using heq)
          rw [hlen] at this
          omega
        exact (hbEmpty hcontra).elim
    · intro k hk j hj
      by_cases ja : j < a.code.length
      · have cont := step.2.1 k hk j hj
        constructor
        · intro S found
          exact cont.1 S (by rw [← quellScopeAt_anhaengen_links hbBounded ja]; exact found)
        · intro jeq
          have : j ≠ (a.anhaengen b).code.length := by rw [hlen]; omega
          exact (this jeq).elim
      · have jmid : j = a.code.length := by
          have := step.2.2 k hk j hj
          omega
        subst j
        have cont := step.2.1 k hk a.code.length (by omega)
        constructor
        · intro hjlen S found
          have atExit := cont.2 (by omega)
          have hbnd := anhaengen_boundary_height hbComplete bEntry haBounded hbEmpty found rfl
          omega
        · intro jeq
          have : a.code.length ≠ (a.anhaengen b).code.length := by rw [hlen]; omega
          exact (this jeq).elim
    · intro k hk j hj hjge
      have := step.2.2 k hk j hj
      rw [hlen] at hjge
      omega
  · have rel : a.code.length ≤ i := by omega
    let i' := i - a.code.length
    have hi' : i' < b.code.length := by omega
    have lookup : b.code[i']? = some cmd := by
      simpa only [Fragment.anhaengen, List.getElem?_append_right rel] using hcode
    have hEntry : (i' = 0 → r.lokale.length = mid) := by
      intro hz
      obtain ⟨S0, found0⟩ := hbComplete 0 (by simpa only using Nat.zero_lt_of_ne_zero hbEmpty)
      have eqs : (a.anhaengen b).quellScopeAt i = b.quellScopeAt 0 := by
        have : i = a.code.length + 0 := by omega
        rw [this]
        simpa only [Nat.add_sub_cancel_left] using
          (quellScopeAt_anhaengen_rechts (a := a) (b := b) (i := 0) haBounded (by omega))
      have hl : r.lokale.length = S0.length := hheight S0 (by rw [eqs]; exact found0)
      have hS := bEntry S0 found0
      omega
    have hbHeight : ∀ S, b.quellScopeAt i' = some S → r.lokale.length = S.length := by
      intro S found
      have eqs : (a.anhaengen b).quellScopeAt i = b.quellScopeAt i' := by
        have : i = a.code.length + i' := by omega
        rw [this]
        simpa only [Nat.add_sub_cancel_left] using
          (quellScopeAt_anhaengen_rechts (a := a) (b := b) (i := i') haBounded hi')
      exact hheight S (by rw [eqs]; exact found)
    have step := hb i' cmd lookup r live (by omega) hstop hEntry hbHeight
    refine ⟨?_, ?_, ?_⟩
    · intro noStop
      refine ⟨?_, ?_, ?_⟩
      · intro j hj hjlt S found
        have j' : Nat := j - a.code.length
        have hjgeA : a.code.length ≤ j := by rw [hlen] at hjlt; omega
        have hbRel : (cmd.auswerten r live).pc = (pc0 + a.code.length) + j' := by omega
        have reached := (step.1 noStop).1 j' hbRel (by omega)
        have eqs : (a.anhaengen b).quellScopeAt j = b.quellScopeAt j' := by
          have : j = a.code.length + j' := by omega
          rw [this]
          simpa only [Nat.add_sub_cancel_left] using
            (quellScopeAt_anhaengen_rechts (a := a) (b := b) (i := j') haBounded (by omega))
        exact reached S (by rw [eqs] at found; exact found)
      · intro j hj hjge
        have j' : Nat := j - a.code.length
        have hjgeA : a.code.length ≤ j := by rw [hlen] at hjlt; omega
        have hbRel : (cmd.auswerten r live).pc = (pc0 + a.code.length) + j' := by omega
        have := (step.1 noStop).2.1 j' hbRel
        rw [hlen] at hjge
        omega
      · intro heq
        have hbRel : (cmd.auswerten r live).pc = (pc0 + a.code.length) + b.code.length := by omega
        exact (step.1 noStop).2.2 hbRel
    · intro k hk j hj
      have j' : Nat := j - a.code.length
      have hjgeA : a.code.length ≤ j := by rw [hlen] at hjge; omega
      have hbRel : k.pc = (pc0 + a.code.length) + j' := by omega
      have cont := step.2.1 k hk j' hbRel
      constructor
      · intro hjlen S found
        have eqs : (a.anhaengen b).quellScopeAt j = b.quellScopeAt j' := by
          have : j = a.code.length + j' := by omega
          rw [this]
          simpa only [Nat.add_sub_cancel_left] using
            (quellScopeAt_anhaengen_rechts (a := a) (b := b) (i := j') haBounded (by omega))
        have hj'lt : j' < b.code.length := by rw [hlen] at hjlt; omega
        exact cont.1 hj'lt S (by rw [eqs] at found; exact found)
      · intro jeq
        have exitEq := cont.2 (by omega)
        rw [hlen] at jeq
        exact exitEq
    · intro k hk j hj hjge
      have j' : Nat := j - a.code.length
      have hjgeA : a.code.length ≤ j := by rw [hlen] at hjge; omega
      have hbRel : k.pc = (pc0 + a.code.length) + j' := by omega
      have hj'ge : b.code.length ≤ j' := by rw [hlen] at hjge; omega
      have hj'eq : j' = b.code.length := step.2.2 k hk j' hbRel hj'ge
      have hjSum : j = a.code.length + j' := by omega
      rw [hjSum, hj'eq, ← hlen]
      exact hjge

end Gabbro.Core.Ast.InternalState
