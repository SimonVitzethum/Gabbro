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
    let r' := b.auswerten r live in
    (r'.stopp = none →
       HeightOK p pc0 r' ∧
       (∀ j, r'.pc = pc0 + j → p.code.length ≤ j → j = p.code.length) ∧
       (r'.pc = pc0 + p.code.length → r'.lokale.length = exit)) ∧
    ContOK p pc0 exit r' ∧
    (∀ k ∈ r'.fortsetzungen, ∀ j, k.pc = pc0 + j → p.code.length ≤ j → j = p.code.length)

/-- Every instruction position of a wrapped fragment carries a scope. -/
def ScopesComplete (p : Fragment) : Prop :=
  ∀ i, i < p.code.length → ∃ S, p.quellScopeAt i = some S

/-- The height of the innermost scope at the fragment's entry. -/
def ScopeEntry (p : Fragment) (entry : Nat) : Prop :=
  ∀ S, p.quellScopeAt 0 = some S → S.length = entry

/-- A fragment is aligned when its steps are aligned, its positions are covered,
    and the entry scope has the announced height. -/
def Aligned (p : Fragment) (pc0 entry exit : Nat) : Prop :=
  ScopesComplete p ∧ AlignedSchritt p pc0 entry exit ∧ ScopeEntry p entry

theorem scopesComplete_anhaengen {a b : Fragment}
    (ha : ScopesComplete a) (hb : ScopesComplete b)
    (haBounded : ScopesBounded a) (hbEmpty : b.code.length ≠ 0) :
    ScopesComplete (a.anhaengen b) := by
  intro i hi
  simp only [Fragment.anhaengen, List.length_append] at hi
  by_cases left : i < a.code.length
  · exact ha i left
  · obtain ⟨S, found⟩ := hb (i - a.code.length) (by omega)
    refine ⟨S, ?_⟩
    have eqs : (a.anhaengen b).quellScopeAt i = b.quellScopeAt (i - a.code.length) := by
      have : i = a.code.length + (i - a.code.length) := by omega
      rw [this]
      exact quellScopeAt_anhaengen_rechts haBounded (by omega)
    rw [eqs]
    exact found

theorem scopeEntry_anhaengen {a b : Fragment} {entry : Nat}
    (ha : ScopeEntry a entry) (haBounded : ScopesBounded a)
    (hbBounded : ScopesBounded b) (haEmpty : a.code.length ≠ 0) :
    ScopeEntry (a.anhaengen b) entry := by
  intro S found
  have eqs : (a.anhaengen b).quellScopeAt 0 = a.quellScopeAt 0 :=
    quellScopeAt_anhaengen_links hbBounded (by simpa only using Nat.zero_lt_of_ne_zero haEmpty)
  rw [eqs] at found
  exact ha S found

/-- Sequencing composes alignment: the exit height of the first fragment is the
    entry height of the second, and no instruction jumps past a boundary. -/
theorem alignedSchritt_anhaengen {a b : Fragment} {pc0 entry mid exit : Nat}
    (ha : AlignedSchritt a pc0 entry mid)
    (hb : AlignedSchritt b (pc0 + a.code.length) mid exit)
    (haBounded : ScopesBounded a) (hbBounded : ScopesBounded b)
    (hbComplete : ScopesComplete b) (bEntry : ScopeEntry b mid)
    (haEmpty : a.code.length ≠ 0) (hbEmpty : b.code.length ≠ 0) :
    AlignedSchritt (a.anhaengen b) pc0 entry exit := by
  intro i cmd hcode r live hpc hstop hentry hheight
  dsimp only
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
    dsimp only at step
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro noStop j hj
      by_cases ja : j < a.code.length
      · have reached := (step.1 noStop).1 j hj ja
        constructor
        · intro S found
          have eqs : (a.anhaengen b).quellScopeAt j = a.quellScopeAt j :=
            quellScopeAt_anhaengen_links hbBounded ja
          exact reached S (by rw [eqs]; exact found)
        · intro jeq
          have : j ≠ (a.anhaengen b).code.length := by rw [hlen]; omega
          exact (this jeq).elim
      · have noOver := (step.1 noStop).2.1 j hj
        have jmid : j = a.code.length := by omega
        subst j
        have atExit := (step.1 noStop).2.2 (by omega)
        constructor
        · intro S found
          obtain ⟨S0, found0⟩ := hbComplete 0 (by simpa only using Nat.zero_lt_of_ne_zero hbEmpty)
          have eqs : (a.anhaengen b).quellScopeAt a.code.length =
              b.quellScopeAt 0 := by
            rw [show a.code.length = a.code.length + 0 by omega]
            exact quellScopeAt_anhaengen_rechts haBounded (by omega)
          have both : b.quellScopeAt 0 = some S ∧ b.quellScopeAt 0 = some S0 := by
            rw [← eqs] at found
            exact ⟨found, found0⟩
          have sameS : S = S0 := Option.some.inj (both.1.symm.trans both.2)
          subst S
          have hS := bEntry S0 found0
          omega
        · simpa only using atExit
    · intro noStop j hj
      have noOver := (step.1 noStop).2.1 j hj
      by_cases ja : j < a.code.length
      · omega
      · have : j = a.code.length := by omega
        subst j
        omega
    · intro noStop heq
      exact (step.1 noStop).2.2 (by omega)
    · intro k hk
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        have cont := step.2.1 k hk j hj
        constructor
        · intro S found
          have eqs : (a.anhaengen b).quellScopeAt j = a.quellScopeAt j := by
            rw [show j = (j - (pc0 - pc0)) by omega]
            exact quellScopeAt_anhaengen_links hbBounded (by omega)
          exact cont.1 S (by rw [eqs]; exact found)
        · intro jeq
          have : j ≠ (a.anhaengen b).code.length := by rw [hlen]; omega
          exact (this jeq).elim
      · intro j hj
        have noOver := step.2.2 k hk j hj
        by_cases ja : j < a.code.length
        · omega
        · have : j = a.code.length := by omega
          subst j
          omega
      · intro jeq
        have cont := step.2.1 k hk a.code.length (by omega)
        exact cont.2 (by omega)
  · have rel : a.code.length ≤ i := by omega
    let i' := i - a.code.length
    have hi' : i' < b.code.length := by simp only [hlen] at hcode; omega
    have lookup : b.code[i']? = some cmd := by
      simpa only [Fragment.anhaengen, List.getElem?_append_right rel] using hcode
    have hEntry : (i' = 0 → r.lokale.length = mid) := by
      intro hz
      obtain ⟨S0, found0⟩ := hbComplete 0 (by simpa only using Nat.zero_lt_of_ne_zero hbEmpty)
      have eqs : (a.anhaengen b).quellScopeAt i = b.quellScopeAt 0 := by
        rw [show i = a.code.length + 0 by omega]
        exact quellScopeAt_anhaengen_rechts haBounded (by omega)
      have found : b.quellScopeAt 0 = some S0 := by
        have hcombined : (a.anhaengen b).quellScopeAt i = some S0 := by
          rw [eqs]
          exact found0
        exact hheight S0 hcombined |>.symm ▸ found0
      have hS := bEntry S0 found
      rw [hS]
      exact hheight S0 (by rw [eqs]; exact found)
    have hbHeight : ∀ S, b.quellScopeAt i' = some S → r.lokale.length = S.length := by
      intro S found
      have eqs : (a.anhaengen b).quellScopeAt i = b.quellScopeAt i' := by
        rw [show i = a.code.length + i' by omega]
        exact quellScopeAt_anhaengen_rechts haBounded hi'
      exact hheight S (by rw [eqs]; exact found)
    have step := hb i' cmd lookup r live (by omega) hstop hEntry hbHeight
    dsimp only at step
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro noStop j hj
      have j' : Nat := j - a.code.length
      have hbRel : (cmd.auswerten r live).pc = (pc0 + a.code.length) + j' := by omega
      have reached := (step.1 noStop).1 j' hbRel (by omega)
      have noOver := (step.1 noStop).2.1 j' hbRel
      constructor
      · intro S found
        have eqs : (a.anhaengen b).quellScopeAt j = b.quellScopeAt j' := by
          rw [show j = a.code.length + j' by omega]
          exact quellScopeAt_anhaengen_rechts haBounded (by omega)
        exact reached S (by rw [eqs] at found; exact found)
      · intro jeq
        have exitEq := (step.1 noStop).2.2 (by omega)
        rw [hlen] at jeq
        have : j' = b.code.length := by omega
        rw [this] at exitEq
        exact exitEq
    · intro noStop j hj
      have j' : Nat := j - a.code.length
      have hbRel : (cmd.auswerten r live).pc = (pc0 + a.code.length) + j' := by omega
      have noOver := (step.1 noStop).2.1 j' hbRel
      rw [hlen]
      omega
    · intro noStop heq
      have hbRel : (cmd.auswerten r live).pc = (pc0 + a.code.length) + b.code.length := by omega
      exact (step.1 noStop).2.2 hbRel
    · intro k hk
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        have j' : Nat := j - a.code.length
        have hbRel : k.pc = (pc0 + a.code.length) + j' := by omega
        have cont := step.2.1 k hk j' hbRel
        constructor
        · intro S found
          have eqs : (a.anhaengen b).quellScopeAt j = b.quellScopeAt j' := by
            rw [show j = a.code.length + j' by omega]
            exact quellScopeAt_anhaengen_rechts haBounded (by omega)
          exact cont.1 S (by rw [eqs] at found; exact found)
        · intro jeq
          have exitEq := cont.2 (by omega)
          rw [hlen] at jeq
          have : j' = b.code.length := by omega
          rw [this] at exitEq
          exact exitEq
      · intro j hj
        have j' : Nat := j - a.code.length
        have hbRel : k.pc = (pc0 + a.code.length) + j' := by omega
        have noOver := step.2.2 k hk j' hbRel
        rw [hlen]
        omega
      · intro jeq
        have hbRel : k.pc = (pc0 + a.code.length) + b.code.length := by omega
        exact (step.2.1 k hk b.code.length hbRel).2 rfl

end Gabbro.Core.Ast.InternalState
