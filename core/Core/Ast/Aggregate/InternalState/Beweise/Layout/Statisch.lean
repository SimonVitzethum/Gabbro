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

/-- Commands whose successor is a function address or a saved continuation, not the
    next position of the enclosing fragment. -/
def IstRufOderRueckkehr : Befehl → Bool
  | .rufe .. | .rueckVoid | .zurueck .. | .starte .. => true
  | _ => false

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
    fragment's boundaries; `pc0` is its absolute start position. Calls and returns
    are excluded: their successor is a function address or a saved continuation, so
    they are carried by the run invariant instead. The height and continuation
    invariant of the incoming frame are inputs, so continuations saved in an earlier
    part of a sequence can be transported. -/
def AlignedSchritt (p : Fragment) (pc0 entry exit : Nat) : Prop :=
  ∀ i b (hcode : p.code[i]? = some b) (r : Rahmen) (live : Nat → Bool),
    IstRufOderRueckkehr b = false →
    r.pc = pc0 + i → r.stopp = none →
    HeightOK p pc0 r → ContOK p pc0 exit r →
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

end Gabbro.Core.Ast.InternalState
