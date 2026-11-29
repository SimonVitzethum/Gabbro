module

public import Core.Ast.Aggregate.InternalState.SourceFacts
public import Core.Ziel.Korrektheit.Beweise2.FormBelegAggregate

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Ziel.Korrektheit

/-- An emitted fact belongs to a parsed, checked unit and relates the operands
    at a head that both rule tables can execute. -/
def CheckedNumericSourceSiteAt (platform : Plattform) (start : AussenStart)
    (read : Befehl) (tree : Ast.Unit) : Prop :=
  ∃ (text : Text.RawText) (s : Zustand),
    let p := fragment .unit tree
    let E := p.einheit platform
    let frame := s.lokal eintritt
    let plan := read.plan frame 0
    Ast.Parse (category := .unit) text tree ∧ checkSourceNumericFacts tree = true ∧
    E.system.IErreichbar (I.startzustand E start).2 s ∧ E.system.kopf s eintritt = some read ∧
    E.system.ISchritt eintritt s () [plan] (read.nach eintritt s) ∧
    E.system.ImplSchritt eintritt s () [plan] (read.nach eintritt s) ∧
    ∃ row operands, sourceNumericFacts tree frame.pc = some row ∧
      NumericOperands frame read = some operands ∧ List.Forall₂ NumericFact.Describes row operands

def CheckedNumericSourceSite (platform : Plattform) (start : AussenStart) (read : Befehl) : Prop :=
  ∃ tree, CheckedNumericSourceSiteAt platform start read tree

/-- The proof domain includes both an array element and a local slot in an
    actual constant initializer on each standard platform. -/
def SourceNumericFactsErfuellbarAussage : Prop :=
  ∀ (platform : Plattform) (start : AussenStart),
    CheckedNumericSourceSite platform start (.liesArray 0 (.int 5 5) 1) ∧
    CheckedNumericSourceSite platform start (.lesen 0 0)

private theorem advance {p : Fragment} {platform : Plattform} {start s : Zustand}
    (b : Befehl) (privat : b.Privat) (reach : (p.einheit platform).system.IErreichbar start s)
    (head : (p.einheit platform).system.kopf s eintritt = some b) :
    (p.einheit platform).system.IErreichbar start (b.nach eintritt s) :=
  .schritt eintritt () [_] reach
    ⟨b, head, (b.ideal_privat privat eintritt s () [_] (b.nach eintritt s)).2 ⟨rfl, rfl⟩⟩

private theorem checkedSite (tree : Ast.Unit) (platform : Plattform) (start : AussenStart)
    (s : Zustand) (read : Befehl) (checked : checkSourceNumericFacts tree = true)
    (privat : read.Privat)
    (reach : let E := (fragment .unit tree).einheit platform
      E.system.IErreichbar (I.startzustand E start).2 s)
    (head : ((fragment .unit tree).einheit platform).system.kopf s eintritt = some read)
    (facts : ∃ row operands, sourceNumericFacts tree (s.lokal eintritt).pc = some row ∧
      NumericOperands (s.lokal eintritt) read = some operands ∧
      List.Forall₂ NumericFact.Describes row operands) :
    CheckedNumericSourceSiteAt platform start read tree := by
  let plan := read.plan (s.lokal eintritt) 0
  exact ⟨Ast.print (category := .unit) tree, s, Ast.parse_print (category := .unit) tree,
    checked, reach, head,
    ⟨read, head, (read.ideal_privat privat eintritt s () [plan] (read.nach eintritt s)).2 ⟨rfl, rfl⟩⟩,
    ⟨read, head, (read.impl_privat privat eintritt s () [plan] (read.nach eintritt s)).2 ⟨rfl, rfl⟩⟩,
    facts⟩

theorem arrayNumericSourceAt (platform : Plattform) (start : AussenStart) :
    CheckedNumericSourceSiteAt platform start (.liesArray 0 (.int 5 5) 1) (aggregatUnit .arrayIndex) := by
  let tree := aggregatUnit .arrayIndex
  let E := (fragment .unit tree).einheit platform
  let s₀ := (I.startzustand E start).2
  have h₁ := advance (p := fragment .unit tree) (platform := platform)
    (start := s₀) (.literal 0 5) (Or.inl rfl) .start rfl
  have h₂ := advance (.baueArray 0 (.int 5 5) 1) (Or.inl rfl) h₁ rfl
  have h₃ := advance (.literal 1 0) (Or.inl rfl) h₂ rfl
  refine checkedSite tree platform start _ _ ?_ (Or.inl rfl) h₃ rfl ?_
  · unfold checkSourceNumericFacts
    simp only [Bool.and_eq_true]
    refine ⟨⟨rfl, tree.2.checkFutureOwnership_current⟩, ?_⟩
    change (sourceNumericFacts tree 3).any (fun row => !row.isEmpty && row.all NumericFact.check) = true
    rfl
  · refine ⟨[.index (Interval.point 0) (Interval.point 1)], [Span.index 0 1], rfl, rfl, .cons ?_ .nil⟩
    exact ⟨0, 1, rfl, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

private theorem localSite (platform : Plattform) (start : AussenStart) :
    CheckedNumericSourceSite platform start (.lesen 0 0) := by
  let tree := basisUnit .variable
  let E := (fragment .unit tree).einheit platform
  let s₀ := (I.startzustand E start).2
  have h₁ := advance (p := fragment .unit tree) (platform := platform)
    (start := s₀) (.literal 0 1) (Or.inl rfl) .start rfl
  have h₂ := advance (.bindeWert 0 (.int 0 255) true) (Or.inl rfl) h₁ rfl
  refine ⟨tree, checkedSite tree platform start _ _ ?_ (Or.inl rfl) h₂ rfl ?_⟩
  · unfold checkSourceNumericFacts
    simp only [Bool.and_eq_true]
    refine ⟨⟨rfl, tree.2.checkFutureOwnership_current⟩, ?_⟩
    change (sourceNumericFacts tree 2).any (fun row => !row.isEmpty && row.all NumericFact.check) = true
    rfl
  · refine ⟨[.index (Interval.point 0) (Interval.point 1)], [Span.index 0 1], rfl, rfl, .cons ?_ .nil⟩
    exact ⟨0, 1, rfl, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

theorem sourceNumericFacts_erfuellbar : SourceNumericFactsErfuellbarAussage :=
  fun platform start => ⟨⟨_, arrayNumericSourceAt platform start⟩, localSite platform start⟩

end Gabbro.Core.Ast.InternalState
