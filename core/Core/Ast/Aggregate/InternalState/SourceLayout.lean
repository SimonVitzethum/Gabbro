module

public import Core.Ast.Aggregate.InternalState.SourceFacts
public import Core.Ast.Aggregate.InternalState.Beweise.BoundsErfuellbar

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

def numericSlotInstruction : Befehl → Bool
  | .lesen .. | .zuweisen .. | .setzeRecordFeld .. | .blockEnde .. => true
  | _ => false

/-- Open run obligation (one of the two invariants that
    `sourceNumericFactsSound_of_layout_and_decoded` assumes). At a local
    instruction, the emitted scope describes positions in the live frame. The run
    proof must transport this relation across calls, returns, nested cleanup, loop
    back edges, and resume; none of that transport is supplied by the checker. -/
def SourceNumericSlotLayoutAussage : Prop :=
  ∀ (tree : Ast.Unit), checkSourceNumericFacts tree = true →
    let p := fragment .unit tree
    ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b → numericSlotInstruction b = true →
        ∃ scope, p.quellScopeAt (s.lokal c).pc = some scope ∧ (s.lokal c).lokale.length = scope.length

theorem sourceSlotRow_describes (tree : Ast.Unit) (frame : Rahmen) (b : Befehl) (scope : Scope)
    (head : (fragment .unit tree).code[frame.pc]? = some b)
    (slot : numericSlotInstruction b = true)
    (emitted : (fragment .unit tree).quellScopeAt frame.pc = some scope)
    (length : frame.lokale.length = scope.length) :
    ∃ row operands, sourceNumericFacts tree frame.pc = some row ∧
      NumericOperands frame b = some operands ∧ List.Forall₂ NumericFact.Describes row operands := by
  cases b <;> simp only [numericSlotInstruction, Bool.false_eq_true] at slot
  all_goals
    unfold sourceNumericFacts
    simp only [List.getElem?_toArray, head, emitted, Option.map_some,
      Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def]
  case blockEnde count =>
    refine ⟨_, _, rfl, rfl, .cons ?_ .nil⟩
    change (Span.mk (Interval.point 0) (Interval.point count) (Interval.point scope.length)).Abstracts
      (Span.length count frame.lokale.length)
    rw [length]
    exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
  all_goals
    refine ⟨_, _, rfl, rfl, .cons ?_ .nil⟩
    exact ⟨_, _, rfl, ⟨le_rfl, le_rfl⟩, ⟨le_of_eq (congrArg Int.ofNat length.symm),
      le_of_eq (congrArg Int.ofNat length)⟩⟩

theorem sourceNumericSlotRows (layout : SourceNumericSlotLayoutAussage)
    (tree : Ast.Unit) (checked : checkSourceNumericFacts tree = true) :
    let p := fragment .unit tree
    ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        let frame := s.lokal c
        kopf p.code s c = some b → numericSlotInstruction b = true →
        ∃ row operands, sourceNumericFacts tree frame.pc = some row ∧
          NumericOperands frame b = some operands ∧ List.Forall₂ NumericFact.Describes row operands := by
  intro p platform run valid cut c b s frame head slot
  obtain ⟨scope, emitted, length⟩ := layout tree checked platform run valid cut c b head slot
  exact sourceSlotRow_describes tree frame b scope (kopf_code head) slot emitted length

theorem sourceNumericSlotLayout_erfuellbar :
    ∃ (tree : Ast.Unit) (platform : Plattform) (run : I.Lauf ((fragment .unit tree).einheit platform))
      (cut : I.Schnitt ((fragment .unit tree).einheit platform) run) (c : Kontext) (b : Befehl),
      let p := fragment .unit tree
      let s := run.zeit.zustand cut.val
      checkSourceNumericFacts tree = true ∧ I.Laeufe (p.einheit platform) run ∧
      kopf p.code s c = some b ∧ numericSlotInstruction b = true ∧ b = .lesen 0 0 ∧
      ∃ scope, p.quellScopeAt (s.lokal c).pc = some scope ∧ (s.lokal c).lokale.length = scope.length := by
  obtain ⟨platform, run, cut, c, b, valid, head, required⟩ := boundsRunBeweis
  have member := kopf_mem head
  rw [boundsUnit_code] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [requiresNumericFacts, numericOperandDecoder, Option.isSome, Bool.false_eq_true] at required
  let p := fragment .unit boundsUnit
  let frame := (run.zeit.zustand cut.val).lokal c
  have position : frame.pc = 2 := boundsLesenPc (kopf_position head)
  have liveLength : frame.lokale.length = 1 := by
    have size := boundsLokale platform run valid cut.val c
    change frame.lokale.length = boundsBootCount + boundsBinds frame.pc at size
    rw [position] at size
    exact size
  have checked : checkSourceNumericFacts boundsUnit = true := by
    unfold checkSourceNumericFacts
    simp only [Bool.and_eq_true]
    exact ⟨⟨rfl, boundsUnit.2.checkFutureOwnership_current⟩, rfl⟩
  refine ⟨boundsUnit, platform, run, cut, c, .lesen 0 0, checked, valid, head, rfl, rfl,
    [⟨boundsName, .int 0 0, false, true, false⟩], ?_, liveLength⟩
  change p.quellScopeAt frame.pc = _
  rw [position]
  rfl

end Gabbro.Core.Ast.InternalState
