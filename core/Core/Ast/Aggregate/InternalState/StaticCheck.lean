module

public import Core.Ast.Aggregate.InternalState.Lowering
public import Core.Ziel.Korrektheit.Waechter.WaechterAnalyse
import Core.Ast.Semantik.Kernregister

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Ziel.Korrektheit.WaechterAnalyse

/-- An interval fact taken at a particular instruction pointer. An element access
    keeps the correlation between its two endpoints; other spans use separate facts. -/
inductive NumericFact where
  | index (position extent : Interval)
  | span (bounds : Span Interval)

def NumericFact.check : NumericFact → Bool
  | .index position size => checkIndex position size
  | .span bounds => bounds.check

def NumericFact.Describes (fact : NumericFact) (value : Span Int) : Prop :=
  match fact with
  | .index i size =>
    ∃ offset extent, value = Span.index offset extent ∧ i.Contains offset ∧ size.Contains extent
  | .span bounds => bounds.Abstracts value

theorem NumericFact.inBounds_of_check {fact : NumericFact} {value : Span Int}
    (describes : fact.Describes value) (checked : fact.check = true) : value.InBounds := by
  cases fact with
  | index i size =>
    obtain ⟨offset, extent, rfl, index, extentBound⟩ := describes
    exact indexCheck i size offset extent index extentBound checked
  | span bounds => exact Span.inBounds_of_check describes checked

/-- Reuse the current checker's integer and text-length hulls for guarded
    expressions. The caller selects the whole code or the forward prefix in
    the same way as the current guard analysis. -/
def guardedNumericFact (code : List Befehl) : Befehl → Option NumericFact
  | .liesArray base _ count => do
    let (lo, hi) ← umgebungInt code (base + 1)
    return .index ⟨lo, hi⟩ (Interval.point count)
  | .textIndex base _ => do
    let (minLength, maxLength) ← umgebungText code base
    let (lo, hi) ← umgebungInt code (base + 1)
    return .index ⟨lo, hi⟩ ⟨minLength, maxLength⟩
  | .substring base _ => do
    let (minLength, maxLength) ← umgebungText code base
    let (loFirst, hiFirst) ← umgebungInt code (base + 1)
    let (loLast, hiLast) ← umgebungInt code (base + 2)
    return .span ⟨⟨loFirst, hiFirst⟩, ⟨loLast, hiLast⟩, ⟨minLength, maxLength⟩⟩
  | _ => none

/-- The new certificate format preserves the current Boolean verdict for all
    three guarded expression instructions, including unknown input hulls. -/
def GuardedNumericFactAgreementAussage : Prop :=
  ∀ (code : List Befehl) (b : Befehl),
    (match b with
      | .liesArray .. | .textIndex .. | .substring .. => True
      | _ => False) →
    (guardedNumericFact code b).any NumericFact.check = pruefeBedarf code b

/-- Check every statically supplied operand fact. An absent row refuses the unit
    when source elaboration has classified the instruction as a numeric access. -/
def checkNumericCode (code : List Befehl) (facts : Nat → Option (List NumericFact))
    (requiresFacts : Befehl → Bool) : Bool :=
  (code.zipIdx).all fun (instruction, pc) =>
    if requiresFacts instruction then
      (facts pc).any fun row => !row.isEmpty && row.all NumericFact.check
    else true

/-- The classifier for the numerical transfers already grounded in the core evaluator.
    Additional access forms must extend this classification and their lowering together. -/
def requiresNumericFacts (b : Befehl) : Bool :=
  (numericOperandDecoder b).isSome

def checkNumericFragment (p : Fragment) (facts : Nat → Option (List NumericFact)) : Bool :=
  checkNumericCode p.code facts requiresNumericFacts

/-- Whole-unit dataflow obligation, prior to erasing checks. Even a cut without a
    hardware opportunity must have all the operands at the source instruction.
    Fact production must prove the same property across calls and loop back edges. -/
def NumericFactsAtHeads (p : Fragment) (facts : Nat → Option (List NumericFact)) : Prop :=
  ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
    ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
      let s := run.zeit.zustand cut.val
      kopf p.code s c = some b → requiresNumericFacts b = true →
      ∃ row operands, facts (s.lokal c).pc = some row ∧
        NumericOperands (s.lokal c) b = some operands ∧ List.Forall₂ NumericFact.Describes row operands

/-- Each covered internal index, local slot, length and slice is in bounds at each
    reachable head. Row validation is static and independent of the interpreter's guards. -/
def InternalNumericBoundsAussage : Prop :=
  ∀ (p : Fragment) (facts : Nat → Option (List NumericFact)),
    NumericFactsAtHeads p facts → checkNumericFragment p facts = true →
    ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b → requiresNumericFacts b = true →
        ∃ operands, NumericOperands (s.lokal c) b = some operands ∧ ∀ operand ∈ operands, operand.InBounds

private theorem operandsInBounds {row operands}
    (describes : List.Forall₂ NumericFact.Describes row operands)
    (checked : row.all NumericFact.check = true) :
    ∀ operand ∈ operands, Span.InBounds operand := by
  induction describes with
  | nil => exact fun _ member => (List.not_mem_nil member).elim
  | cons related rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    intro operand member
    rcases List.mem_cons.mp member with rfl | tail
    · exact NumericFact.inBounds_of_check related checked.1
    · exact ih checked.2 operand tail

/-- A checked row supplies bounds at its instruction head once its operands
    are related to the row. This is independent of how reachability is proved. -/
theorem numericBoundsAtHead {p : Fragment} {facts : Nat → Option (List NumericFact)}
    {s : Zustand} {c : Kontext} {b : Befehl} {row : List NumericFact} {operands : List (Span Int)}
    (checked : checkNumericFragment p facts = true) (head : kopf p.code s c = some b)
    (required : requiresNumericFacts b = true) (rowAt : facts (s.lokal c).pc = some row)
    (describes : List.Forall₂ NumericFact.Describes row operands) :
    ∀ operand ∈ operands, operand.InBounds := by
  have located : (b, (s.lokal c).pc) ∈ p.code.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (kopf_code head)
  unfold checkNumericFragment checkNumericCode at checked
  have accepted := List.all_eq_true.mp checked _ located
  change (if requiresNumericFacts b then
    (facts (s.lokal c).pc).any (fun r => !r.isEmpty && r.all NumericFact.check)
    else true) = true at accepted
  simp only [required, if_true, rowAt, Option.any, Bool.and_eq_true] at accepted
  exact operandsInBounds describes accepted.2

theorem internalNumericBounds : InternalNumericBoundsAussage := by
  intro p facts sound checked platform run valid cut c b s head required
  obtain ⟨row, operands, rowAt, decoded, describes⟩ := sound platform run valid cut c b head required
  exact ⟨operands, decoded, numericBoundsAtHead checked head required rowAt describes⟩

/-- At least one real source occurrence must meet both the executable check
    and the reachable-cut relation used by the erasure proof. -/
def InternalNumericBoundsErfuellbarAussage : Prop :=
  ∃ (tree : Ast.Unit) (facts : Nat → Option (List NumericFact)) (platform : Plattform),
    let p := fragment .unit tree
    ∃ (run : I.Lauf (p.einheit platform)) (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
    NumericFactsAtHeads p facts ∧ checkNumericFragment p facts = true ∧
    I.Laeufe (p.einheit platform) run ∧
    kopf p.code (run.zeit.zustand cut.val) c = some b ∧ requiresNumericFacts b = true

/-- Composition at the reference evaluator. The bounds proof and both direct transfer
    equalities are required together before using the transfer to erase a guard. -/
def InternalNumericLoweringAussage : Prop :=
  InternalNumericBoundsAussage ∧ DirectArrayReadAussage ∧ DirectTextReadAussage ∧
    DirectSliceAussage ∧ DirectSlotLoweringAussage

end Gabbro.Core.Ast.InternalState
