module

public import Core.Ast.Aggregate.InternalState.DirectExecution
public import Core.Ast.Aggregate.InternalState.SourceLayout

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Typed values needed by direct transfers beyond the operands already decoded
    by the numerical span relation. -/
def NumericExtraOperands (frame : Rahmen) : Befehl → Prop
  | .liesArray base element count =>
    ∃ values, (frame.temp base).bind (wertAls (.array element count)) = some values
  | .zuweisen src _ type =>
    ∃ value, (frame.temp src).bind (wertIn type) = some ⟨type, value⟩
  | .setzeRecordFeld src index name labels types field =>
    (∃ record, frame.lokale[index]?.join.bind (wertAls (recordValueType name labels types)) = some record) ∧
    (∃ value, (frame.temp src).bind (wertAls (types.get field)) = some value)
  | _ => True

def NumericTransferFromBoundsAussage : Prop :=
  ∀ (frame : Rahmen) (b : Befehl) (operands : List (Span Int)),
    requiresNumericFacts b = true → NumericOperands frame b = some operands →
    (∀ operand ∈ operands, operand.InBounds) → NumericExtraOperands frame b →
    ∃ after, DirectNumericTransfer frame b after

private theorem singletonBound {span : Span Int} {operands : List (Span Int)}
    (decoded : some [span] = some operands) (bounds : ∀ operand ∈ operands, Span.InBounds operand) :
    span.InBounds := by
  cases Option.some.inj decoded
  exact bounds span List.mem_cons_self

theorem numericTransferFromBounds : NumericTransferFromBoundsAussage := by
  intro frame b operands required decoded bounds extra
  cases b <;>
    first | (simp only [requiresNumericFacts, numericOperandDecoder, Option.isSome] at required; contradiction)
          | skip
  case lesen dst index =>
    have h := singletonBound decoded bounds
    have fit : index < frame.lokale.length := by
      have limit : (index : Int) + 1 ≤ frame.lokale.length := h.2.2
      omega
    exact ⟨_, .localRead dst ⟨index, fit⟩⟩
  case blockEnde drop =>
    have h := singletonBound decoded bounds
    have fit : drop ≤ frame.lokale.length := by
      have limit : (drop : Int) ≤ frame.lokale.length := h.2.2
      omega
    exact ⟨_, .drop drop fit⟩
  case zuweisen src index type =>
    have h := singletonBound decoded bounds
    have fit : index < frame.lokale.length := by
      have limit : (index : Int) + 1 ≤ frame.lokale.length := h.2.2
      omega
    obtain ⟨value, found⟩ := extra
    exact ⟨_, .localWrite src ⟨index, fit⟩ type value found⟩
  case setzeRecordFeld src index name labels types field =>
    have h := singletonBound decoded bounds
    have fit : index < frame.lokale.length := by
      have limit : (index : Int) + 1 ≤ frame.lokale.length := h.2.2
      omega
    obtain ⟨⟨record, resident⟩, ⟨value, found⟩⟩ := extra
    exact ⟨_, .fieldWrite src ⟨index, fit⟩ name labels types field record value resident found⟩
  case liesArray base element count =>
    obtain ⟨values, resident⟩ := extra
    cases atIndex : frame.zahl (base + 1) with
    | none =>
      simp only [NumericOperands, numericOperandDecoder, Rahmen.ganz, atIndex, Option.map_none,
        bind, Option.bind_none, reduceCtorEq] at decoded
    | some index =>
      simp only [NumericOperands, numericOperandDecoder, Rahmen.ganz, atIndex, Option.map_some,
        bind, Option.bind_some, pure, Option.pure_def] at decoded
      have h := singletonBound decoded bounds
      have fit : index.zahl.wert.toNat < count := by
        have lower : 0 ≤ index.zahl.wert := h.1
        have upper : index.zahl.wert + 1 ≤ count := h.2.2
        omega
      exact ⟨_, .arrayRead base element count values index h.1 fit resident atIndex⟩
  case textIndex base capacity =>
    cases resident : (frame.temp base).bind (wertAls (.text capacity)) with
    | none =>
      simp only [NumericOperands, numericOperandDecoder, Option.bind_eq_bind, resident,
        Option.bind_none, reduceCtorEq] at decoded
    | some value =>
      cases atIndex : frame.zahl (base + 1) with
      | none =>
        simp only [NumericOperands, numericOperandDecoder, Option.bind_eq_bind, resident, Rahmen.ganz,
          atIndex, Option.map_none, Option.bind_some, Option.bind_none, reduceCtorEq] at decoded
      | some index =>
        simp only [NumericOperands, numericOperandDecoder, Option.bind_eq_bind, resident, Rahmen.ganz,
          atIndex, Option.map_some, Option.bind_some, pure, Option.pure_def] at decoded
        have h := singletonBound decoded bounds
        have fit : index.zahl.wert.toNat < value.bytes.size := by
          have lower : 0 ≤ index.zahl.wert := h.1
          have upper : index.zahl.wert + 1 ≤ value.bytes.size := h.2.2
          omega
        exact ⟨_, .textRead base capacity value index h.1 fit resident atIndex⟩
  case substring base capacity =>
    cases resident : (frame.temp base).bind (wertAls (.text capacity)) <;>
      cases atFirst : frame.zahl (base + 1) <;> cases atLast : frame.zahl (base + 2) <;>
      simp only [NumericOperands, numericOperandDecoder, Option.bind_eq_bind, resident, Rahmen.ganz,
        atFirst, atLast, Option.map_none, Option.map_some, Option.bind_some, Option.bind_none,
        pure, Option.pure_def, reduceCtorEq] at decoded
    exact ⟨_, .slice base capacity _ _ _ (singletonBound decoded bounds) resident atFirst atLast⟩
  case textLength base capacity =>
    cases resident : (frame.temp base).bind (wertAls (.text capacity)) with
    | none =>
      simp only [NumericOperands, numericOperandDecoder, Option.bind_eq_bind, resident,
        Option.bind_none, reduceCtorEq] at decoded
    | some value => exact ⟨_, .textLength base capacity value resident⟩

theorem numericTransferFromBounds_erfuellbar (platform : Plattform) (start : AussenStart) :
    ∃ (tree : Ast.Unit) (s : Zustand) (operands : List (Span Int)),
      let p := fragment .unit tree
      let E := p.einheit platform
      let b := Befehl.lesen 0 0
      E.system.IErreichbar (I.startzustand E start).2 s ∧ E.system.kopf s eintritt = some b ∧
      requiresNumericFacts b = true ∧ NumericOperands (s.lokal eintritt) b = some operands ∧
      (∀ operand ∈ operands, operand.InBounds) ∧ NumericExtraOperands (s.lokal eintritt) b := by
  obtain ⟨tree, _, s, _, checked, reached, head, _, _, row, operands, rowAt, decoded, describes⟩ :=
    (sourceNumericFacts_erfuellbar platform start).2
  have rows := (Bool.and_eq_true_iff.mp checked).2
  exact ⟨tree, s, operands, reached, head, rfl, decoded,
    numericBoundsAtHead rows head rfl rowAt describes, trivial⟩

/-- Open run obligation (the typed-carrier leg used by `numericDirectExecution_of`
    and by `numericDirectExecution_of_sound`). Preserve the source type of the base
    and source values that the span decoder does not inspect. Call and loop edges
    must restore these types; the checker does not supply that transport. -/
def SourceNumericOperandPresenceAussage : Prop :=
  ∀ (tree : Ast.Unit), checkSourceNumericFacts tree = true →
    let p := fragment .unit tree
    ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b → requiresNumericFacts b = true → NumericExtraOperands (s.lokal c) b

theorem sourceNumericOperandPresence_erfuellbar :
    ∃ (tree : Ast.Unit) (platform : Plattform) (run : I.Lauf ((fragment .unit tree).einheit platform))
      (cut : I.Schnitt ((fragment .unit tree).einheit platform) run) (c : Kontext),
      let p := fragment .unit tree
      let s := run.zeit.zustand cut.val
      checkSourceNumericFacts tree = true ∧ I.Laeufe (p.einheit platform) run ∧
      kopf p.code s c = some (.lesen 0 0) ∧ requiresNumericFacts (.lesen 0 0) = true ∧
      NumericExtraOperands (s.lokal c) (.lesen 0 0) := by
  obtain ⟨tree, platform, run, cut, c, _, checked, valid, head, _, rfl, _⟩ :=
    sourceNumericSlotLayout_erfuellbar
  exact ⟨tree, platform, run, cut, c, checked, valid, head, rfl, trivial⟩

theorem numericDirectExecution_of (sound : SourceNumericFactsSoundAussage)
    (presence : SourceNumericOperandPresenceAussage) : NumericDirectExecutionAussage := by
  intro tree checked p platform run valid cut c b s head required
  obtain ⟨operands, decoded, bounds⟩ :=
    checkedSourceNumericBounds sound tree checked platform run valid cut c b head required
  exact numericTransferFromBounds (s.lokal c) b operands required decoded bounds
    (presence tree checked platform run valid cut c b head required)

end Gabbro.Core.Ast.InternalState
