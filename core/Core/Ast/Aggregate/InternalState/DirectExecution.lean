module

public import Core.Ast.Aggregate.InternalState.SourceFactsRegistry
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Write a typed value to an established local slot. -/
def lowerLocalWrite (frame : Rahmen) (index : Fin frame.lokale.length)
    (type : Ty .value) (value : Wert type) : Rahmen :=
  { frame with pc := frame.pc + 1, lokale := frame.lokale.set index.val (some ⟨type, value⟩) }

/-- The frame operands for direct execution. The index proofs belong to the
    checked transfer, and the resulting frame uses the direct operation. -/
inductive DirectNumericTransfer (frame : Rahmen) : Befehl → Rahmen → Prop where
  | arrayRead (base : Nat) (element : Ty .value) (count : Nat)
      (values : Vector (Wert element) count) (index : Ganzzahl)
      (nonnegative : 0 ≤ index.zahl.wert) (inBounds : index.zahl.wert.toNat < count)
      (resident : (frame.temp base).bind (wertAls (.array element count)) = some values)
      (indexAt : frame.zahl (base + 1) = some index) :
      DirectNumericTransfer frame (.liesArray base element count)
        (lowerArrayRead frame base element values ⟨index.zahl.wert.toNat, inBounds⟩)
  | textRead (base capacity : Nat) (text : TextValue capacity) (index : Ganzzahl)
      (nonnegative : 0 ≤ index.zahl.wert) (inBounds : index.zahl.wert.toNat < text.bytes.size)
      (resident : (frame.temp base).bind (wertAls (.text capacity)) = some text)
      (indexAt : frame.zahl (base + 1) = some index) :
      DirectNumericTransfer frame (.textIndex base capacity)
        (lowerTextRead frame base text ⟨index.zahl.wert.toNat, inBounds⟩)
  | slice (base capacity : Nat) (text : TextValue capacity) (first last : Ganzzahl)
      (valid : 0 ≤ first.zahl.wert ∧ first.zahl.wert ≤ last.zahl.wert ∧
        last.zahl.wert ≤ (text.bytes.size : Int))
      (resident : (frame.temp base).bind (wertAls (.text capacity)) = some text)
      (firstAt : frame.zahl (base + 1) = some first)
      (lastAt : frame.zahl (base + 2) = some last) :
      DirectNumericTransfer frame (.substring base capacity)
        (lowerSlice frame base text first.zahl.wert.toNat last.zahl.wert.toNat
          (by have := valid.2.1; omega) (by have := valid.1; have := valid.2; omega))
  | localRead (dst : Nat) (index : Fin frame.lokale.length) :
      DirectNumericTransfer frame (.lesen dst index.val) (lowerLocalRead frame dst index)
  | drop (count : Nat) (fits : count ≤ frame.lokale.length) :
      DirectNumericTransfer frame (.blockEnde count) (lowerDrop frame count fits)
  | localWrite (source : Nat) (slot : Fin frame.lokale.length) (type : Ty .value)
      (value : Wert type) (sourceAt : (frame.temp source).bind (wertIn type) = some ⟨type, value⟩) :
      DirectNumericTransfer frame (.zuweisen source slot.val type) (lowerLocalWrite frame slot type value)
  | fieldWrite (source : Nat) (slot : Fin frame.lokale.length) (name : List Char)
      (labels : List Identifier) (types : List (Ty .value)) (field : Fin types.length)
      (record : Wert (recordValueType name labels types)) (value : Wert (types.get field))
      (oldAt : frame.lokale[slot.val]?.join.bind (wertAls (recordValueType name labels types)) = some record)
      (sourceAt : (frame.temp source).bind (wertAls (types.get field)) = some value) :
      DirectNumericTransfer frame (.setzeRecordFeld source slot.val name labels types field)
        (lowerLocalWrite frame slot (recordValueType name labels types) (tupleSet types field value record))
  | textLength (base capacity : Nat) (text : TextValue capacity)
      (resident : (frame.temp base).bind (wertAls (.text capacity)) = some text) :
      DirectNumericTransfer frame (.textLength base capacity)
        (frame.schreibe base (some ⟨.int 0 capacity, text.lengthValue⟩))

theorem DirectNumericTransfer.privat (h : DirectNumericTransfer frame b after) : b.Privat := by
  cases h <;> exact Or.inl rfl

theorem DirectNumericTransfer.reference (agreement : InternalNumericLoweringAussage)
    (h : DirectNumericTransfer frame b after) (live : Nat → Bool) :
    b.auswerten frame live = after := by
  cases h with
  | arrayRead base element count values index nonnegative inBounds resident indexAt =>
    exact agreement.2.1 frame base element count values index nonnegative inBounds resident indexAt
  | textRead base capacity text index nonnegative inBounds resident indexAt =>
    exact agreement.2.2.1 frame base capacity text index nonnegative inBounds resident indexAt
  | slice base capacity text first last valid resident firstAt lastAt =>
    exact agreement.2.2.2.1 frame base capacity text first last valid resident firstAt lastAt
  | localRead dst index => exact directSlotLowering.1 frame dst index
  | drop count fits => exact directSlotLowering.2.1 frame count fits
  | localWrite source slot type value sourceAt =>
    simp only [Befehl.auswerten, sourceAt, lowerLocalWrite]
  | fieldWrite source slot name labels types field record value oldAt sourceAt =>
    let type := recordValueType name labels types
    have updated : (do
        let old ← frame.lokale[slot.val]?.join.bind (wertAls type)
        let item ← (frame.temp source).bind (wertAls (types.get field))
        pure (⟨type, tupleSet types field item old⟩ : Dynamisch)) =
        some ⟨type, tupleSet types field value record⟩ := by
      have oldTyped : frame.lokale[slot.val]?.join.bind (wertAls type) = some record := oldAt
      rw [oldTyped, sourceAt] <;> rfl
    exact congrArg (fun packed : Option Dynamisch =>
      { frame with pc := frame.pc + 1, lokale := frame.lokale.set slot.val packed }) updated
  | textLength base capacity text resident =>
    simp only [Befehl.auswerten, resident] <;> rfl

/-- The implementation consumes typed operands and performs the direct update.
    The ideal rule retains the reference transfer. -/
def directNumericRule (b : Befehl) : Semantik.Regel where
  impl c s _ plans u :=
    ∃ frame, DirectNumericTransfer (s.lokal c) b frame ∧
      plans = [b.plan (s.lokal c) 0] ∧ u = { s with lokal := Function.update s.lokal c frame }
  ideal := b.ideal

theorem directNumericRule_sound (agreement : InternalNumericLoweringAussage)
    {b : Befehl} {c : Kontext} {s u : Zustand} {w : PUnit} {plans : List Plan}
    (step : (directNumericRule b).impl c s w plans u) : (directNumericRule b).ideal c s w plans u := by
  obtain ⟨frame, transfer, plan, rfl⟩ := step
  exact (b.ideal_privat transfer.privat c s w plans _).2
    ⟨plan, by simp only [Befehl.nach, transfer.reference agreement s.regionLive]⟩

theorem directNumericRule_complete (agreement : InternalNumericLoweringAussage)
    {b : Befehl} {c : Kontext} {s u : Zustand} {w : PUnit} {plans : List Plan}
    (operands : ∃ frame, DirectNumericTransfer (s.lokal c) b frame)
    (step : (directNumericRule b).ideal c s w plans u) : (directNumericRule b).impl c s w plans u := by
  obtain ⟨frame, transfer⟩ := operands
  obtain ⟨plan, rfl⟩ := (b.ideal_privat transfer.privat c s w plans u).1 step
  exact ⟨frame, transfer, plan, by simp only [Befehl.nach, transfer.reference agreement s.regionLive]⟩

/-- Direct local steps of distinct contexts keep each other's typed inputs
    and commute with the same plans. -/
theorem directNumericRules_commute {a b : Befehl} {c d : Kontext} {s sa sb : Zustand}
    {pa pb : List Plan} (different : c ≠ d)
    (first : (directNumericRule a).impl c s () pa sa)
    (second : (directNumericRule b).impl d s () pb sb) :
    ∃ final, (directNumericRule b).impl d sa () pb final ∧
      (directNumericRule a).impl c sb () pa final := by
  obtain ⟨ca, ta, planA, rfl⟩ := first
  obtain ⟨cb, tb, planB, rfl⟩ := second
  have inputA : Function.update s.lokal d cb c = s.lokal c :=
    Function.update_of_ne different cb s.lokal
  have inputB : Function.update s.lokal c ca d = s.lokal d :=
    Function.update_of_ne different.symm ca s.lokal
  let final := { s with lokal := Function.update (Function.update s.lokal c ca) d cb }
  refine ⟨final, ⟨cb, ?_, ?_, rfl⟩, ⟨ca, ?_, ?_, ?_⟩⟩
  · change DirectNumericTransfer (Function.update s.lokal c ca d) b cb
    simpa only [inputB] using tb
  · change pb = [b.plan (Function.update s.lokal c ca d) 0]
    simpa only [inputB] using planB
  · change DirectNumericTransfer (Function.update s.lokal d cb c) a ca
    simpa only [inputA] using ta
  · change pa = [a.plan (Function.update s.lokal d cb c) 0]
    simpa only [inputA] using planA
  · change final = { s with lokal := Function.update (Function.update s.lokal d cb) c ca }
    simp only [final, Function.update_comm different]

/-- The remaining source-to-implementation obligation. The checked source
    program supplies every typed operand of its direct instructions at each
    reached head. The two rule proofs then preserve the full state and plan. -/
def NumericDirectExecutionAussage : Prop :=
  ∀ (tree : Ast.Unit), checkSourceNumericFacts tree = true →
    let p := fragment .unit tree
    ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b → requiresNumericFacts b = true →
        ∃ after, DirectNumericTransfer (s.lokal c) b after

/-- Install direct implementation rules in a source unit after the static
    check, operand coverage and transfer equivalence have been established.
    Selection is by instruction form. -/
def lowerNumericUnit (_coverage : NumericDirectExecutionAussage)
    (_agreement : InternalNumericLoweringAussage) (tree : Ast.Unit)
    (_checked : checkSourceNumericFacts tree = true) (platform : Plattform) : Semantik.Einheit :=
  let E := (fragment .unit tree).einheit platform
  let rule := fun b => if requiresNumericFacts b then directNumericRule b else E.system.regel b
  { E with system := { E.system with regel := rule } }

theorem lowerNumericUnit_ideal (coverage : NumericDirectExecutionAussage)
    (agreement : InternalNumericLoweringAussage) (tree : Ast.Unit)
    (checked : checkSourceNumericFacts tree = true) (platform : Plattform) (b : Befehl) :
    ((lowerNumericUnit coverage agreement tree checked platform).system.regel b).ideal = b.ideal := by
  change (if requiresNumericFacts b then directNumericRule b else b.regel).ideal = b.ideal
  split <;> rfl

/-- At a reached source head the direct rule implements the reference rule
    with the same incoming state, plan and successor. -/
theorem checkedNumericDirectStep (coverage : NumericDirectExecutionAussage)
    (agreement : InternalNumericLoweringAussage) (tree : Ast.Unit)
    (checked : checkSourceNumericFacts tree = true) (platform : Plattform) :
    let p := fragment .unit tree
    let output := lowerNumericUnit coverage agreement tree checked platform
    ∀ (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b → requiresNumericFacts b = true →
        ∀ w plans after, (output.system.regel b).impl c s w plans after ↔ b.ideal c s w plans after := by
  intro p output run valid cut c b s head direct w plans after
  have available := coverage tree checked platform run valid cut c b head direct
  change ((if requiresNumericFacts b then directNumericRule b else (p.einheit platform).system.regel b).impl
    c s w plans after) ↔ b.ideal c s w plans after
  simp only [direct, if_true]
  exact ⟨directNumericRule_sound agreement, directNumericRule_complete agreement available⟩

/-- The installed table preserves every context step at a reached cut of the
    source run, including the steps outside the direct transfer fragment. -/
theorem lowerNumericUnit_contextStep (coverage : NumericDirectExecutionAussage)
    (agreement : InternalNumericLoweringAussage) (tree : Ast.Unit)
    (checked : checkSourceNumericFacts tree = true) (platform : Plattform)
    (run : I.Lauf ((fragment .unit tree).einheit platform))
    (valid : I.Laeufe ((fragment .unit tree).einheit platform) run)
    (cut : I.Schnitt ((fragment .unit tree).einheit platform) run)
    (c : Kontext) (w : PUnit) (plans : List Plan) (after : Zustand) :
    let E := (fragment .unit tree).einheit platform
    let s := run.zeit.zustand cut.val
    (lowerNumericUnit coverage agreement tree checked platform).system.ImplSchritt c s w plans after ↔
      E.system.ISchritt c s w plans after := by
  intro E s
  let output := lowerNumericUnit coverage agreement tree checked platform
  have rule (b : Befehl) (head : kopf (fragment .unit tree).code s c = some b) :
      (output.system.regel b).impl c s w plans after ↔ (E.system.regel b).ideal c s w plans after := by
    by_cases selected : requiresNumericFacts b = true
    · exact checkedNumericDirectStep coverage agreement tree checked platform run valid cut c b head
        selected w plans after
    · change (if requiresNumericFacts b then directNumericRule b else E.system.regel b).impl
        c s w plans after ↔ (E.system.regel b).ideal c s w plans after
      rw [if_neg selected] <;> exact Iff.rfl
  exact ⟨fun ⟨b, head, step⟩ => ⟨b, head, (rule b head).mp step⟩,
    fun ⟨b, head, step⟩ => ⟨b, head, (rule b head).mpr step⟩⟩

/-- A parsed, checked local read has a reachable direct implementation step. -/
def NumericDirectExecutionErfuellbarAussage : Prop :=
  ∀ (platform : Plattform) (start : AussenStart), ∃ (tree : Ast.Unit) (text : Text.RawText) (s after : Zustand),
    let p := fragment .unit tree
    let E := p.einheit platform
    let read := Befehl.lesen 0 0
    Ast.Parse (category := .unit) text tree ∧ checkSourceNumericFacts tree = true ∧
    E.system.IErreichbar (I.startzustand E start).2 s ∧ E.system.kopf s eintritt = some read ∧
    requiresNumericFacts read = true ∧
    (directNumericRule read).impl eintritt s () [read.plan (s.lokal eintritt) 0] after

theorem numericDirectExecution_erfuellbar : NumericDirectExecutionErfuellbarAussage := by
  intro platform start
  obtain ⟨tree, text, s, parsed, checked, reached, head, _, _, row, operands, rowAt, decoded, related⟩ :=
    (sourceNumericFacts_erfuellbar platform start).2
  let frame := s.lokal eintritt
  let read := Befehl.lesen 0 0
  have rowCheck : checkNumericFragment (fragment .unit tree) (sourceNumericFacts tree) = true :=
    (Bool.and_eq_true_iff.mp checked).2
  have bounds := numericBoundsAtHead rowCheck head rfl rowAt related
  have operandsEq : [Span.index 0 frame.lokale.length] = operands := Option.some.inj decoded
  subst operands
  have value := bounds (Span.index 0 frame.lokale.length) List.mem_cons_self
  have fits : 0 < frame.lokale.length := by
    have ending : (0 : Int) + 1 ≤ (frame.lokale.length : Int) := value.2.2
    omega
  let after := lowerLocalRead frame 0 ⟨0, fits⟩
  exact ⟨tree, text, s, { s with lokal := Function.update s.lokal eintritt after },
    parsed, checked, reached, head, rfl, after, .localRead 0 ⟨0, fits⟩, rfl, rfl⟩

end Gabbro.Core.Ast.InternalState
