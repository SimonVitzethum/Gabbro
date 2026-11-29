module

public import Core.Ast.LowLevel.Dma.Value

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Device

open Katalog Maschine

def DmaAtResultAussage (loans : LoanState) (value : DmaValue) (offset length : Nat)
    (handler : Identifier) (outcome : DmaAtOutcome) : Prop :=
  match outcome with
  | .outside chosen => chosen = handler
  | .selected part =>
    part.region = value.region ∧ part.device = value.device ∧
      value.address ≤ part.address ∧ part.address + part.length ≤ value.address + value.length ∧
      (DmaValue.valid loans.sessions value → DmaValue.valid loans.sessions part)

def DmaAtMeaningAussage : Prop :=
  ∀ loans value offset length handler,
    (DmaValue.atStep loans value offset length handler).2 = loans ∧
      DmaAtResultAussage loans value offset length handler (value.at offset length handler)

theorem dmaAt_meaning : DmaAtMeaningAussage := by
  intro loans value offset length handler
  constructor
  · rfl
  · by_cases inside : 0 < length ∧ offset + length ≤ value.length
    · simp only [DmaValue.at, inside, if_true, DmaAtResultAussage]
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · change value.address ≤ value.address + offset
        omega
      · change value.address + offset + length ≤ value.address + value.length
        omega
      · intro valid
        rcases valid with ⟨session, found, live, regionEq, positive, lower, upper⟩
        refine ⟨session, found, live, regionEq, ?_, ?_, ?_⟩
        · exact inside.1
        · change session.region.extent.von ≤ value.address + offset
          omega
        · change value.address + offset + length ≤ session.region.extent.bis
          omega
    · simp only [DmaValue.at, inside, if_false, DmaAtResultAussage]

def LendYieldAussage : Prop :=
  ∀ k (binding : Binding k) region c before event after,
    lend binding region c before event after →
      (after.sessions binding.object).map (fun session => session.dmaValue binding.object) =
          some ⟨region.handle.objekt, binding.object, region.extent.von,
            region.extent.bis - region.extent.von⟩ ∧
      DmaValue.valid after.sessions ⟨region.handle.objekt, binding.object, region.extent.von,
        region.extent.bis - region.extent.von⟩

theorem lend_yields_dmaValue : LendYieldAussage := by
  intro k binding region c before event after step
  obtain ⟨held, free, readyPhase, idle, empty, covered, transition, eventEq, afterEq⟩ := step
  have found : after.sessions binding.object = some ⟨region, .live, []⟩ := by
    rw [afterEq]
    simp only [setLoan, Function.update_self]
  rcases covered with ⟨mapping, mapped, covers⟩
  have spanNonempty : region.extent.von < region.extent.bis := covers.2.1.2.1
  refine ⟨?_, ?_⟩
  · rw [found]
    rfl
  · refine ⟨⟨region, .live, []⟩, found, rfl, rfl, ?_, ?_, ?_⟩
    · exact Nat.sub_pos_of_lt spanNonempty
    · exact Nat.le_refl _
    · change region.extent.von + (region.extent.bis - region.extent.von) ≤ region.extent.bis
      rw [Nat.add_sub_of_le (Nat.le_of_lt spanNonempty)]

private def dmaExampleName : Identifier :=
  keywordName 't' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

private def dmaExampleFieldName : Identifier :=
  keywordName 'b' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

private def dmaExampleOutsideName : Identifier :=
  keywordName 'h' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

private def dmaExampleDevice : Objekt := ⟨.virtio, 3⟩

private def dmaExampleSession : LoanSession :=
  ⟨⟨⟨0, 0⟩, ⟨0, 4096⟩, true, true⟩, .live, []⟩

private def dmaExampleValue : DmaValue := ⟨0, dmaExampleDevice, 0, 4096⟩

private def dmaExampleSessions : Objekt → Option LoanSession :=
  fun object => if object = dmaExampleDevice then some dmaExampleSession else none

private theorem dmaExampleValid : DmaValue.valid dmaExampleSessions dmaExampleValue := by
  unfold DmaValue.valid dmaExampleSessions dmaExampleValue dmaExampleSession dmaExampleDevice
  simp only [eq_self, if_true]
  refine ⟨⟨⟨⟨0, 0⟩, ⟨0, 4096⟩, true, true⟩, .live, []⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change 0 < (4096 : Nat)
    omega
  · change (0 : Nat) ≤ 0
    omega
  · change (0 : Nat) + 4096 ≤ 4096
    omega

def DmaAtErfuellbarAussage : Prop :=
  ∃ (value part : DmaValue) (offset length : Nat) (handler : Identifier),
    value.at offset length handler = .selected part ∧
      part.region = value.region ∧ part.device = value.device ∧
      part.address = value.address + offset ∧ part.length = length

theorem dmaAt_erfuellbar : DmaAtErfuellbarAussage := by
  refine ⟨⟨0, dmaExampleDevice, 0, 4096⟩, ⟨0, dmaExampleDevice, 1024, 512⟩, 1024, 512,
    dmaExampleOutsideName, ?_, rfl, rfl, rfl, rfl⟩
  unfold DmaValue.at
  rw [if_pos]
  · change 0 < (512 : Nat) ∧ 1024 + 512 ≤ 4096
    omega

def DmaAtElseErfuellbarAussage : Prop :=
  ∃ (value : DmaValue) (offset length : Nat) (handler : Identifier),
    value.at offset length handler = .outside handler

theorem dmaAtElse_erfuellbar : DmaAtElseErfuellbarAussage := by
  refine ⟨⟨0, dmaExampleDevice, 0, 4096⟩, 4000, 200, dmaExampleOutsideName, ?_⟩
  unfold DmaValue.at
  rw [if_neg]
  · change ¬ (0 < (200 : Nat) ∧ 4000 + 200 ≤ 4096)
    omega

def DmaAtAussage : Prop :=
  LendYieldAussage ∧ DmaAtMeaningAussage ∧ DmaAtErfuellbarAussage ∧ DmaAtElseErfuellbarAussage

theorem dmaAt_aussage : DmaAtAussage :=
  ⟨lend_yields_dmaValue, dmaAt_meaning, dmaAt_erfuellbar, dmaAtElse_erfuellbar⟩

def DmaAddrWriteAussage : Prop :=
  (∀ (scope : DmaAddrScope) field number,
      elaborateDmaWrite scope (.write field (.number number)) = none) ∧
  (∀ (scope : DmaAddrScope) field name decl value,
      elaborateDmaWrite scope (.write field (.value name)) = some (decl, value) →
        scope.field field = some decl ∧ scope.value name = some value ∧
          value.device = decl.device ∧ decl.row.dmaAddr = some decl.lengthField.offset ∧
          DmaAddrWrite.values value = (value.address, value.length)) ∧
  ∀ (decl : DmaAddrField) loans value,
    DmaAddrWrite decl loans value →
      ∃ session, loans.sessions decl.device = some session ∧ session.revocation = .live ∧
        session.region.handle.objekt = value.region ∧
        session.region.extent.von ≤ value.address ∧
        value.address + value.length ≤ session.region.extent.bis

theorem dmaAddr_write_only_dma : DmaAddrWriteAussage := by
  refine ⟨?_, ?_, ?_⟩
  · intro scope field number
    rfl
  · intro scope field name decl value elaborated
    cases hfield : scope.field field with
    | none =>
      simp only [elaborateDmaWrite, hfield, Option.bind_eq_bind, Option.bind_none,
        reduceCtorEq] at elaborated
    | some fieldDecl =>
      cases hvalue : scope.value name with
      | none =>
        simp only [elaborateDmaWrite, hfield, hvalue, Option.bind_eq_bind, Option.bind_none,
          Option.bind_some, reduceCtorEq] at elaborated
      | some dmaValue =>
        simp only [elaborateDmaWrite, hfield, hvalue, Option.bind_eq_bind, Option.bind_none,
          Option.bind_some, Option.pure_def] at elaborated
        split at elaborated
        · rename_i same
          have pairEq : (fieldDecl, dmaValue) = (decl, value) := Option.some.inj elaborated
          have declEq : fieldDecl = decl := congrArg Prod.fst pairEq
          have valueEq : dmaValue = value := congrArg Prod.snd pairEq
          subst decl
          subst value
          exact ⟨rfl, rfl, same, fieldDecl.named, rfl⟩
        · cases elaborated
  · intro decl loans value written
    rcases written.1 with ⟨session, found, live, regionEq, positive, lower, upper⟩
    have matched : loans.sessions decl.device = some session := by
      simpa only [written.2] using found
    exact ⟨session, matched, live, regionEq, lower, upper⟩

private def dmaExampleAddressRow : Register :=
  ⟨0x28, 8, false, true, false, some 0x30⟩

private def dmaExampleLengthRow : Register :=
  ⟨0x30, 4, false, true, false, none⟩

private def dmaExampleField : DmaAddrField :=
  ⟨dmaExampleDevice, dmaExampleAddressRow, dmaExampleLengthRow, rfl, rfl, rfl⟩

private def dmaExampleLoans : LoanState :=
  ⟨Zustand.start (fun _ => {}) (fun _ => .ruht)
      (fun _ => ⟨none, .nutzer, (), fun _ => false, 0, false, []⟩)
      ⟨fun _ => false, fun _ => 0⟩ (fun _ => 0) (.leer (fun _ => 0)),
    fun _ => none, dmaExampleSessions, []⟩

def DmaAddrErfuellbarAussage : Prop :=
  ∃ (decl : DmaAddrField) (scope : DmaAddrScope) (field : RegisterName) (name : Identifier)
      (loans : LoanState) (value : DmaValue),
    scope.field field = some decl ∧ scope.value name = some value ∧
      elaborateDmaWrite scope (.write field (.value name)) = some (decl, value) ∧
      DmaAddrWrite decl loans value

theorem dmaAddr_erfuellbar : DmaAddrErfuellbarAussage := by
  let scope : DmaAddrScope :=
    { field := fun _ => some dmaExampleField, value := fun _ => some dmaExampleValue }
  refine ⟨dmaExampleField, scope, ⟨dmaExampleName, dmaExampleFieldName⟩, dmaExampleName,
    dmaExampleLoans, dmaExampleValue, rfl, rfl, ?_, ?_⟩
  · rfl
  · refine ⟨?_, rfl⟩
    simpa only [dmaExampleLoans] using dmaExampleValid

def DmaValueAussage : Prop := DmaAtAussage ∧ DmaAddrWriteAussage ∧ DmaAddrErfuellbarAussage

theorem dmaValue_aussage : DmaValueAussage :=
  ⟨dmaAt_aussage, dmaAddr_write_only_dma, dmaAddr_erfuellbar⟩

end Gabbro.Core.Ast.LowLevel.Device
