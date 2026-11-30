module

public import Core.Ast.Aggregate.Carrier.DevicePart.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.DevicePart

open Gabbro.Core.Text Katalog

theorem devicePart_print : DevicePartPrintAussage := by
  intro form tree
  exact devicePart_production_print tree

theorem devicePart_sound : DevicePartSoundAussage := by
  intro form tree scope
  cases tree with
  | copy source destination =>
      cases hs : scope.part source with
      | none => simp only [resolveDevicePart, hs, Option.bind_none]
      | some i =>
          cases hd : scope.part destination with
          | none => simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_none]
          | some j =>
              simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_some,
                DevicePartDuty.correct, true_and, and_self]
  | reg name address =>
      cases hs : scope.part name with
      | none => simp only [resolveDevicePart, hs, Option.bind_none]
      | some i =>
          cases hd : scope.part address with
          | none => simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_none]
          | some j =>
              simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_some,
                DevicePartDuty.correct, true_and, and_self]
  | bank name base =>
      cases hs : scope.part name with
      | none => simp only [resolveDevicePart, hs, Option.bind_none]
      | some i =>
          cases hd : scope.part base with
          | none => simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_none]
          | some j =>
              simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_some,
                DevicePartDuty.correct, true_and, and_self]
  | trans name target =>
      cases hs : scope.part name with
      | none => simp only [resolveDevicePart, hs, Option.bind_none]
      | some i =>
          cases hd : scope.part target with
          | none => simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_none]
          | some j =>
              simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_some,
                DevicePartDuty.correct, true_and, and_self]
  | walk name descriptor =>
      cases hs : scope.part name with
      | none => simp only [resolveDevicePart, hs, Option.bind_none]
      | some i =>
          cases hd : scope.part descriptor with
          | none => simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_none]
          | some j =>
              simp only [resolveDevicePart, hs, Option.bind_some, hd, Option.map_some,
                DevicePartDuty.correct, true_and, and_self]

private def sampleName : Identifier :=
  ⟨['x'], 'x', [], rfl, Or.inl (Or.inl (by decide)),
    fun _ member => (List.not_mem_nil member).elim⟩

private def sampleScope : DevicePartScope :=
  { parts := [sampleName.val] }

private theorem sample_part : sampleScope.part sampleName = some 0 := by
  simp only [DevicePartScope.part, sampleScope, List.idxOf?_cons, beq_self_eq_true, if_true]

theorem devicePart_erfuellbar : DevicePartErfuellbarAussage := by
  intro form
  cases form with
  | copy =>
      refine ⟨.copy sampleName sampleName, sampleScope, .copy 0 0, ?_, ?_⟩
      · simp only [DevicePartDuty.correct, sample_part, true_and, and_self]
      · simp only [resolveDevicePart, sample_part, Option.bind_some, Option.map_some]
  | reg =>
      refine ⟨.reg sampleName sampleName, sampleScope, .reg 0 0, ?_, ?_⟩
      · simp only [DevicePartDuty.correct, sample_part, true_and, and_self]
      · simp only [resolveDevicePart, sample_part, Option.bind_some, Option.map_some]
  | bank =>
      refine ⟨.bank sampleName sampleName, sampleScope, .bank 0 0, ?_, ?_⟩
      · simp only [DevicePartDuty.correct, sample_part, true_and, and_self]
      · simp only [resolveDevicePart, sample_part, Option.bind_some, Option.map_some]
  | trans =>
      refine ⟨.trans sampleName sampleName, sampleScope, .trans 0 0, ?_, ?_⟩
      · simp only [DevicePartDuty.correct, sample_part, true_and, and_self]
      · simp only [resolveDevicePart, sample_part, Option.bind_some, Option.map_some]
  | walk =>
      refine ⟨.walk sampleName sampleName, sampleScope, .walk 0 0, ?_, ?_⟩
      · simp only [DevicePartDuty.correct, sample_part, true_and, and_self]
      · simp only [resolveDevicePart, sample_part, Option.bind_some, Option.map_some]

end Gabbro.Core.Ast.DevicePart
