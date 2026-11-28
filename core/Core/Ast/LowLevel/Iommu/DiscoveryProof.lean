module

public import Core.Ast.LowLevel.Iommu.DiscoveryObligations

public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

theorem ioGroupOfMeaning : IoGroupOfMeaningAussage :=
  fun _ _ _ _ _ _ => MemFrame.discoverIoGroup_exact

theorem ioGroupAuthority : IoGroupAuthorityAussage := by
  intro k discovery device group granted
  unfold IommuLoad.grantedGroup at granted
  cases found : discovery.load.topology.groupOf device with
  | none =>
    rw [found] at granted
    cases granted
  | some identified =>
    simp only [found, Option.filter] at granted
    split at granted
    · rename_i every
      cases Option.some.inj granted
      have represented : group ∈ discovery.load.topology.groups := List.mem_of_find?_eq_some found
      have belongs : device ∈ group.devices := decide_eq_true_eq.mp
        (List.find?_some (p := fun candidate : IommuGroup => decide (device ∈ candidate.devices)) found)
      have allowed : ∀ member ∈ group.devices, member ∈ discovery.load.devices :=
        fun member present => decide_eq_true_eq.mp (List.all_eq_true.mp every member present)
      have memberFacts := (discovery.covered.2.2 group represented).2.2.2.2.2.2
      exact ⟨represented, belongs, allowed, fun member mem => (memberFacts member mem).2.1,
        fun member mem => (memberFacts member mem).2.2.1⟩
    · cases granted

theorem ioGroupContinuation : IoGroupContinuationAussage := by
  intro target s c device handler next load found evaluated
  obtain ⟨_, actual, _, lookup, _, _, forward, rfl⟩ :=
    (ioGroupOfMeaning target s c device handler next).mp evaluated
  cases Option.some.inj (found.symm.trans lookup)
  cases selected : load.grantedGroup device with
  | none =>
    simp only [selected, MemInstruction.interior, MemFrame.reportIoGroup, MemFrame.advance,
      MemFrame.ioContinuation, Function.update_self, Nat.max_eq_right (Nat.succ_le_of_lt forward), and_self]
  | some group =>
    simp only [selected, MemInstruction.interior, MemFrame.reportIoGroup, MemFrame.advance,
      MemFrame.ioContinuation, Function.update_self, true_and]
    split
    · assumption
    · exact List.Mem.head _

theorem ioGroupLoader : IoGroupLoaderAussage := by
  intro k code discovery start s E reachable
  induction reachable with
  | start => rfl
  | @schritt previous _ c w plans _ step prior =>
    obtain ⟨op, _, frame, _, _, rfl⟩ := step
    have updateKeeps (owner : Kontext) (replacement : MemFrame)
        (keeps : replacement.ioLoad = (previous.lokal owner).ioLoad) :
        (Function.update previous.lokal owner replacement entryContext).ioLoad =
          (previous.lokal entryContext).ioLoad := by
      by_cases same : entryContext = owner
      · rw [same, Function.update_self]
        exact keeps
      · rw [Function.update_of_ne same]
    have kept : ((op.interior frame c previous).lokal entryContext).ioLoad =
        (previous.lokal entryContext).ioLoad := by
      cases op <;> exact updateKeeps _ _ rfl
    exact kept.trans prior

theorem ioGroupOfOrigin : IoGroupOfOriginAussage := by
  intro form k scope tree device handler checked
  cases tree
  case ioGroupOf name failure =>
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at checked
    obtain ⟨object, resolved, pc, continuation, equal⟩ := checked
    cases equal
    exact ⟨name, failure, HEq.rfl, resolved, continuation⟩
  case mapSpace space address frames rights kind =>
    cases kind <;> simp only [elaborateMemIn, elaborateMemAt] at checked
    all_goals first
      | (split at checked <;> simp only [elaborateMem, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false,
          exists_false] at checked)
      | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, reduceCtorEq, and_false, exists_false, ite_eq_right_iff] at checked
  all_goals
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem, Option.map_eq_some_iff,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at checked
  case vmNew =>
    split at checked
    · simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at checked
    · cases checked

end Gabbro.Core.Ast.LowLevel
