module

public import Core.Ast.LowLevel.Iommu.AttachmentObligations

public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog

theorem attachIoGroupMeaning : AttachIoGroupMeaningAussage :=
  fun _ _ _ _ _ _ _ => MemFrame.attachIoGroup_exact

theorem attachIoGroupRouting : AttachIoGroupRoutingAussage := by
  intro frame groupId domain ats next evaluated
  obtain ⟨k, load, root, group, catalogue, grants, reserved, located, ready, rfl⟩ :=
    MemFrame.attachIoGroup_exact.mp evaluated
  let binding : IoAttachment := ⟨group, domain, ats, unassignedVmOwner⟩
  have identified : group.id = groupId := beq_iff_eq.mp
    (List.find?_some (p := fun candidate : IommuGroup => candidate.id == groupId) located)
  refine ⟨group, identified, ready.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro requester member
    simp only [MemFrame.ioRoute, MemFrame.bindIoGroup, List.find?_cons,
      decide_eq_true member]
  · intro requester outside
    simp only [MemFrame.ioRoute, MemFrame.bindIoGroup, List.find?_cons,
      decide_eq_false outside, Bool.false_eq_true, ite_false]
  · intro prior present
    have permitted := List.all_eq_true.mp ready.2.2.2.2 prior present
    simp only [IoAttachment.disjoint, Bool.and_eq_true, bne_iff_ne] at permitted
    refine ⟨permitted.1.1, permitted.1.2, ?_⟩
    intro requester member other existing
    exact bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp permitted.2 requester member) other existing)
  · intro otherGroup otherDomain otherAts shared
    cases tried : (frame.bindIoGroup binding).attachIoGroup otherGroup otherDomain otherAts with
    | none => rfl
    | some updated =>
      obtain ⟨_, _, _, candidate, _, _, _, found, again, _⟩ := MemFrame.attachIoGroup_exact.mp tried
      have disjoint := List.all_eq_true.mp again.2.2.2.2 binding (List.Mem.head _)
      simp only [IoAttachment.disjoint, Bool.and_eq_true, bne_iff_ne] at disjoint
      have candidateId : candidate.id = otherGroup := beq_iff_eq.mp
        (List.find?_some (p := fun descriptor : IommuGroup => descriptor.id == otherGroup) found)
      rcases shared with sameId | sameDomain
      · exact (disjoint.1.1 (candidateId.trans (sameId.trans identified.symm))).elim
      · exact (disjoint.1.2 sameDomain).elim

theorem attachIoGroupOrigin : AttachIoGroupOriginAussage := by
  intro form k scope tree groupId domain ats checked
  cases tree
  case attachIoGroup name space policy =>
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at checked
    obtain ⟨foundGroup, group, foundSpace, root, equal⟩ := checked
    cases equal
    exact ⟨name, space, policy, HEq.rfl, group, root, rfl⟩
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
