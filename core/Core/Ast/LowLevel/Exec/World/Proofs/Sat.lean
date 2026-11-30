module

public import Core.Ast.LowLevel.Exec.World.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

private def wid (c : Char) (h : isNameStart c) : Identifier :=
  ⟨[c], ⟨c, [], rfl, h, by intro a ha; cases ha⟩⟩

private def wStart (c : Char) (lo : 'a' ≤ c) (hi : c ≤ 'z') : isNameStart c := by
  unfold isNameStart isLetter
  left
  left
  exact ⟨lo, hi⟩

private def idA : Identifier := wid 'a' (wStart 'a' (by decide) (by decide))
private def idB : Identifier := wid 'b' (wStart 'b' (by decide) (by decide))
private def idC : Identifier := wid 'c' (wStart 'c' (by decide) (by decide))

theorem monitorState_satisfiable : ∃ tree : WorldTree .monitorState, ∃ s : WorldState,
    (worldEvaluate tree s).isSome = true := by
  refine ⟨.monitorState idA .secure 64, {}, ?_⟩
  simp [worldEvaluate]

theorem monitorCall_satisfiable : ∃ tree : WorldTree .monitorCall, ∃ s : WorldState,
    (worldEvaluate tree s).isSome = true := by
  refine ⟨.monitorCall idA idB .secure idC,
    { entry := some (idA, .secure), declarations := [(idA, .secure)] }, ?_⟩
  simp [worldEvaluate, WorldState.hasEntry, WorldState.hasState]

theorem returnToWorld_satisfiable : ∃ tree : WorldTree .returnToWorld, ∃ s : WorldState,
    (worldEvaluate tree s).isSome = true := by
  refine ⟨.returnToWorld .normal idA [idB] idC,
    { inMonitor := true, declarations := [(idB, .normal)] }, ?_⟩
  simp [worldEvaluate, WorldState.hasState]

theorem resumeWorld_satisfiable : ∃ tree : WorldTree .resumeWorld, ∃ s : WorldState,
    (worldEvaluate tree s).isSome = true := by
  refine ⟨.resumeWorld .normal idA idC,
    { inMonitor := true, saved := some ⟨0, idA⟩ }, ?_⟩
  simp [worldEvaluate]

theorem protectPhysical_satisfiable : ∃ tree : WorldTree .protectPhysical, ∃ s : WorldState,
    (worldEvaluate tree s).isSome = true := by
  refine ⟨.protectPhysical idA .secure idC,
    { regions := [(idA, .secure, ⟨0, 10⟩)] }, ?_⟩
  simp [worldEvaluate, WorldState.protectAdmitted, WorldState.regionBinding,
    WorldState.spansClear]

theorem provideEnvironment_satisfiable : ∃ tree : WorldTree .provideEnvironment, ∃ s : WorldState,
    (worldEvaluate tree s).isSome = true := by
  refine ⟨.provideEnvironment idA idB idC idC, { contracts := [idC] }, ?_⟩
  simp [worldEvaluate, WorldState.contractProved]

theorem worldSatisfiable : WorldSatisfiableAussage := by
  intro form
  cases form
  · exact monitorState_satisfiable
  · exact monitorCall_satisfiable
  · exact returnToWorld_satisfiable
  · exact resumeWorld_satisfiable
  · exact protectPhysical_satisfiable
  · exact provideEnvironment_satisfiable

end Gabbro.Core.Ast.LowLevel
