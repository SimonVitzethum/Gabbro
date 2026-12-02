module

public import Core.Ast.LowLevel.Exec.ModuleLoad.SeparateImages.Sat
public import Core.Ast.LowLevel.Exec.ModuleLoad.SeparateImages.ProofsPreserve

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SeparateImages

open Gabbro.Core.Text
open Gabbro.Core.Ast.LowLevel.ModuleLoad
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Ast.LowLevel.AccelRender
open Gabbro.Core.Katalog

/-- The armed dispatch frame of the run witness: one device, one kernel code value and one
    argument record of the same kernel under the row's layout, with the fence reached and budget
    left. -/
def sepWitnessDispatch : AccelDispatchState :=
  ⟨0, [0], 2, [⟨0, 2⟩], [⟨0, 2⟩], [], [], 5, true, 1, 0, false⟩

def sepWitnessSlot : SepSlot := ⟨0, some 0, sepRegion, 0, sepShadeSig⟩

def sepWitnessMachine : SepMachine :=
  ⟨⟨[], [], [], [], 0⟩, sepWitnessDispatch, sepEmptyExec, [], [(0, sepShadeSig)],
    [], [], [], []⟩

def sepWitnessLoad : SepStep :=
  .load 0 sepRegion sepModuleImage sepIfaceName .rdna .ioVirtual sepProvided
    x86PublicationRow sepCoresName sepWitnessSlot

def sepWitnessSteps : List SepStep :=
  [sepWitnessLoad, .dispatch 0 0 0 3, .fenceDone 0, .release 0, .beginGrace 0 1,
    .quiesce 0 0, .unload 0]

/-- The machine after the genuine load: the module is published executable with its handle out,
    the code slot is resolved and no writable alias is left. -/
def sepWitnessLoadedModule : LoadedModule :=
  ⟨0, sepModuleImage, ⟨sepRegion, true, true⟩, [⟨1, sepShadeName, 0⟩]⟩

def sepWitnessAfterLoad : SepMachine :=
  ⟨⟨[sepWitnessLoadedModule], [⟨1, sepShadeName, 0⟩], [], [], 2⟩, sepWitnessDispatch,
    ⟨[], [⟨sepRegion, true, true⟩], []⟩, [sepWitnessSlot], [(0, sepShadeSig)],
    [(0, sepRegion, sepModuleImage)], [], [], []⟩

/-- The machine after the admitted dispatch: the packet is submitted and its fence recorded. -/
def sepWitnessEntry : DispatchEntry := ⟨0, ⟨0, 2⟩, ⟨0, 2⟩, 3⟩

def sepWitnessDispatched : AccelDispatchState :=
  ⟨1, [0], 2, [⟨0, 2⟩], [⟨0, 2⟩], [sepWitnessEntry], [], 5, true, 1, 0, false⟩

def sepWitnessAfterDispatch : SepMachine :=
  ⟨⟨[sepWitnessLoadedModule], [⟨1, sepShadeName, 0⟩], [], [], 2⟩, sepWitnessDispatched,
    ⟨[], [⟨sepRegion, true, true⟩], []⟩, [sepWitnessSlot], [(0, sepShadeSig)],
    [(0, sepRegion, sepModuleImage)], [⟨0, 0, 3⟩], [], []⟩

/-- The machine after fence completion: the outstanding dispatch is retired. -/
def sepWitnessCompleted : AccelDispatchState :=
  ⟨2, [0], 2, [⟨0, 2⟩], [⟨0, 2⟩], [], [sepWitnessEntry], 5, true, 1, 0, false⟩

def sepWitnessAfterFence : SepMachine :=
  ⟨⟨[sepWitnessLoadedModule], [⟨1, sepShadeName, 0⟩], [], [], 2⟩, sepWitnessCompleted,
    ⟨[], [⟨sepRegion, true, true⟩], []⟩, [sepWitnessSlot], [(0, sepShadeSig)],
    [(0, sepRegion, sepModuleImage)], [], [], []⟩

/-- The machine after handle return, grace and unload: old code is gone and retired. -/
def sepWitnessAfterRelease : SepMachine :=
  ⟨⟨[sepWitnessLoadedModule], [], [], [], 2⟩, sepWitnessCompleted,
    ⟨[], [⟨sepRegion, true, true⟩], []⟩, [sepWitnessSlot], [(0, sepShadeSig)],
    [(0, sepRegion, sepModuleImage)], [], [], []⟩

def sepWitnessAfterGrace : SepMachine :=
  ⟨⟨[sepWitnessLoadedModule], [], [⟨0, 1, [0]⟩], [], 2⟩, sepWitnessCompleted,
    ⟨[], [⟨sepRegion, true, true⟩], []⟩, [sepWitnessSlot], [(0, sepShadeSig)],
    [(0, sepRegion, sepModuleImage)], [], [], []⟩

def sepWitnessFinal : SepMachine :=
  ⟨⟨[], [], [], [⟨sepRegion, true⟩], 2⟩, sepWitnessCompleted,
    ⟨[], [⟨sepRegion, true, true⟩], []⟩, [], [(0, sepShadeSig)],
    [], [], [0], [sepRegion]⟩

theorem sepWitness_load :
    sepStep sepWitnessMachine sepWitnessLoad = some (sepWitnessAfterLoad, .loaded) := by
  rfl

theorem sepWitness_dispatch :
    sepStep sepWitnessAfterLoad (.dispatch 0 0 0 3) =
      some (sepWitnessAfterDispatch, .dispatched) := by
  rfl

theorem sepWitness_fence :
    sepStep sepWitnessAfterDispatch (.fenceDone 0) =
      some (sepWitnessAfterFence, .fenceAdvanced) := by
  rfl

theorem sepWitness_release :
    sepStep sepWitnessAfterFence (.release 0) =
      some (sepWitnessAfterRelease, .released) := by
  rfl

theorem sepWitness_grace :
    sepStep sepWitnessAfterRelease (.beginGrace 0 1) =
      some (⟨⟨[sepWitnessLoadedModule], [], [⟨0, 1, []⟩], [], 2⟩, sepWitnessCompleted,
        ⟨[], [⟨sepRegion, true, true⟩], []⟩, [sepWitnessSlot], [(0, sepShadeSig)],
        [(0, sepRegion, sepModuleImage)], [], [], []⟩, .graceBegan) := by
  rfl

theorem sepWitness_quiesce :
    sepStep ⟨⟨[sepWitnessLoadedModule], [], [⟨0, 1, []⟩], [], 2⟩, sepWitnessCompleted,
      ⟨[], [⟨sepRegion, true, true⟩], []⟩, [sepWitnessSlot], [(0, sepShadeSig)],
      [(0, sepRegion, sepModuleImage)], [], [], []⟩ (.quiesce 0 0) =
      some (sepWitnessAfterGrace, .quiesced) := by
  rfl

theorem sepWitness_unload :
    sepStep sepWitnessAfterGrace (.unload 0) = some (sepWitnessFinal, .unloaded) := by
  rfl

theorem sepWitness_run :
    runSteps sepWitnessMachine sepWitnessSteps = some sepWitnessFinal := by
  simp only [sepWitnessSteps, runSteps, sepWitness_load, sepWitness_dispatch,
    sepWitness_fence, sepWitness_release, sepWitness_grace, sepWitness_quiesce,
    sepWitness_unload]

theorem sepWitness_genuine : GenuineTrace sepWitnessSteps := by
  intro step hmem
  simp only [sepWitnessSteps, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [sepWitnessLoad, GenuineStep]
    exact ⟨rfl, rfl, rfl, rfl, True.intro⟩
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

theorem sepWitness_checks : machineChecks sepWitnessFinal := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h
    cases (List.not_mem_nil h)
  · intro s h
    cases (List.not_mem_nil h)
  · intro a h s hs
    cases (List.not_mem_nil hs)
  · intro a b c h
    cases (List.not_mem_nil h)

theorem sepInitial_checks : machineChecks sepInitial := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h
    cases (List.not_mem_nil h)
  · intro s h
    cases (List.not_mem_nil h)
  · intro a h s hs
    cases (List.not_mem_nil hs)
  · intro a b c h
    cases (List.not_mem_nil h)

theorem sepLinkCompose : SepLinkComposeAussage := by
  intro m steps m' hchecks hgen hrun
  induction steps generalizing m with
  | nil =>
    simp only [runSteps] at hrun
    cases hrun
    exact hchecks
  | cons step rest ih =>
    simp only [runSteps] at hrun
    cases hmid : sepStep m step with
    | none =>
      simp only [hmid] at hrun
      cases hrun
    | some pair =>
      obtain ⟨mid, out⟩ := pair
      simp only [hmid] at hrun
      exact ih mid (sepStep_preserves_checks m step mid out hchecks hmid)
        (fun s hs => hgen s (List.mem_cons_of_mem step hs)) hrun

theorem sepNoWritableDispatch : SepNoWritableDispatchAussage := by
  intro m device code args fence m' out slot hstep hout hslot
  exact sepStep_dispatch_clean m device code args fence m' out slot hstep hout hslot

theorem sepNoDispatchAfterUnload : SepNoDispatchAfterUnloadAussage := by
  refine ⟨?_, ?_⟩
  · intro m mod m' out hstep hout code slot hslot
    exact sepStep_unload_removes m mod m' out code slot hstep hout hslot
  · intro m device code args fence m' out slot mod hstep hslot horig hmem
    exact sepStep_dispatch_refused_retired m device code args fence m' out slot mod
      hstep hslot horig hmem

theorem sepSatisfiable : SepSatisfiableAussage := by
  refine ⟨sepProgram, sepKernelsImage, sepRenderIface, sepProgram_accepted,
    sepKernels_families, sepKernels_implements, ?_, ?_⟩
  · exact ⟨sepEmptyExec, x86PublicationRow, sepProvided, sepRegion, sepModuleImage,
      sepIfaceName, .rdna, sepLoad_accepted⟩
  · refine ⟨sepWitnessMachine, sepWitnessSteps, sepWitnessFinal, sepWitness_genuine,
      sepWitness_run, sepWitness_checks⟩

theorem sepRuns_erfuellbar : SepRunsErfuellbarAussage := by
  have hmemLoad : sepWitnessLoad ∈ sepWitnessSteps :=
    List.mem_cons_self
  have hmemDispatch : (SepStep.dispatch 0 0 0 3) ∈ sepWitnessSteps :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hmemUnload : (SepStep.unload 0) ∈ sepWitnessSteps :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))))
  refine ⟨⟨sepWitnessMachine, sepWitnessSteps, sepWitnessFinal, sepWitness_genuine,
    sepWitness_run, sepWitness_checks, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨sepWitnessLoad, hmemLoad, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨.dispatch 0 0 0 3, hmemDispatch, _, _, _, _, rfl⟩
  · exact ⟨.unload 0, hmemUnload, _, rfl⟩
  · exact ⟨sepInitial, 0, sepInitial, .busy, rfl, rfl⟩

end Gabbro.Core.Ast.LowLevel.SeparateImages
