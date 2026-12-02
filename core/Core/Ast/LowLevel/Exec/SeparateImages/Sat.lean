module

public import Core.Ast.LowLevel.Exec.SeparateImages.ProofsRuns

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SeparateImages

open Gabbro.Core.Text
open Gabbro.Core.Ast.LowLevel.ModuleLoad
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Ast.LowLevel.AccelRender
open Gabbro.Core.Katalog

def sepIfaceName : Identifier :=
  keywordName 'i' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepAppName : Identifier :=
  keywordName 'a' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepKernelsName : Identifier :=
  keywordName 'k' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepStorageName : Identifier :=
  keywordName 't' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepEntryName : Identifier :=
  keywordName 'm' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepShadeName : Identifier :=
  keywordName 'h' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepSubmitName : Identifier :=
  keywordName 'u' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepCompleteName : Identifier :=
  keywordName 'c' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepDestName : Identifier :=
  keywordName 'd' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepBytesName : Identifier :=
  keywordName 'b' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepCoresName : Identifier :=
  keywordName 'r' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def sepSpaceName : Identifier :=
  keywordName 'g' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

def sepShadeSig : SepSignature := ⟨1, 100, 3, 1, 64, 8⟩
def sepSubmitSig : SepSignature := ⟨2, 50, 1, 0, 0, 0⟩
def sepCompleteSig : SepSignature := ⟨2, 60, 1, 0, 0, 0⟩
def sepEntrySig : SepSignature := ⟨0, 10, 0, 0, 0, 0⟩
def sepOtherSig : SepSignature := ⟨9, 9, 9, 9, 9, 9⟩

def sepRenderIface : SepInterface :=
  ⟨sepIfaceName, [⟨sepShadeName, .kernel, sepShadeSig⟩]⟩

def sepBlockIface : SepInterface :=
  ⟨keywordName 'j' [] (by decide) (fun _ h => (List.not_mem_nil h).elim),
    [⟨sepSubmitName, .func, sepSubmitSig⟩,
    ⟨sepCompleteName, .func, sepCompleteSig⟩]⟩

def sepRegion : CodeRegion := ⟨4096, 64⟩

def sepKernelsImage : SepImage :=
  ⟨sepKernelsName, .accel, [.rdna, .xe], some sepIfaceName,
    [⟨sepShadeName, .kernel, sepShadeSig⟩], [(sepShadeName, sepRegion)], [16]⟩

def sepAppImage : SepImage :=
  ⟨sepAppName, .elf, [], none, [⟨sepEntryName, .entry, sepEntrySig⟩],
    [(sepEntryName, sepRegion)], []⟩

def sepStorageImage : SepImage :=
  ⟨sepStorageName, .modul, [], some sepBlockIface.name,
    [⟨sepSubmitName, .func, sepSubmitSig⟩, ⟨sepCompleteName, .func, sepCompleteSig⟩],
    [], []⟩

def sepProgram : SepProgram :=
  ⟨[sepRenderIface, sepBlockIface], [sepAppImage, sepKernelsImage, sepStorageImage],
    [(sepEntryName, sepAppName), (sepShadeName, sepKernelsName),
      (sepSubmitName, sepStorageName), (sepCompleteName, sepStorageName)],
    sepAppName⟩

def sepModuleImage : ModuleImage :=
  ⟨[7], sepIfaceName, [], [sepShadeName]⟩

def sepProvided : List (RenderFamily × Identifier) := [(.rdna, sepIfaceName)]

def sepEmptyExec : ExecutableState := ⟨[], [], []⟩

/-- The accepted program: every item in exactly one image, every accelerator family documented
    with its matrix formats, every interface implemented with exact signatures, and a genuine
    family-selected load into the device space. -/
theorem sepProgram_accepted : assignOk sepProgram = true := by decide

theorem sepKernels_families : familiesOk sepKernelsImage = true := by decide

theorem sepKernels_implements : implementsOk sepKernelsImage sepRenderIface = true := by
  decide

theorem sepStorage_implements : implementsOk sepStorageImage sepBlockIface = true := by
  decide

theorem sepLoad_accepted :
    loadForOk sepEmptyExec x86PublicationRow sepProvided .ioVirtual sepRegion
      sepModuleImage sepIfaceName .rdna = true := by
  decide

/-- Rule 1 refused: one item in two images, and a direct call across images without the
    interface. -/
theorem sepRule1_erfuellbar : SepRule1ErfuellbarAussage := by
  let imgA : SepImage := ⟨sepAppName, .elf, [], none,
    [⟨sepEntryName, .entry, sepEntrySig⟩], [], []⟩
  let imgB : SepImage := ⟨sepKernelsName, .elf, [], none,
    [⟨sepEntryName, .entry, sepEntrySig⟩, ⟨sepShadeName, .kernel, sepShadeSig⟩], [], []⟩
  let prog : SepProgram := ⟨[], [imgA, imgB],
    [(sepEntryName, sepAppName), (sepEntryName, sepKernelsName),
      (sepShadeName, sepKernelsName)], sepAppName⟩
  refine ⟨prog, sepEntryName, sepShadeName, by decide, by decide⟩

/-- Rule 2 refused: a member with a deviating signature. -/
theorem sepRule2_erfuellbar : SepRule2ErfuellbarAussage := by
  let bad : SepImage := ⟨sepKernelsName, .accel, [.rdna], some sepIfaceName,
    [⟨sepShadeName, .kernel, sepOtherSig⟩], [], []⟩
  exact ⟨bad, sepRenderIface, ⟨sepShadeName, .kernel, sepShadeSig⟩,
    List.mem_cons_self, by decide⟩

/-- Rule 3 refused: a family without a target-table row, and an image with an unsupported
    matrix format. -/
theorem sepRule3_erfuellbar : SepRule3ErfuellbarAussage := by
  refine ⟨⟨⟨sepKernelsName, .accel, [.vendor], some sepIfaceName,
    [⟨sepShadeName, .kernel, sepShadeSig⟩], [], []⟩, rfl, rfl, by decide⟩, ?_⟩
  refine ⟨⟨sepKernelsName, .accel, [.rdna], some sepIfaceName,
    [⟨sepShadeName, .kernel, sepShadeSig⟩], [], [8]⟩, rfl, ?_, by decide⟩
  exact ⟨8, List.mem_cons_self, rfl⟩

/-- Rule 4 refused: a load for a family that does not provide the declared interface, and a
    load with a writable alias still open. -/
theorem sepRule4_erfuellbar : SepRule4ErfuellbarAussage := by
  refine ⟨?_, ?_⟩
  · exact ⟨sepEmptyExec, x86PublicationRow, sepProvided, sepRegion, sepModuleImage,
      sepIfaceName, by decide, by decide⟩
  · refine ⟨⟨[⟨.cpuMapping, .physical, sepRegion⟩], [], []⟩, x86PublicationRow,
      sepProvided, sepRegion, sepModuleImage, sepIfaceName,
      ⟨.cpuMapping, .physical, sepRegion⟩, by decide, by decide⟩

/-- Rule 5 refused: a mismatched code and argument signature, and a retired code slot. -/
theorem sepRule5_erfuellbar : SepRule5ErfuellbarAussage := by
  let sigA := sepShadeSig
  let sigB := sepOtherSig
  let dispatch : AccelDispatchState :=
    ⟨0, [0], 2, [⟨0, 2⟩], [⟨0, 2⟩], [], [], 0, false, 0, 0, false⟩
  let slot : SepSlot := ⟨0, none, sepRegion, 0, sigA⟩
  refine ⟨⟨dispatch, [slot], [(0, sigB)], sepEmptyExec, [], 0, 0, 0, slot, sigB,
    ⟨0, 2⟩, ⟨0, 2⟩, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩, ?_⟩
  · let slotRetired : SepSlot := ⟨0, some 7, sepRegion, 0, sigA⟩
    exact ⟨dispatch, [slotRetired], [(0, sigA)], sepEmptyExec, [7], 0, 0, 0, slotRetired,
      rfl, rfl, List.mem_cons_self, by decide⟩

/-- Rule 6 refused: retirement with an outstanding dispatch, and retirement with a handle
    still out. -/
/-- A machine with a handle still out: retirement stays on `else busy`. -/
def sepBusyMachine : SepMachine :=
  ⟨⟨[], [⟨1, sepShadeName, 0⟩], [], [], 1⟩, default, ⟨[], [], []⟩,
    [], [], [], [], [], []⟩

theorem sepRule6_erfuellbar : SepRule6ErfuellbarAussage := by
  refine ⟨⟨sepInitial, 5, by decide⟩, sepBusyMachine, 0, by decide⟩

end Gabbro.Core.Ast.LowLevel.SeparateImages
