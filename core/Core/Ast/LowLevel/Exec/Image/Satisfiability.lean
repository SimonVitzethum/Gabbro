module

public import Core.Ast.LowLevel.Exec.Image.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Gabbro.Core.Katalog Gabbro.Core.Ast.LowLevel.ModuleLoad

def imageSampleName : Identifier :=
  keywordName 'i' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def imageSampleEntryName : Identifier :=
  keywordName 'e' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def imageSampleItem : Identifier :=
  keywordName 'p' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def imageSampleCores : Identifier :=
  keywordName 'a' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def imageSampleOther : Identifier :=
  keywordName 'o' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

def imageSampleEntry : ImageEntry := ⟨imageSampleEntryName, 256, some 4096⟩
def imageSamplePlacement : Placement := ⟨imageSampleEntryName, .below, 655360, 4096⟩
def imageSampleRecord : ImageRecord :=
  ⟨imageSampleName, uefiBild, List.Mem.tail _ (List.Mem.head _),
    [imageSampleEntry], [imageSamplePlacement]⟩

/-- The image form has a non-empty accepted instance: a UEFI image with one entry and one aligned
    placement below 1 MiB. No compiler run or witness evaluation is involved. -/
def ImageDeclSatisfiableAussage : Prop :=
  ∃ record : ImageRecord, record.decide = .accepted record ∧ record.layoutOk = true

theorem image_decl_satisfiable : ImageDeclSatisfiableAussage := by
  refine ⟨imageSampleRecord, ?_, ?_⟩ <;> rfl

/-- A bounded format has a non-empty refusal instance: a boot sector whose single entry exceeds 510
    bytes. The counterexample is the entry and the format limit. -/
def imageTooLargeEntry : ImageEntry := ⟨imageSampleEntryName, 600, none⟩
def imageTooLargeRecord : ImageRecord :=
  ⟨imageSampleName, bootSektorBild, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
    [imageTooLargeEntry], []⟩

def ImageTooLargeSatisfiableAussage : Prop :=
  ∃ (record : ImageRecord) (entry : ImageEntry) (limit : Nat),
    record.decide = .entryTooLarge entry limit ∧ entry.size > limit

theorem image_too_large_satisfiable : ImageTooLargeSatisfiableAussage := by
  refine ⟨imageTooLargeRecord, imageTooLargeEntry, 510, rfl, ?_⟩
  simp only [imageTooLargeEntry]
  omega

/-- The placement form has a non-empty accepted instance. -/
def PlacementSatisfiableAussage : Prop :=
  ∃ (record : ImageRecord) (placement : Placement),
    record.placeDecision placement = .placed placement

theorem placement_satisfiable : PlacementSatisfiableAussage := by
  refine ⟨imageSampleRecord, imageSamplePlacement, ?_⟩
  rfl

/-- The placement form has a non-empty refusal instance: an unaligned address on a declared item. -/
def imageMisalignedPlacement : Placement := ⟨imageSampleEntryName, .at, 10, 3⟩

def PlacementRefusedSatisfiableAussage : Prop :=
  ∃ (record : ImageRecord) (placement : Placement),
    record.placeDecision placement = .refusedAlignment placement

theorem placement_refused_satisfiable : PlacementRefusedSatisfiableAussage := by
  refine ⟨imageSampleRecord, imageMisalignedPlacement, ?_⟩
  rfl

def imageSampleRegion : CodeRegion := ⟨4096, 256⟩
def imageSampleValue : CodeValue :=
  CodeValue.fromImage imageSampleName imageSampleEntryName imageSampleRegion
def imageSampleRow : CodePublicationRow := codePublicationRow .x86_64
def imageSampleState : ExecutableState := ⟨[], [], []⟩
def imageSampleAuthority : CodeAuthority := ⟨imageSampleRegion, true, true⟩
def imageSamplePublication : Publication :=
  ⟨imageSampleRow, imageSampleCores, imageSampleRow.steps⟩

/-- `make executable` has a non-empty instance: a code value from the image record, no writable
    aliases and a publishing target row. -/
def MakeExecutableSatisfiableAussage : Prop :=
  ∃ (authority : CodeAuthority) (publication : Publication),
    imageSampleState.makeExecutable imageSampleValue imageSampleRow imageSampleCores =
      .published authority publication ∧ authority.executable = true

theorem make_executable_satisfiable : MakeExecutableSatisfiableAussage := by
  refine ⟨imageSampleAuthority, imageSamplePublication, rfl, rfl⟩

/-- `make executable` has a non-empty refusal instance: a writable CPU alias is still open. -/
def imageSampleAlias : WritableAlias := ⟨.cpuMapping, .physical, imageSampleRegion⟩
def imageAliasState : ExecutableState := ⟨[imageSampleAlias], [], []⟩

def MakeExecutableRefusedSatisfiableAussage : Prop :=
  imageAliasState.makeExecutable imageSampleValue imageSampleRow imageSampleCores =
    .refusedWritableAlias imageSampleAlias

theorem make_executable_refused_satisfiable : MakeExecutableRefusedSatisfiableAussage := by
  rfl

def ImageSatisfiableAussage : Prop :=
  ImageDeclSatisfiableAussage ∧ ImageTooLargeSatisfiableAussage ∧
  PlacementSatisfiableAussage ∧ PlacementRefusedSatisfiableAussage ∧
  MakeExecutableSatisfiableAussage ∧ MakeExecutableRefusedSatisfiableAussage

theorem image_satisfiable : ImageSatisfiableAussage :=
  ⟨image_decl_satisfiable, image_too_large_satisfiable, placement_satisfiable,
    placement_refused_satisfiable, make_executable_satisfiable,
    make_executable_refused_satisfiable⟩

/-- The premises of the format bounds hold jointly: the boot-sector row bounds
    entries by 510 bytes and refuses a 600-byte entry. -/
theorem bildformatSchranken_erfuellbar :
    ∃ (b : Bildbeschreibung) (e : ImageEntry), b.name = "boot_sector" ∧
      b.groessenSchranke = some 510 ∧ b.eintragPasst e = false :=
  ⟨bootSektorBild, imageTooLargeEntry, rfl, rfl, rfl⟩

end Gabbro.Core.Ast.LowLevel
