module

public import Core.Katalog.Ziel

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Effect-level identities of the steps a target row orders when code becomes executable. A step
    names an effect (make writes visible to fetch, drop stale instructions, order them, synchronise a
    core before it runs) and never a machine mnemonic: which instruction realises a step is the row's
    business. -/
inductive PublicationStep where
  | cleanDataCache
  | invalidateInstructionCache
  | synchronize
  | synchronizeCore
  | fenceInstructions
  | serialize
  deriving DecidableEq, Repr

/-- A target row's publication protocol for code made executable on a set of cores. The row supplies
    the ordered steps; the model never names an instruction. -/
structure CodePublicationRow where
  platform : Plattform
  steps : List PublicationStep
  perCore : Bool
  remoteDelivery : Bool
  executeOnly : Bool
  publishes : Bool
  deriving DecidableEq, Repr

/-- A row orders publication when it names a serialising step, a single instruction fence, or the
    clean/invalidate/barrier/core sequence. The disjunction is over effects, not over targets. -/
def CodePublicationRow.ordersPublication (row : CodePublicationRow) : Bool :=
  row.steps.contains .serialize ||
    row.steps.contains .fenceInstructions ||
    (row.steps.contains .cleanDataCache && row.steps.contains .invalidateInstructionCache &&
      row.steps.contains .synchronize && row.steps.contains .synchronizeCore && row.perCore)

/-- Structural well-formedness: no step is named twice and a row may claim to publish only when its
    steps order publication. Nothing about hardware is narrowed by this condition. -/
def CodePublicationRow.gut (row : CodePublicationRow) : Prop :=
  (row.steps.eraseDups.length == row.steps.length) = true ∧
    (row.publishes = true → row.ordersPublication = true)

/-- The row for x86-64: one serialising step on every core of the set. -/
def x86PublicationRow : CodePublicationRow :=
  ⟨.x86_64, [.serialize], true, false, true, true⟩

/-- The row for AArch64: clean to the point of unification, invalidate, a data barrier and a core
    barrier taken by every core before it runs the item. -/
def aarch64PublicationRow : CodePublicationRow :=
  ⟨.aarch64, [.cleanDataCache, .invalidateInstructionCache, .synchronize, .synchronizeCore],
    true, false, true, true⟩

/-- The row for RISC-V 64: one instruction fence on every hart, with remote delivery through the
    row's interrupt or supervisor facility. -/
def riscv64PublicationRow : CodePublicationRow :=
  ⟨.riscv64, [.fenceInstructions], true, true, true, true⟩

/-- The publication rows of the three targets. Adding a target adds a row here, never a case in the
    model. -/
def codePublicationRows : List CodePublicationRow :=
  [x86PublicationRow, aarch64PublicationRow, riscv64PublicationRow]

def codePublicationRow (platform : Plattform) : CodePublicationRow :=
  match platform with
  | .x86_64 => x86PublicationRow
  | .aarch64 => aarch64PublicationRow
  | .riscv64 => riscv64PublicationRow

theorem codePublicationRows_gut : ∀ row ∈ codePublicationRows, CodePublicationRow.gut row := by
  intro row member
  simp only [codePublicationRows, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | member
  · simp only [CodePublicationRow.gut, CodePublicationRow.ordersPublication, x86PublicationRow]
    exact ⟨rfl, fun _ => rfl⟩
  · rcases member with rfl | member
    · simp only [CodePublicationRow.gut, CodePublicationRow.ordersPublication, aarch64PublicationRow]
      exact ⟨rfl, fun _ => rfl⟩
    · rcases member with rfl | impossible
      · simp only [CodePublicationRow.gut, CodePublicationRow.ordersPublication, riscv64PublicationRow]
        exact ⟨rfl, fun _ => rfl⟩
      · cases impossible

theorem codePublicationRow_gut (platform : Plattform) :
    CodePublicationRow.gut (codePublicationRow platform) := by
  cases platform
  · simp only [codePublicationRow, CodePublicationRow.gut, CodePublicationRow.ordersPublication,
      x86PublicationRow]
    exact ⟨rfl, fun _ => rfl⟩
  · simp only [codePublicationRow, CodePublicationRow.gut, CodePublicationRow.ordersPublication,
      aarch64PublicationRow]
    exact ⟨rfl, fun _ => rfl⟩
  · simp only [codePublicationRow, CodePublicationRow.gut, CodePublicationRow.ordersPublication,
      riscv64PublicationRow]
    exact ⟨rfl, fun _ => rfl⟩

theorem codePublicationRow_publishes (platform : Plattform) :
    (codePublicationRow platform).publishes = true := by
  cases platform <;> rfl

theorem codePublicationRow_platform (platform : Plattform) :
    (codePublicationRow platform).platform = platform := by
  cases platform <;> rfl

theorem codePublicationRow_perCore (platform : Plattform) :
    (codePublicationRow platform).perCore = true := by
  cases platform <;> rfl

theorem codePublicationRows_platforms :
    codePublicationRows.map CodePublicationRow.platform = [.x86_64, .aarch64, .riscv64] := by
  rfl

end Gabbro.Core.Katalog
