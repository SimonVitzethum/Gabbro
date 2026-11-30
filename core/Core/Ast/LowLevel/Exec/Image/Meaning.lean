module

public import Core.Ast.LowLevel.Exec.Image.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Gabbro.Core.Katalog Gabbro.Core.Ast.LowLevel.ModuleLoad

/-- Every image form prints to exactly its canonical token production. -/
def ImagePrintAussage : Prop :=
  ∀ (form : ImageForm) (tree : ImageTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

theorem image_print : ImagePrintAussage :=
  fun _ tree => imageTree_production_print tree

/-- `LayoutOk` decides the declaration: every entry fits its format, names and addressed entries are
    unique, and every placement is aligned. -/
def ImageLayoutAussage : Prop :=
  ∀ (record : ImageRecord),
    record.layoutOk = true →
      (∀ entry ∈ record.entries, record.format.entryFits entry = true) ∧
      (record.entries.map (fun entry => entry.name.val)).eraseDups.length ==
        record.entries.length ∧
      (record.entries.filterMap ImageEntry.address).eraseDups.length ==
        (record.entries.filterMap ImageEntry.address).length ∧
      (∀ placement ∈ record.placements,
        placement.alignment > 0 ∧ placement.address % placement.alignment == 0 = true)

theorem image_layout : ImageLayoutAussage := by
  intro record ok
  have decomposed :
      record.entries.all record.format.entryFits = true ∧
      (record.entries.map (fun entry => entry.name.val)).eraseDups.length ==
        record.entries.length ∧
      (record.entries.filterMap ImageEntry.address).eraseDups.length ==
        (record.entries.filterMap ImageEntry.address).length ∧
      (record.placements.map (fun placement => placement.item.val)).eraseDups.length ==
        record.placements.length ∧
      record.placements.all (fun placement =>
        !(placement.alignment == 0) && placement.address % placement.alignment == 0) = true := by
    simpa only [ImageRecord.layoutOk, Bool.and_eq_true] using ok
  rcases decomposed with ⟨fits, names, addresses, placedNames, aligned⟩
  refine ⟨?_, names, addresses, ?_⟩
  · intro entry member
    exact List.all_eq_true.mp fits entry member
  · intro placement member
    have each := List.all_eq_true.mp aligned placement member
    simp only [Bool.and_eq_true, Bool.not_eq_true] at each
    exact ⟨Nat.pos_of_ne_zero (bne_iff_ne.mp each.1), each.2⟩

/-- A bounded format refuses an entry that does not fit; the decision names the entry and the limit.
    A refusal is a decision with a counterexample, never a warning. -/
def ImageEntryTooLargeRefusedAussage : Prop :=
  ∀ (record : ImageRecord) (entry : ImageEntry) (limit : Nat),
    record.entries.find? (fun item => record.format.entryFits item = false) = some entry →
    record.format.sizeLimit = some limit →
    record.decide = .entryTooLarge entry limit

theorem image_entry_too_large_refused : ImageEntryTooLargeRefusedAussage := by
  intro record entry limit found sized
  simp only [ImageRecord.decide, found, sized, Option.getD_some]

/-- A positive alignment whose address is a multiple of it makes the placement condition false.
    This is the arithmetic step behind the decision, proved separately from the `if`. -/
def PlacementConditionAussage : Prop :=
  ∀ (placement : Placement),
    placement.alignment > 0 →
    (placement.address % placement.alignment == 0) = true →
    (placement.alignment == 0 || !(placement.address % placement.alignment == 0)) = false

theorem placement_condition : PlacementConditionAussage := by
  intro placement positive aligned
  cases zero : (placement.alignment == 0) with
  | true => exact (Nat.ne_of_gt positive (beq_iff_eq.mp zero)).elim
  | false =>
    cases remainder : (placement.address % placement.alignment == 0) with
    | true => simp only [zero, remainder, Bool.not_true, Bool.false_or]
    | false => rw [aligned] at remainder; cases remainder

/-- A placement of a declared item whose condition is false is decided as placed. -/
def PlacementDecisionAussage : Prop :=
  ∀ (record : ImageRecord) (placement : Placement),
    record.entries.any (fun entry => entry.name.val == placement.item.val) = true →
    (placement.alignment == 0 || !(placement.address % placement.alignment == 0)) = false →
    record.placeDecision placement = .placed placement

theorem placement_decision : PlacementDecisionAussage := by
  intro record placement known bad
  simp only [ImageRecord.placeDecision, known, Bool.not_true, Bool.false_eq_true,
    reduceIte, bad, reduceIte]

/-- A placement whose condition is true is refused with the placement as its counterexample. -/
def PlacementRefusedAussage : Prop :=
  ∀ (record : ImageRecord) (placement : Placement),
    record.entries.any (fun entry => entry.name.val == placement.item.val) = true →
    (placement.alignment == 0 || !(placement.address % placement.alignment == 0)) = true →
    record.placeDecision placement = .refusedAlignment placement

theorem placement_refused : PlacementRefusedAussage := by
  intro record placement known bad
  simp only [ImageRecord.placeDecision, known, Bool.not_true, Bool.false_eq_true,
    reduceIte, bad, reduceIte]

/-- A published code value can only have come from the image record or a loaded module; raw bytes
    are refused. The restriction is structural in the decision, not a run-time check of a clause. -/
def CodeValueProducerAussage : Prop :=
  ∀ (s : ExecutableState) (value : CodeValue) (row : CodePublicationRow) (cores : Identifier)
    (authority : CodeAuthority) (publication : Publication),
    s.makeExecutable value row cores = .published authority publication →
    ∃ producer region, value = .produced producer region

theorem code_value_producer : CodeValueProducerAussage := by
  intro s value row cores authority publication published
  cases value with
  | raw region =>
    simp only [ExecutableState.makeExecutable] at published
    cases published
  | produced producer region =>
    exact ⟨producer, region, rfl⟩

/-- A successful `make executable` publishes read-only executable authority with the row's
    execute-only choice and its ordered steps on the named cores; no writable alias of the region is
    left. -/
def MakeExecutableAussage : Prop :=
  ∀ (s : ExecutableState) (value : CodeValue) (row : CodePublicationRow) (cores : Identifier)
    (authority : CodeAuthority) (publication : Publication),
    s.makeExecutable value row cores = .published authority publication →
      authority.executable = true ∧ authority.executeOnly = row.executeOnly ∧
      publication.row = row ∧ publication.cores = cores ∧
      publication.steps = row.steps ∧ row.publishes = true ∧
      (∃ producer region, value = .produced producer region ∧ authority.region = region)

theorem make_executable : MakeExecutableAussage := by
  intro s value row cores authority publication published
  cases value with
  | raw region =>
    simp only [ExecutableState.makeExecutable] at published
    cases published
  | produced producer region =>
    cases alias : s.writableAlias region with
    | some openAlias =>
      simp only [ExecutableState.makeExecutable, alias] at published
      cases published
    | none =>
      cases rowPub : row.publishes with
      | false =>
        simp only [ExecutableState.makeExecutable, alias, rowPub, Bool.false_eq_true,
          reduceIte] at published
        cases published
      | true =>
        simp only [ExecutableState.makeExecutable, alias, rowPub, Bool.true_eq_false,
          reduceIte] at published
        injection published with authorityEq publicationEq
        subst authority
        subst publication
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
          | exact rowPub
          | exact ⟨producer, region, rfl, rfl⟩
          | rfl

/-- A remaining writable alias, a raw value and a row that does not publish are all named refusals.
    None of them changes the state. -/
def MakeExecutableRefusedAussage : Prop :=
  ∀ (s : ExecutableState) (producer : CodeProducer) (region : CodeRegion)
    (row : CodePublicationRow) (cores : Identifier) (alias : WritableAlias),
    s.writableAlias region = some alias →
      s.makeExecutable (.produced producer region) row cores = .refusedWritableAlias alias ∧
      s.makeExecutable (.raw region) row cores = .refusedRawBytes region ∧
      s.commit (s.makeExecutable (.produced producer region) row cores) = s

theorem make_executable_refused : MakeExecutableRefusedAussage := by
  intro s producer region row cores alias openAlias
  refine ⟨?_, rfl, ?_⟩
  · simp only [ExecutableState.makeExecutable, openAlias]
  · simp only [ExecutableState.makeExecutable, openAlias, ExecutableState.commit]

/-- A row that does not order publication cannot publish code, even with every alias revoked. -/
def NoPublicationRefusedAussage : Prop :=
  ∀ (s : ExecutableState) (producer : CodeProducer) (region : CodeRegion)
    (row : CodePublicationRow) (cores : Identifier),
    s.writableAlias region = none → row.publishes = false →
    s.makeExecutable (.produced producer region) row cores = .refusedNoPublication row

theorem no_publication_refused : NoPublicationRefusedAussage := by
  intro s producer region row cores noAlias noPublish
  simp only [ExecutableState.makeExecutable, noAlias, noPublish, Bool.false_eq_true, reduceIte]

/-- Revocation removes every writable alias of the region before publication. -/
def RevokeAliasesAussage : Prop :=
  ∀ (s : ExecutableState) (region : CodeRegion),
    (s.revokeAliases region).writableAlias region = none

theorem revoke_aliases : RevokeAliasesAussage := by
  intro s region
  simp only [ExecutableState.writableAlias, ExecutableState.revokeAliases]
  apply List.find?_eq_none.mpr
  intro alias member equal
  have notRegion := (List.mem_filter.mp member).2
  exact (bne_iff_ne.mp notRegion) (beq_iff_eq.mp equal)

/-- The frame of publication: only authority is added, aliases and revocations stay fixed. A refusal
    leaves all three untouched. -/
def MakeExecutableFrameAussage : Prop :=
  ∀ (s : ExecutableState) (value : CodeValue) (row : CodePublicationRow) (cores : Identifier)
    (authority : CodeAuthority) (publication : Publication),
    s.makeExecutable value row cores = .published authority publication →
    let successor := s.commit (.published authority publication)
    successor.aliases = s.aliases ∧ successor.revoked = s.revoked ∧
      authority ∈ successor.authorities

theorem make_executable_frame : MakeExecutableFrameAussage := by
  intro s value row cores authority publication published
  simp [ExecutableState.commit]

/-- The three target rows are well-formed, publish, and execute their core step on every core of the
    set. The step names stay catalogue data; no instruction name appears in the model. -/
def PublicationProtocolAussage : Prop :=
  ∀ row ∈ codePublicationRows,
    CodePublicationRow.gut row ∧ row.publishes = true ∧ row.perCore = true

theorem publication_protocol : PublicationProtocolAussage := by
  intro row member
  simp only [codePublicationRows, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | member
  · simp only [CodePublicationRow.gut, CodePublicationRow.ordersPublication, x86PublicationRow]
    decide
  · rcases member with rfl | member
    · simp only [CodePublicationRow.gut, CodePublicationRow.ordersPublication, aarch64PublicationRow]
      decide
    · rcases member with rfl | impossible
      · simp only [CodePublicationRow.gut, CodePublicationRow.ordersPublication, riscv64PublicationRow]
        decide
      · cases impossible

def ImageMeaningAussage : Prop :=
  ImagePrintAussage ∧ ImageLayoutAussage ∧ ImageEntryTooLargeRefusedAussage ∧
  PlacementConditionAussage ∧ PlacementDecisionAussage ∧ PlacementRefusedAussage ∧
  CodeValueProducerAussage ∧
  MakeExecutableAussage ∧ MakeExecutableRefusedAussage ∧ NoPublicationRefusedAussage ∧
  RevokeAliasesAussage ∧ MakeExecutableFrameAussage ∧ PublicationProtocolAussage

theorem image_meaning : ImageMeaningAussage :=
  ⟨image_print, image_layout, image_entry_too_large_refused, placement_condition,
    placement_decision, placement_refused, code_value_producer, make_executable,
    make_executable_refused,
    no_publication_refused, revoke_aliases, make_executable_frame, publication_protocol⟩

end Gabbro.Core.Ast.LowLevel
