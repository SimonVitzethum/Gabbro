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

/-- `LayoutOk` decides the declaration: every entry fits its format, every name and addressed entry
    is unique, and every placement is aligned. These are the five Boolean facts of the decision. -/
def ImageLayoutAussage : Prop :=
  ∀ (record : ImageRecord),
    record.layoutOk = true →
      record.entries.all record.format.eintragPasst = true ∧
      ((record.entries.map (fun entry => entry.name.val)).eraseDups.length ==
        record.entries.length) = true ∧
      ((record.entries.filterMap ImageEntry.address).eraseDups.length ==
        (record.entries.filterMap ImageEntry.address).length) = true ∧
      ((record.placements.map (fun placement => placement.item.val)).eraseDups.length ==
        record.placements.length) = true ∧
      record.placements.all (fun placement =>
        (!(placement.alignment == 0)) && placement.address % placement.alignment == 0) = true

theorem image_layout : ImageLayoutAussage := by
  intro record ok
  have h := ok
  simp only [ImageRecord.layoutOk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- An accepted image satisfies every conjunct of `layoutOk`, including the three uniqueness
    conditions that the decision checks before it accepts. A counterexample to any of them is a
    named refusal, never an accepted record. -/
def ImageDecideAcceptedLayoutAussage : Prop :=
  ∀ record : ImageRecord, record.decide = .accepted record → record.layoutOk = true

theorem image_decide_accepted_layout : ImageDecideAcceptedLayoutAussage := by
  intro record h
  cases hentry : record.entries.find? (fun entry => record.format.eintragPasst entry = false) with
  | some entry =>
      simp only [ImageRecord.decide, hentry] at h
      cases h
  | none =>
    cases hname : (record.entries.map (fun entry => entry.name.val)).eraseDups.length ==
        record.entries.length with
    | false =>
        simp only [ImageRecord.decide, hentry, hname, reduceIte] at h
        cases h
    | true =>
      cases haddr : (record.entries.filterMap ImageEntry.address).eraseDups.length ==
          (record.entries.filterMap ImageEntry.address).length with
      | false =>
          simp only [ImageRecord.decide, hentry, hname, haddr, reduceIte] at h
          cases h
      | true =>
        cases hpitem : (record.placements.map (fun placement => placement.item.val)).eraseDups.length ==
            record.placements.length with
        | false =>
            simp only [ImageRecord.decide, hentry, hname, haddr, hpitem, reduceIte] at h
            cases h
        | true =>
          cases halign : record.placements.find? (fun placement =>
              placement.alignment == 0 || (!(placement.address % placement.alignment == 0))) with
          | some placement =>
              simp only [ImageRecord.decide, hentry, hname, haddr, hpitem, halign] at h
              cases h
          | none =>
            have hfits : record.entries.all record.format.eintragPasst = true := by
              apply List.all_eq_true.mpr
              intro entry hmem
              have hfalse := (List.find?_eq_none.mp hentry) entry hmem
              cases hfit : record.format.eintragPasst entry with
              | true => rfl
              | false =>
                  have hdec : decide (record.format.eintragPasst entry = false) = true := by
                    rw [hfit]
                    rfl
                  exact (hfalse hdec).elim
            have halignAll : record.placements.all (fun placement =>
                (!(placement.alignment == 0)) && placement.address % placement.alignment == 0) = true := by
              apply List.all_eq_true.mpr
              intro placement hmem
              have hfalse := (List.find?_eq_none.mp halign) placement hmem
              cases hz : placement.alignment == 0 with
              | true =>
                  have hpt : (placement.alignment == 0 ||
                      (!(placement.address % placement.alignment == 0))) = true := by
                    simp only [hz, Bool.true_or]
                  exact (hfalse hpt).elim
              | false =>
                cases hm : placement.address % placement.alignment == 0 with
                | true => simp only [hz, hm, Bool.not_false, Bool.true_and]
                | false =>
                    have hpt : (placement.alignment == 0 ||
                        (!(placement.address % placement.alignment == 0))) = true := by
                      simp only [hz, hm, Bool.not_false, Bool.false_or]
                    exact (hfalse hpt).elim
            simp only [ImageRecord.layoutOk, hfits, hname, haddr, hpitem, halignAll, Bool.true_and]

/-- A bounded format refuses an entry that does not fit; the decision names the entry and the limit.
    A refusal is a decision with a counterexample, never a warning. -/
def ImageEntryTooLargeRefusedAussage : Prop :=
  ∀ (record : ImageRecord) (entry : ImageEntry) (limit : Nat),
    record.entries.find? (fun item => record.format.eintragPasst item = false) = some entry →
    record.format.groessenSchranke = some limit →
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
    (placement.alignment == 0 || (!(placement.address % placement.alignment == 0))) = false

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
    (placement.alignment == 0 || (!(placement.address % placement.alignment == 0))) = false →
    record.placeDecision placement = .placed placement

theorem placement_decision : PlacementDecisionAussage := by
  intro record placement known bad
  simp only [ImageRecord.placeDecision, known, Bool.not_true, Bool.false_eq_true,
    reduceIte, bad, reduceIte]

/-- A placement whose condition is true is refused with the placement as its counterexample. -/
def PlacementRefusedAussage : Prop :=
  ∀ (record : ImageRecord) (placement : Placement),
    record.entries.any (fun entry => entry.name.val == placement.item.val) = true →
    (placement.alignment == 0 || (!(placement.address % placement.alignment == 0))) = true →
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
  simp only [ExecutableState.commit, List.mem_append, List.mem_singleton, or_true,
    true_and, and_true]

/-- The three target rows are well-formed, publish, and execute their core step on every core of the
    set. The step names stay catalogue data; no instruction name appears in the model. -/
def PublicationProtocolAussage : Prop :=
  ∀ row ∈ codePublicationRows,
    CodePublicationRow.gut row ∧ row.publishes = true ∧ row.perCore = true

theorem publication_protocol : PublicationProtocolAussage := by
  intro row member
  have rows := member
  simp only [codePublicationRows, List.mem_cons, List.not_mem_nil] at member
  refine ⟨codePublicationRows_gut row rows, ?_, ?_⟩
  all_goals
    rcases member with rfl | rest
    · rfl
    · rcases rest with rfl | rest
      · rfl
      · rcases rest with rfl | impossible
        · rfl
        · cases impossible

def ImageMeaningAussage : Prop :=
  ImagePrintAussage ∧ ImageLayoutAussage ∧ ImageDecideAcceptedLayoutAussage ∧
  ImageEntryTooLargeRefusedAussage ∧
  PlacementConditionAussage ∧ PlacementDecisionAussage ∧ PlacementRefusedAussage ∧
  CodeValueProducerAussage ∧
  MakeExecutableAussage ∧ MakeExecutableRefusedAussage ∧ NoPublicationRefusedAussage ∧
  RevokeAliasesAussage ∧ MakeExecutableFrameAussage ∧ PublicationProtocolAussage

theorem image_meaning : ImageMeaningAussage :=
  ⟨image_print, image_layout, image_decide_accepted_layout, image_entry_too_large_refused,
    placement_condition, placement_decision, placement_refused, code_value_producer,
    make_executable, make_executable_refused,
    no_publication_refused, revoke_aliases, make_executable_frame, publication_protocol⟩

end Gabbro.Core.Ast.LowLevel
