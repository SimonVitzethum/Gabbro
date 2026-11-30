module

public import Core.Ast.LowLevel.Exec.ModuleLoad.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ModuleLoad

open Gabbro.Core.Text

def UpdateOutcome.state : UpdateOutcome → Option ModuleState
  | .updated s _ => some s
  | .kept => none

def RerandomizeOutcome.state : RerandomizeOutcome → Option ModuleState
  | .randomized s => some s
  | .busy => none

theorem ModuleImage.rearrange_entries (image : ModuleImage) (seed : Nat) :
    (image.rearrange seed).entries = image.entries := rfl

theorem ModuleImage.rearrange_descriptor (image : ModuleImage) (seed : Nat) :
    (image.rearrange seed).descriptor = image.descriptor := rfl

/-- A live update publishes exactly one module at the updated id. Every module at that id in the
    successor carries the new image and its publication; there is no state in which old and new code
    are both installed. A refused update has no successor at all. -/
def UpdateAtomicSwapAussage : Prop :=
  ∀ (s : ModuleState) (id : Nat) (region : CodeRegion) (declared : Identifier)
    (image : ModuleImage) (migrateOK executeOnly : Bool),
    (s.module id).isSome →
    match s.updateModule id region declared image migrateOK executeOnly with
    | .kept => True
    | .updated successor handles =>
      s.canRetire id = true ∧ migrateOK = true ∧
      (∃ newest ∈ successor.modules, newest.id = id ∧ newest.image = image) ∧
      (∀ entry ∈ successor.modules, entry.id = id →
        entry.image = image ∧ entry.authority.executable = true ∧
        entry.authority.executeOnly = executeOnly) ∧
      handles.length = image.entries.length ∧
      successor.outstanding = (s.outstanding.filter (fun handle => handle.module != id)) ++ handles ∧
      ∃ revoked ∈ successor.revoked, revoked.flushed = true

theorem update_atomic_swap : UpdateAtomicSwapAussage := by
  intro s id region declared image migrateOK executeOnly present
  cases hmodule : s.module id with
  | none =>
    rw [hmodule] at present
    cases present
  | some old =>
    cases hcond : s.canRetire id && image.formatOk region &&
        image.descriptor.val == declared.val && migrateOK
    · simp only [ModuleState.updateModule, hmodule, hcond, Bool.false_eq_true, reduceIte]
    · simp only [ModuleState.updateModule, hmodule, hcond, Bool.true_eq_false, reduceIte]
      simp only [Bool.and_eq_true] at hcond
      refine ⟨hcond.1.1.1, hcond.2, ?_, ?_, ?_, by trivial, ?_⟩
      · exact ⟨_, List.mem_append.mpr (Or.inr (List.mem_singleton_self _)),
          rfl, rfl⟩
      · intro entry member idsEqual
        simp only [List.mem_append] at member
        rcases member with member | member
        · have refused := (List.mem_filter.mp member).2
          exact (bne_iff_ne.mp refused idsEqual).elim
        · have newest : entry = ⟨id, image, ⟨region, true, executeOnly⟩,
              image.newHandles id s.nextId⟩ := List.mem_singleton.mp member
          subst entry
          exact ⟨rfl, rfl, rfl⟩
      · simp only [ModuleImage.newHandles]
        exact handlesFor_length _ _ _
      · refine ⟨⟨old.authority.region, true⟩, ?_, rfl⟩
        simp only [List.mem_cons, eq_self]
        exact Or.inl trivial

/-- A refused update publishes nothing and is tied to a concrete failed gate: the module is absent,
    not all handles are back or the grace period is incomplete, the datum is malformed, or the
    migration was refused. No failure is downgraded to a partial successor. -/
def UpdateKeptElseUnchangedAussage : Prop :=
  ∀ (s : ModuleState) (id : Nat) (region : CodeRegion) (declared : Identifier)
    (image : ModuleImage) (migrateOK executeOnly : Bool),
    match s.updateModule id region declared image migrateOK executeOnly with
    | .kept =>
        ¬ (s.canRetire id = true ∧ image.formatOk region = true ∧
          (image.descriptor.val == declared.val) = true ∧ migrateOK = true)
    | .updated _ _ => True

theorem update_kept_else_unchanged : UpdateKeptElseUnchangedAussage := by
  intro s id region declared image migrateOK executeOnly
  cases hmodule : s.module id with
  | none =>
      simp only [ModuleState.updateModule, hmodule, reduceCtorEq]
      intro hguards
      have hno : s.canRetire id = false := by
        unfold ModuleState.canRetire
        rw [hmodule]
        rfl
      simp only [hno, Bool.false_eq_true] at hguards
      exact hguards.1.elim
  | some old =>
      cases hcond : s.canRetire id && image.formatOk region &&
          image.descriptor.val == declared.val && migrateOK
      · simp only [ModuleState.updateModule, hmodule, hcond, Bool.false_eq_true, reduceIte]
        intro hguards
        have htrue : (s.canRetire id && image.formatOk region &&
            image.descriptor.val == declared.val && migrateOK) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨⟨⟨hguards.1, hguards.2.1⟩, hguards.2.2.1⟩, hguards.2.2.2⟩
        rw [htrue] at hcond
        cases hcond
      · simp only [ModuleState.updateModule, hmodule, hcond, Bool.true_eq_false, reduceIte]

def moduleLoadSampleNextImage : ModuleImage :=
  ⟨[3, 4], moduleLoadSampleInterface, [0], [moduleLoadSampleEntry]⟩

def UpdateSatisfiableAussage : Prop :=
  ∃ (successor : ModuleState) (handles : List ModuleHandle),
    moduleLoadSampleLoadedState.updateModule 7 moduleLoadSampleRegion moduleLoadSampleInterface
      moduleLoadSampleNextImage true false = .updated successor handles ∧
    handles.length = 1 ∧ (successor.module 7).isSome

theorem update_satisfiable : UpdateSatisfiableAussage := by
  refine ⟨_, _, rfl, rfl, rfl⟩

def UpdateKeptSatisfiableAussage : Prop :=
  moduleLoadSampleLoadedState.updateModule 7 moduleLoadSampleRegion moduleLoadSampleInterface
    moduleLoadSampleNextImage false false = .kept

theorem update_kept_satisfiable : UpdateKeptSatisfiableAussage := by
  rfl

/-- Re-randomisation either reports `busy` with no successor, or publishes a fresh arrangement. The
    fresh arrangement keeps the exported entries and the publication of the old code; the old copy is
    revoked. No code address is ever taken from an integer. -/
def RerandomizeBusyElseUnchangedAussage : Prop :=
  ∀ (s : ModuleState) (region : CodeRegion) (seed : Nat)
    (freshSeed canSwitch executeOnly : Bool),
    match s.rerandomizeCode region seed freshSeed canSwitch executeOnly with
    | .busy => freshSeed = false ∨ canSwitch = false ∨
        (s.modules.filter (fun entry => entry.authority.region == region)).isEmpty
    | .randomized successor =>
      freshSeed = true ∧ canSwitch = true ∧
      (∀ entry ∈ successor.modules, entry.authority.region == region →
        ∃ old ∈ s.modules, old.id = entry.id ∧ old.image.entries = entry.image.entries ∧
          entry.authority.executable = true ∧ entry.authority.executeOnly = executeOnly)

theorem rerandomize_busy_else_unchanged : RerandomizeBusyElseUnchangedAussage := by
  intro s region seed freshSeed canSwitch executeOnly
  cases hfresh : freshSeed
  · simp only [ModuleState.rerandomizeCode, hfresh, Bool.false_eq_true, reduceIte]
    exact Or.inl trivial
  · cases hswitch : canSwitch
    · simp only [ModuleState.rerandomizeCode, hfresh, hswitch, Bool.false_eq_true, reduceIte]
      exact Or.inr (Or.inl trivial)
    · simp only [ModuleState.rerandomizeCode, hfresh, hswitch, Bool.true_eq_false, reduceIte]
      cases hemp : (s.modules.filter (fun entry => entry.authority.region == region)).isEmpty
      · simp only [ModuleState.rerandomizeCode, hemp, Bool.false_eq_true, reduceIte]
        refine ⟨by trivial, by trivial, ?_⟩
        intro entry member belongs
        simp only [List.mem_append] at member
        rcases member with otherMember | arrangedMember
        · have refused := (List.mem_filter.mp otherMember).2
          have equal : entry.authority.region = region := beq_iff_eq.mp belongs
          exact (bne_iff_ne.mp refused equal).elim
        · obtain ⟨old, oldMember, arrangedEq⟩ := List.mem_map.mp arrangedMember
          refine ⟨old, (List.mem_filter.mp oldMember).1, ?_, ?_, ?_, ?_⟩
          · rw [← arrangedEq]
          · rw [← arrangedEq]
            exact (ModuleImage.rearrange_entries old.image seed).symm
          · rw [← arrangedEq]
          · rw [← arrangedEq]
      · simp only [ModuleState.rerandomizeCode, hemp, Bool.true_eq_false, reduceIte]
        exact Or.inr (Or.inr trivial)

def RerandomizeSatisfiableAussage : Prop :=
  ∃ successor, moduleLoadSampleLoadedState.rerandomizeCode moduleLoadSampleRegion 5 true true true =
    .randomized successor ∧ successor.revoked.length = 1

theorem rerandomize_satisfiable : RerandomizeSatisfiableAussage := by
  refine ⟨_, rfl, rfl⟩

def RerandomizeBusySatisfiableAussage : Prop :=
  moduleLoadSampleLoadedState.rerandomizeCode moduleLoadSampleRegion 5 true false true = .busy

theorem rerandomize_busy_satisfiable : RerandomizeBusySatisfiableAussage := by
  rfl

def UpdateRerandomizeAussage : Prop :=
  UpdateAtomicSwapAussage ∧ UpdateKeptElseUnchangedAussage ∧ UpdateSatisfiableAussage ∧
  UpdateKeptSatisfiableAussage ∧ RerandomizeBusyElseUnchangedAussage ∧
  RerandomizeSatisfiableAussage ∧ RerandomizeBusySatisfiableAussage

theorem updateRerandomize_aussage : UpdateRerandomizeAussage :=
  ⟨update_atomic_swap, update_kept_else_unchanged, update_satisfiable,
    update_kept_satisfiable, rerandomize_busy_else_unchanged, rerandomize_satisfiable,
    rerandomize_busy_satisfiable⟩

end Gabbro.Core.Ast.LowLevel.ModuleLoad
