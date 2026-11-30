module

public import Core.Ast.LowLevel.Exec.ModuleLoad.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ModuleLoad

open Gabbro.Core.Text

def LoadOutcome.state : LoadOutcome → Option ModuleState
  | .loaded s _ => some s
  | .malformed => none

def UnloadOutcome.state : UnloadOutcome → Option ModuleState
  | .unloaded s => some s
  | .busy => none

/-- The malformed channel is taken exactly when the outside datum fails the format or descriptor
    gate. No state is published on that channel: a malformed datum is an honest refusal tied to a
    concrete gate failure, not an arbitrary outcome. -/
def LoadMalformedElseUnchangedAussage : Prop :=
  ∀ (region : CodeRegion) (declared : Identifier) (image : ModuleImage)
    (executeOnly : Bool) (s : ModuleState),
    s.loadModule region declared image executeOnly = .malformed ↔
      (image.formatOk region && image.descriptor.val == declared.val) = false

theorem load_malformed_else_unchanged : LoadMalformedElseUnchangedAussage := by
  intro region declared image executeOnly s
  cases hcond : image.formatOk region && image.descriptor.val == declared.val
  · simp only [ModuleState.loadModule, hcond, Bool.false_eq_true, reduceIte]
  · simp only [ModuleState.loadModule, hcond, Bool.true_eq_false, reduceIte,
      reduceCtorEq, Bool.true_eq_false]

theorem handlesFor_length (entries : List Identifier) (id first : Nat) :
    (handlesFor entries id first).length = entries.length := by
  induction entries generalizing first with
  | nil => rfl
  | cons entry rest ih =>
    simp only [handlesFor, List.length_cons, ih]

theorem handlesFor_ids_ge (entries : List Identifier) (id first : Nat) :
    ∀ handle ∈ handlesFor entries id first, first ≤ handle.id := by
  induction entries generalizing first with
  | nil => intro handle present; cases present
  | cons entry rest ih =>
    intro handle present
    simp only [handlesFor, List.mem_cons] at present
    rcases present with rfl | present
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih (first + 1) handle present)

theorem handlesFor_ids_nodup (entries : List Identifier) (id first : Nat) :
    ((handlesFor entries id first).map (fun handle => handle.id)).Nodup := by
  induction entries generalizing first with
  | nil => simp only [handlesFor, List.map_nil, List.nodup_nil]
  | cons entry rest ih =>
    simp only [handlesFor, List.map_cons, List.nodup_cons]
    constructor
    · intro present
      obtain ⟨handle, member, equality⟩ := List.mem_map.mp present
      have lower := handlesFor_ids_ge rest id (first + 1) handle member
      rw [equality] at lower
      exact (Nat.not_succ_le_self first) lower
    · exact ih (first + 1)

def ModuleState.freshIds (s : ModuleState) : Prop :=
  ∀ handle ∈ s.outstanding, handle.id < s.nextId

/-- Every successful load mints exactly one fresh linear handle per exported entry. Handles are
    identities, never addresses; they are all registered in the successor's outstanding set. -/
def LoadHandlesLinearAussage : Prop :=
  ∀ (region : CodeRegion) (declared : Identifier) (image : ModuleImage) (executeOnly : Bool)
    (s : ModuleState),
    s.freshIds →
    match s.loadModule region declared image executeOnly with
    | .malformed => True
    | .loaded successor handles =>
      handles.length = image.entries.length ∧
      (handles.map (fun handle => handle.id)).Nodup ∧
      (∀ handle ∈ handles, handle.id ∉ s.outstanding.map (fun old => old.id)) ∧
      successor.outstanding = s.outstanding ++ handles

theorem load_handles_linear : LoadHandlesLinearAussage := by
  intro region declared image executeOnly s fresh
  cases hformat : image.formatOk region && image.descriptor.val == declared.val
  · simp only [ModuleState.loadModule, hformat, Bool.false_eq_true, reduceIte]
  · simp only [ModuleState.loadModule, hformat, Bool.true_eq_false, reduceIte,
      ModuleState.publish, ModuleImage.newHandles]
    refine ⟨handlesFor_length _ _ _, handlesFor_ids_nodup _ _ _, ?_, by trivial⟩
    intro handle present member
    obtain ⟨old, oldMember, oldId⟩ := List.mem_map.mp member
    have oldBound := fresh old oldMember
    rw [oldId] at oldBound
    have newBound := handlesFor_ids_ge image.entries s.nextId (s.nextId + 1) handle present
    exact (Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_of_succ_le newBound)) oldBound).elim

/-- A module cannot be retired while a handle is out or a core has not passed its quiescent point. -/
def UnloadRequiresHandlesBackAussage : Prop :=
  ∀ (s : ModuleState) (id : Nat),
    (s.module id).isSome →
    ((s.unloadModule id).state = none ↔ s.canRetire id = false)

theorem unload_requires_handles_back : UnloadRequiresHandlesBackAussage := by
  intro s id present
  cases hmodule : s.module id with
  | none =>
    rw [hmodule] at present
    cases present
  | some loaded =>
    cases hcan : s.canRetire id
    · simp only [ModuleState.unloadModule, hmodule, hcan, Bool.false_eq_true, reduceIte,
        UnloadOutcome.state, reduceCtorEq]
    · simp only [ModuleState.unloadModule, hmodule, hcan, Bool.true_eq_false,
        reduceCtorEq, reduceIte, UnloadOutcome.state]

/-- A successful unload revokes the code region, flushed, before the module disappears. -/
def UnloadRevokesBeforeReuseAussage : Prop :=
  ∀ (s : ModuleState) (id : Nat) (successor : ModuleState),
    s.unloadModule id = .unloaded successor →
      s.canRetire id = true ∧ s.handlesBack id = true ∧
      (successor.module id).isNone ∧ successor.outstanding = s.outstanding ∧
      ∃ loaded ∈ s.modules, loaded.id = id ∧ ⟨loaded.authority.region, true⟩ ∈ successor.revoked

theorem unload_revokes_before_reuse : UnloadRevokesBeforeReuseAussage := by
  intro s id successor evaluated
  simp only [ModuleState.unloadModule] at evaluated
  cases hmodule : s.module id with
  | none => simp only [hmodule] at evaluated; cases evaluated
  | some loaded =>
    simp only [hmodule] at evaluated
    cases hcan : s.canRetire id
    · simp only [ModuleState.unloadModule, hmodule, hcan, Bool.false_eq_true, reduceIte] at evaluated
      cases evaluated
    · simp only [ModuleState.unloadModule, hmodule, hcan, Bool.true_eq_false, reduceIte] at evaluated
      cases evaluated
      have handlesBack : s.handlesBack id = true := by
        simp only [ModuleState.canRetire, Bool.and_eq_true] at hcan
        exact hcan.1.2
      refine ⟨rfl, handlesBack, ?_, rfl, ?_⟩
      · simp only [ModuleState.module]
        have hnone : List.find? (fun entry : LoadedModule => entry.id == id)
            (s.modules.filter (fun entry => entry.id != id)) = none := by
          apply List.find?_eq_none.mpr
          intro entry member equal
          have idsEqual : entry.id = id := beq_iff_eq.mp equal
          have refused := (List.mem_filter.mp member).2
          exact (bne_iff_ne.mp refused) idsEqual
        rw [hnone]
        rfl
      · have hfound : List.find? (fun entry : LoadedModule => entry.id == id) s.modules =
            some loaded := by
          simpa only [ModuleState.module] using hmodule
        have predicate : (fun entry : LoadedModule => entry.id == id) loaded = true :=
          List.find?_some (p := fun entry : LoadedModule => entry.id == id) hfound
        refine ⟨loaded, List.mem_of_find?_eq_some hfound,
          beq_iff_eq.mp predicate, ?_⟩
        simp only [List.mem_cons, eq_self]
        exact Or.inl trivial

def moduleLoadSampleInterface : Identifier :=
  keywordName 'i' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def moduleLoadSampleEntry : Identifier :=
  keywordName 'e' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def moduleLoadSampleOther : Identifier :=
  keywordName 'o' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def moduleLoadSampleRegion : CodeRegion := ⟨4096, 4096⟩
def moduleLoadSampleImage : ModuleImage :=
  ⟨[1, 2], moduleLoadSampleInterface, [0], [moduleLoadSampleEntry]⟩
def moduleLoadSampleState : ModuleState := ⟨[], [], [], [], 7⟩
def moduleLoadSampleLoaded : LoadedModule :=
  ⟨7, moduleLoadSampleImage, ⟨moduleLoadSampleRegion, true, false⟩,
    [⟨8, moduleLoadSampleEntry, 7⟩]⟩
def moduleLoadSampleLoadedState : ModuleState :=
  ⟨[moduleLoadSampleLoaded], [], [⟨7, 1, [0]⟩], [], 9⟩

/-- The loaded module with its handles back and no grace period yet. -/
def moduleLoadSampleRetiringState : ModuleState :=
  ⟨[moduleLoadSampleLoaded], [], [], [], 9⟩

/-- The retireable example is not hand-built: it is reached by beginning a grace period on a loaded
    module whose handles are back and then passing the single quiescent point. Both operations are
    exercised, and the resulting state can actually be unloaded. -/
def GraceReachableAussage : Prop :=
  (moduleLoadSampleRetiringState.beginGrace 7 1).passQuiescent 7 0 =
      moduleLoadSampleLoadedState ∧
    moduleLoadSampleLoadedState.canRetire 7 = true ∧
    (moduleLoadSampleLoadedState.unloadModule 7).state.isSome = true

theorem grace_reachable : GraceReachableAussage := by
  refine ⟨rfl, rfl, rfl⟩

def LoadSatisfiableAussage : Prop :=
  ∃ (successor : ModuleState) (handles : List ModuleHandle),
    moduleLoadSampleState.loadModule moduleLoadSampleRegion moduleLoadSampleInterface
      moduleLoadSampleImage false = .loaded successor handles ∧ handles.length = 1

theorem load_satisfiable : LoadSatisfiableAussage := by
  refine ⟨_, _, rfl, rfl⟩

def LoadMalformedSatisfiableAussage : Prop :=
  ∃ (other : Identifier),
    moduleLoadSampleState.loadModule moduleLoadSampleRegion other moduleLoadSampleImage false =
      .malformed

theorem load_malformed_satisfiable : LoadMalformedSatisfiableAussage := by
  refine ⟨moduleLoadSampleOther, ?_⟩
  rfl

def UnloadSatisfiableAussage : Prop :=
  ∃ (successor : ModuleState), moduleLoadSampleLoadedState.unloadModule 7 = .unloaded successor ∧
    (successor.module 7).isNone ∧ successor.revoked.length = 1

theorem unload_satisfiable : UnloadSatisfiableAussage := by
  refine ⟨_, rfl, ?_, rfl⟩
  simp only [ModuleState.module]
  have hnone : List.find? (fun entry : LoadedModule => entry.id == 7)
      (moduleLoadSampleLoadedState.modules.filter (fun entry => entry.id != 7)) = none := by
    apply List.find?_eq_none.mpr
    intro entry member equal
    have idsEqual : entry.id = 7 := beq_iff_eq.mp equal
    have refused := (List.mem_filter.mp member).2
    exact (bne_iff_ne.mp refused) idsEqual
  rw [hnone]
  rfl

def UnloadBusySatisfiableAussage : Prop :=
  ∃ (busyState : ModuleState),
    busyState.unloadModule 7 = .busy ∧ busyState.handlesBack 7 = false

theorem unload_busy_satisfiable : UnloadBusySatisfiableAussage := by
  refine ⟨{ moduleLoadSampleLoadedState with
    outstanding := [⟨8, moduleLoadSampleEntry, 7⟩] }, rfl, rfl⟩

def LoadUnloadAussage : Prop :=
  LoadMalformedElseUnchangedAussage ∧ LoadHandlesLinearAussage ∧
  UnloadRequiresHandlesBackAussage ∧ UnloadRevokesBeforeReuseAussage ∧
  GraceReachableAussage ∧
  LoadSatisfiableAussage ∧ LoadMalformedSatisfiableAussage ∧
  UnloadSatisfiableAussage ∧ UnloadBusySatisfiableAussage

theorem loadUnload_aussage : LoadUnloadAussage := by
  refine ⟨load_malformed_else_unchanged, load_handles_linear, unload_requires_handles_back,
    unload_revokes_before_reuse, grace_reachable, load_satisfiable, load_malformed_satisfiable,
    unload_satisfiable, unload_busy_satisfiable⟩

end Gabbro.Core.Ast.LowLevel.ModuleLoad
