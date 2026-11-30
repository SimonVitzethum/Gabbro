module

public import Core.Sicherheit.Base.Impl.System.Rules
public import Core.Sicherheit.Base.Impl.System.ToRef
public import Core.Sicherheit.Base.Impl.Satisfiable
public import Core.Sicherheit.Crypto.Syntax
public import Core.Sicherheit.Ref.Properties

/-
  Shared vocabulary of the security group. An allocation rule and a single-step rule each relate a
  source system, one emitted event and a successor system; every rule has one success event and one
  error event, so the case split is exhaustive. The error event leaves the state untouched, matching
  `SysStep.error`. The invisible-rule helpers below carry constructs whose success step emits no
  event and leaves the `Ref` projection unchanged. All states here are structure data, never axioms.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- A fresh allocation of `size` cells at `base` overlaps no live allocation. -/
def allocFresh (cells : Ref.Loc → Option Ref.Cell) (base size : Nat) : Prop :=
  ∀ b cell, cells b = some cell → cell.state = .live → b + cell.size ≤ base ∨ base + size ≤ b

theorem allocFresh_none (base size : Nat) : allocFresh (fun _ => none) base size := by
  intro b cell h
  cases h

/-- Replace only the shared state of a system. -/
def BaseSystem.withShared (s : BaseSystem) (sh : Shared) : BaseSystem := { s with shared := sh }

/-- The parameters of one key or nonce creation. -/
structure AllocSpec where
  ctx : Ref.Ctx
  loc : Ref.Loc
  label : Ref.Label
  kind : Ref.Kind
  purpose : Nat
  dur : Nat

/-- The reference step of an allocation. -/
def allocStep (o : AllocSpec) : Ref.Step :=
  .alloc o.ctx o.loc 1 o.label o.kind o.purpose o.dur

/-- An allocation succeeds exactly when its extent is fresh. -/
def allocCan (s : BaseSystem) (o : AllocSpec) : Prop :=
  allocFresh s.shared.cells o.loc 1

/-- The cell produced by an allocation; its generation increments an existing freed cell. -/
def allocCell (s : BaseSystem) (o : AllocSpec) : Ref.Cell :=
  { size := 1, owner := s.domain o.ctx,
    gen := (s.shared.cells o.loc).elim 0 (fun c => c.gen + 1),
    label := o.label, kind := o.kind, purpose := o.purpose, state := .live }

/-- The handle bound by an allocation. -/
def allocCap (s : BaseSystem) (o : AllocSpec) : Ref.Cap :=
  { loc := o.loc, gen := (allocCell s o).gen, write := true }

/-- Only cells, held handles and elapsed time change in an allocation. -/
def allocShared (s : BaseSystem) (o : AllocSpec) : Shared :=
  { s.shared with
    cells := Ref.upd s.shared.cells o.loc (some (allocCell s o))
    held := Ref.upd s.shared.held o.ctx (allocCap s o :: s.shared.held o.ctx)
    elapsed := Ref.upd s.shared.elapsed (s.domain o.ctx) (s.shared.elapsed (s.domain o.ctx) + o.dur) }

/-- The successor system of an allocation. -/
def allocApply (s : BaseSystem) (o : AllocSpec) : BaseSystem := s.withShared (allocShared s o)

/-- Allocating over a live cell is an access without a handle to that cell. -/
def allocError : ErrorKind := .accessWithoutHandle

/-- One allocation relation: success event, error event, and no third event. -/
def allocRel (s : BaseSystem) (o : AllocSpec) : Option BaseEvent → BaseSystem → Prop
  | some (.ref st), t => st = allocStep o ∧ allocCan s o ∧ t = allocApply s o
  | some (.error k), t => k = allocError ∧ ¬ allocCan s o ∧ t = s
  | none, _ => False

/-- The allocation rule of a group that selects the allowed specifications. -/
def allocRule (spec : AllocSpec → Prop) : GroupRule :=
  fun s e t => ∃ o, spec o ∧ allocRel s o e t

/-- The projection after an allocation is exactly the reference step applied to the projection. -/
def AllocToRefAussage (spec : AllocSpec → Prop) : Prop :=
  ∀ (s : BaseSystem) (o : AllocSpec), spec o → allocCan s o →
    (allocApply s o).toRef = Ref.Step.apply s.toRef (allocStep o) ∧
    memorySafeAt s.toRef (allocStep o) ∧ cryptoHygienicAt s.toRef (allocStep o)

theorem allocToRef (spec : AllocSpec → Prop) : AllocToRefAussage spec := by
  intro s o hspec hcan
  constructor
  · rfl
  constructor
  · simpa only [memorySafeAt, allocStep, allocCan, allocFresh, BaseSystem.toRef] using hcan
  · simp only [cryptoHygienicAt, allocStep]

/-- The error event occurs exactly when the allocation's precondition fails. -/
def AllocErrorIffAussage (spec : AllocSpec → Prop) : Prop :=
  ∀ (s : BaseSystem) (o : AllocSpec), spec o →
    (allocRel s o (some (.error allocError)) s ↔ ¬ allocCan s o) ∧
    (allocRel s o (some (.ref (allocStep o))) (allocApply s o) ↔ allocCan s o) ∧
    (∀ (e : Option BaseEvent) (t : BaseSystem),
      e ≠ some (.ref (allocStep o)) → e ≠ some (.error allocError) → ¬ allocRel s o e t)

theorem allocErrorIff (spec : AllocSpec → Prop) : AllocErrorIffAussage spec := by
  intro s o hspec
  constructor
  · simp only [allocRel, true_and, and_true]
  constructor
  · simp only [allocRel, true_and, and_true]
  · intro e t h1 h2
    cases e with
    | none => simp only [allocRel, not_false_eq_true]
    | some ev =>
        cases ev with
        | ref st =>
            intro h
            exact h1 (by rw [h.1])
        | error k =>
            intro h
            exact h2 (by rw [h.1])

/-- An allocation changes only cells, held handles and elapsed time. -/
def AllocFrameAussage : Prop :=
  ∀ (s : BaseSystem) (o : AllocSpec),
    let t := allocApply s o
    t.contexts = s.contexts ∧ t.domain = s.domain ∧ t.status = s.status ∧
    t.shared.word = s.shared.word ∧ t.shared.events = s.shared.events ∧
    t.shared.answered = s.shared.answered ∧ t.shared.ended = s.shared.ended ∧
    t.shared.noncesSeen = s.shared.noncesSeen ∧
    t.shared.lockOwner = s.shared.lockOwner ∧ t.shared.lockQueue = s.shared.lockQueue ∧
    t.shared.questions = s.shared.questions ∧ t.shared.devices = s.shared.devices ∧
    t.shared.coreOf = s.shared.coreOf

theorem allocFrame : AllocFrameAussage := by
  intro s o
  simp only [allocApply, BaseSystem.withShared, allocShared, and_self, true_and, and_true]

/-- A fresh allocation next to one whose extent is disjoint and already fresh. -/
theorem allocCan_next (s : BaseSystem) (o o' : AllocSpec) (hcan : allocCan s o')
    (hfar : o.loc + 1 ≤ o'.loc ∨ o'.loc + 1 ≤ o.loc) : allocCan (allocApply s o) o' := by
  intro b cell hb hlive
  by_cases hsame : b = o.loc
  · subst b
    simp only [allocApply, BaseSystem.withShared, allocShared, Ref.upd, if_pos rfl] at hb
    injection hb with hcell
    subst cell
    simpa only [allocCell] using hfar
  · simp only [allocApply, BaseSystem.withShared, allocShared, Ref.upd, if_neg hsame] at hb
    exact hcan b cell hb hlive

/-- A generic single-step relation for rules with one success and one error event. -/
def SingleStepRel (α : Type) (mkStep : α → Ref.Step) (mkApply : BaseSystem → α → BaseSystem)
    (can : BaseSystem → α → Prop) (err : ErrorKind) (s : BaseSystem) (o : α) :
    Option BaseEvent → BaseSystem → Prop
  | some (.ref st), t => st = mkStep o ∧ can s o ∧ t = mkApply s o
  | some (.error k), t => k = err ∧ ¬ can s o ∧ t = s
  | none, _ => False

/-- The exhaustive case split of a generic single-step relation. -/
def SingleStepErrorIffAussage (α : Type) (mkStep : α → Ref.Step)
    (mkApply : BaseSystem → α → BaseSystem) (can : BaseSystem → α → Prop) (err : ErrorKind) : Prop :=
  ∀ (s : BaseSystem) (o : α),
    (SingleStepRel α mkStep mkApply can err s o (some (.error err)) s ↔ ¬ can s o) ∧
    (SingleStepRel α mkStep mkApply can err s o (some (.ref (mkStep o))) (mkApply s o) ↔ can s o) ∧
    (∀ (e : Option BaseEvent) (t : BaseSystem),
      e ≠ some (.ref (mkStep o)) → e ≠ some (.error err) →
        ¬ SingleStepRel α mkStep mkApply can err s o e t)

theorem singleStepErrorIff (α : Type) (mkStep : α → Ref.Step)
    (mkApply : BaseSystem → α → BaseSystem) (can : BaseSystem → α → Prop) (err : ErrorKind) :
    SingleStepErrorIffAussage α mkStep mkApply can err := by
  intro s o
  constructor
  · simp only [SingleStepRel, true_and, and_true]
  constructor
  · simp only [SingleStepRel, true_and, and_true]
  · intro e t h1 h2
    cases e with
    | none => simp only [SingleStepRel, not_false_eq_true]
    | some ev =>
        cases ev with
        | ref st =>
            intro h
            exact h1 (by rw [h.1])
        | error k =>
            intro h
            exact h2 (by rw [h.1])

/-- The parameters of an access used by measurement or erasure. -/
structure AccessOp where
  ctx : Ref.Ctx
  via : Ref.Cap
  read : Bool
  value : Nat
  dur : Nat

/-- The value recorded by an access: a read observes memory, a write stores the given value. -/
def accessValue (s : BaseSystem) (op : AccessOp) : Nat :=
  if op.read then s.shared.word op.via.loc else op.value

/-- The event recorded by an access. -/
def accessEvent (s : BaseSystem) (op : AccessOp) : Ref.Event :=
  ⟨op.ctx, if op.read then .read else .write, op.via.loc, .sc, accessValue s op, none⟩

def accessStep (s : BaseSystem) (op : AccessOp) : Ref.Step :=
  .access op.ctx op.via (accessEvent s op) none op.dur

/-- An access needs a live cell through a held handle of its generation, not a key, with extent and right. -/
def accessCan (s : BaseSystem) (op : AccessOp) : Prop :=
  ∃ cell, s.toRef.cells op.via.loc = some cell ∧ op.via ∈ s.toRef.held op.ctx ∧
    cell.state = .live ∧ op.via.gen = cell.gen ∧ cell.kind ≠ .key ∧ 0 < cell.size ∧
    (op.read = true ∨ op.via.write = true)

def accessShared (s : BaseSystem) (op : AccessOp) : Shared :=
  { s.shared with
    events := s.shared.events ++ [accessEvent s op]
    word := if op.read then s.shared.word else Ref.upd s.shared.word op.via.loc (accessValue s op)
    elapsed := Ref.upd s.shared.elapsed (s.domain op.ctx) (s.shared.elapsed (s.domain op.ctx) + op.dur) }

def accessApply (s : BaseSystem) (op : AccessOp) : BaseSystem := s.withShared (accessShared s op)

def accessError : ErrorKind := .accessWithoutHandle

def accessRel (s : BaseSystem) (op : AccessOp) : Option BaseEvent → BaseSystem → Prop
  | some (.ref st), t => st = accessStep s op ∧ accessCan s op ∧ t = accessApply s op
  | some (.error k), t => k = accessError ∧ ¬ accessCan s op ∧ t = s
  | none, _ => False

/-- The reference step of an admitted access satisfies the projection and the trace properties. -/
def AccessToRefAussage : Prop :=
  ∀ (s : BaseSystem) (op : AccessOp), accessCan s op →
    (accessApply s op).toRef = Ref.Step.apply s.toRef (accessStep s op) ∧
    cryptoHygienicAt s.toRef (accessStep s op) ∧ memorySafeAt s.toRef (accessStep s op)

theorem accessToRef : AccessToRefAussage := by
  intro s op hcan
  rcases hcan with ⟨cell, hcell, hheld, hlive, hgen, hkind, hsize, hright⟩
  constructor
  · cases hread : op.read <;>
      simp only [accessApply, BaseSystem.withShared, accessShared, accessStep, accessEvent,
        accessValue, BaseSystem.toRef, Step.apply, State.charge, hread, reduceCtorEq] <;> try rfl
  constructor
  · simp only [accessStep, cryptoHygienicAt]
    intro cell' hcell'
    rw [hcell] at hcell'
    injection hcell' with heq
    cases heq
    exact hkind
  · have himp : (accessEvent s op).kind.writes = true → op.via.write = true := by
      cases hread : op.read with
      | false =>
          rw [hread] at hright
          intro hwrite
          cases hright with
          | inl h => cases h
          | inr h => exact h
      | true =>
          intro hwrite
          simp only [accessEvent, hread, AccessKind.writes, reduceCtorEq] at hwrite
          cases hwrite
    simp only [accessStep, memorySafeAt]
    refine ⟨⟨hheld, ⟨cell, hcell, hlive, hgen⟩⟩, ?_⟩
    refine ⟨cell, hcell, le_rfl, Nat.lt_add_of_pos_right hsize, himp⟩

/-- The error event of an access occurs exactly when its precondition fails. -/
def AccessErrorIffAussage : Prop :=
  ∀ (s : BaseSystem) (op : AccessOp),
    (accessRel s op (some (.error accessError)) s ↔ ¬ accessCan s op) ∧
    (accessRel s op (some (.ref (accessStep s op))) (accessApply s op) ↔ accessCan s op) ∧
    (∀ (e : Option BaseEvent) (t : BaseSystem),
      e ≠ some (.ref (accessStep s op)) → e ≠ some (.error accessError) → ¬ accessRel s op e t)

theorem accessErrorIff : AccessErrorIffAussage := by
  intro s op
  constructor
  · constructor
    · intro h
      exact h.2.1
    · intro h
      exact ⟨rfl, h, rfl⟩
  constructor
  · constructor
    · intro h
      exact h.2.1
    · intro h
      exact ⟨rfl, h, rfl⟩
  · intro e t h1 h2
    cases e with
    | none => simp only [accessRel, not_false_eq_true]
    | some ev =>
        cases ev with
        | ref st =>
            intro h
            exact h1 (by rw [h.1])
        | error k =>
            intro h
            exact h2 (by rw [h.1])

/-- An access changes only the word, the event log and elapsed time. -/
def AccessFrameAussage : Prop :=
  ∀ (s : BaseSystem) (op : AccessOp),
    let t := accessApply s op
    t.contexts = s.contexts ∧ t.domain = s.domain ∧ t.status = s.status ∧
    t.shared.cells = s.shared.cells ∧ t.shared.held = s.shared.held ∧
    t.shared.answered = s.shared.answered ∧ t.shared.ended = s.shared.ended ∧
    t.shared.noncesSeen = s.shared.noncesSeen ∧
    t.shared.lockOwner = s.shared.lockOwner ∧ t.shared.lockQueue = s.shared.lockQueue ∧
    t.shared.questions = s.shared.questions ∧ t.shared.devices = s.shared.devices ∧
    t.shared.coreOf = s.shared.coreOf

theorem accessFrame : AccessFrameAussage := by
  intro s op
  simp only [accessApply, BaseSystem.withShared, accessShared, and_self, true_and, and_true]

/-- The start system of the group runs: two contexts over an empty shared state. -/
def groupStart : BaseSystem :=
  let a := (BaseSystem.empty (fun c => c)).withContext 0 c0
  a.withContext 1 c0

theorem allocCap_held (s : BaseSystem) (o : AllocSpec) :
    allocCap s o ∈ (allocApply s o).toRef.held o.ctx := by
  simp only [allocApply, BaseSystem.withShared, allocShared, BaseSystem.toRef, Ref.upd,
    if_pos rfl, if_true, if_false, List.mem_cons, true_or, or_true, false_or, and_true, true_and]

theorem allocHeld_other (s : BaseSystem) (o : AllocSpec) (c : Ref.Ctx) (hc : c ≠ o.ctx) :
    (allocApply s o).toRef.held c = s.toRef.held c := by
  simp only [allocApply, BaseSystem.withShared, allocShared, BaseSystem.toRef, Ref.upd,
    if_neg hc, if_true, if_false]

theorem allocCells_self (s : BaseSystem) (o : AllocSpec) :
    (allocApply s o).toRef.cells o.loc = some (allocCell s o) := by
  simp only [allocApply, BaseSystem.withShared, allocShared, BaseSystem.toRef, Ref.upd, if_pos rfl, if_true]

theorem allocCells_other (s : BaseSystem) (o : AllocSpec) (l : Ref.Loc) (hl : l ≠ o.loc) :
    (allocApply s o).toRef.cells l = s.toRef.cells l := by
  simp only [allocApply, BaseSystem.withShared, allocShared, BaseSystem.toRef, Ref.upd, if_neg hl]

/-- A shared state with one live non-key cell held by the second context. -/
def accessTestShared : Shared where
  cells := fun l => match l with
    | 200 => some ⟨1, 1, 0, 0, .nonce, 0, .live⟩
    | _ => none
  word := fun _ => 0
  held := fun c => match c with
    | 1 => [⟨200, 0, true⟩]
    | _ => []
  events := []
  answered := []
  elapsed := fun _ => 0
  noncesSeen := []
  ended := fun _ => false
  lockOwner := fun _ => none
  lockQueue := fun _ => []
  questions := []
  devices := fun _ => 0
  coreOf := fun c => c

def accessTestStart : BaseSystem := { groupStart with shared := accessTestShared }

/-- The concrete operations used by the group runs. -/
def keyCreateOp0 : AllocSpec := ⟨0, 100, 1, .key, 7, 0⟩
def nonceCreateOp0 : AllocSpec := ⟨1, 200, 0, .nonce, 0, 0⟩
def measureOp0 : AccessOp := ⟨1, ⟨200, 0, true⟩, true, 0, 0⟩
def eraseOp0 : AccessOp := ⟨1, ⟨200, 0, true⟩, false, 0, 0⟩

theorem accessCan_measure : accessCan accessTestStart measureOp0 := by
  unfold accessCan
  dsimp [measureOp0, accessTestStart, accessTestShared, BaseSystem.toRef]
  refine ⟨⟨1, 1, 0, 0, .nonce, 0, .live⟩, rfl, by decide, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact Or.inl rfl

theorem accessCan_erase : accessCan accessTestStart eraseOp0 := by
  unfold accessCan
  dsimp [eraseOp0, accessTestStart, accessTestShared, BaseSystem.toRef]
  refine ⟨⟨1, 1, 0, 0, .nonce, 0, .live⟩, rfl, by decide, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact Or.inr rfl

theorem accessCan_erfuellbar : ∃ (s : BaseSystem) (op : AccessOp), accessCan s op :=
  ⟨accessTestStart, measureOp0, accessCan_measure⟩

end Gabbro.Core.Base.Impl

namespace Gabbro.Core.Base.Impl.Group

/-- A rule whose success step is invisible to `Ref`: no event and a state with an unchanged
    projection. The error step emits `kind` and leaves the state untouched. -/
def invisibleRule (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) : GroupRule := fun s e t =>
  (ok s ∧ e = none ∧ t = after s) ∨ (¬ ok s ∧ e = some (.error kind) ∧ t = s)

/-- The common obligations of an invisible rule: success/error decomposition, completeness of the
    error case, unchanged projection and a caller-supplied frame predicate for the success step. -/
def InvisibleAussage (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (frameP : BaseSystem → BaseSystem → Prop) : Prop :=
  (∀ s e t, invisibleRule ok after kind s e t →
      (ok s ∧ e = none ∧ t = after s) ∨ (¬ ok s ∧ e = some (.error kind) ∧ t = s)) ∧
  (∀ s t, invisibleRule ok after kind s (some (.error kind)) t ↔ t = s ∧ ¬ ok s) ∧
  (∀ s e t, invisibleRule ok after kind s e t → BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) ∧
  (∀ s t, invisibleRule ok after kind s none t → frameP s t)

/-- The proof of the common obligations from an unchanged-projection and a frame premise. -/
theorem invisibleAussage (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (frameP : BaseSystem → BaseSystem → Prop)
    (hafter : ∀ s, (after s).toRef = s.toRef) (hframe : ∀ s, frameP s (after s)) :
    InvisibleAussage ok after kind frameP := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e t h
    exact h
  · intro s t
    constructor
    · intro h
      rcases h with h | h
      · cases h.2.1
      · exact ⟨h.2.2, h.1⟩
    · intro h
      exact Or.inr ⟨h.2, rfl, h.1⟩
  · intro s e t h
    rcases h with h | h
    · rw [h.2.1]
      constructor
      · rfl
      · rw [h.2.2, hafter]
    · rw [h.2.1]
      constructor
      · rfl
      · rw [h.2.2]
  · intro s t h
    rcases h with h | h
    · rw [h.2.2]
      exact hframe s
    · cases h.2.1

/-- The error case of an invisible rule is complete: an error event occurs exactly when the success
    precondition fails. -/
theorem invisibleRule_error_iff (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (s t : BaseSystem) :
    invisibleRule ok after kind s (some (.error kind)) t ↔ t = s ∧ ¬ ok s := by
  constructor
  · intro h
    rcases h with h | h
    · cases h.2.1
    · exact ⟨h.2.2, h.1⟩
  · intro h
    exact Or.inr ⟨h.2, rfl, h.1⟩

/-- Both outcomes of an invisible rule are invisible to `Ref` and keep the projection. -/
theorem invisibleRule_toRef (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (hafter : ∀ s, (after s).toRef = s.toRef) (s t : BaseSystem)
    (e : Option BaseEvent) (h : invisibleRule ok after kind s e t) :
    BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef := by
  rcases h with h | h
  · rw [h.2.1]
    exact ⟨rfl, by rw [h.2.2, hafter]⟩
  · rw [h.2.1]
    exact ⟨rfl, by rw [h.2.2]⟩

/-- A successful invisible step obeys the caller's frame predicate. -/
theorem invisibleRule_frame (ok : BaseSystem → Prop) (after : BaseSystem → BaseSystem)
    (kind : ErrorKind) (frameP : BaseSystem → BaseSystem → Prop)
    (hframe : ∀ s, frameP s (after s)) (s t : BaseSystem)
    (h : invisibleRule ok after kind s none t) : frameP s t := by
  rcases h with h | h
  · rw [h.2.2]
    exact hframe s
  · cases h.2.1

end Gabbro.Core.Base.Impl.Group
