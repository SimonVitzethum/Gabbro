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
  `SysStep.error`. All states here are structure data, never axioms.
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

/-- The start system of the group runs: two contexts over an empty shared state. -/
def groupStart : BaseSystem :=
  let a := (BaseSystem.empty (fun c => c)).withContext 0 c0
  a.withContext 1 c0

/-- The concrete operations used by the group runs. -/
def keyCreateOp0 : AllocSpec := ⟨0, 100, 1, .key, 7, 0⟩
def nonceCreateOp0 : AllocSpec := ⟨1, 200, 0, .nonce, 0, 0⟩

end Gabbro.Core.Base.Impl
