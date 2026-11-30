module

public import Core.Sicherheit.Base.Impl.System.ToRef
public import Core.Sicherheit.Base.Impl.Config
public import Core.Sicherheit.Ref.Properties

/-
  Shared vocabulary for the external group's system rules. A rule has one success branch and one
  error branch: the success emits a reference step (or no event at all when the construct has no
  reference counterpart) and applies exactly that step to the `toRef` projection; the error emits
  one of the five PERFECT-MODEL §3.5 error kinds with the state unchanged. `ruleFrom` is structure
  data, never an assumed rule, so the case split is complete by construction: there is no third branch.

  Constructs whose state is absent from `Ref.State` and `Shared` (declared execution states,
  declared entries, interrupts, core assignment, protection rights) use a silent success event and
  are reported to the lead as a precise reference-extension gap in the report.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

open Gabbro.Core.Ref

/-- A context can take a group step when it exists and still runs. -/
def Active (s : BaseSystem) (c : Ref.Ctx) : Prop :=
  s.contexts c ≠ none ∧ s.status c = .running

/-- The range at `base` of size `size` overlaps no live allocation. -/
def FreeAt (s : BaseSystem) (base size : Nat) : Prop :=
  ∀ b cell, s.shared.cells b = some cell → cell.state = .live →
    b + cell.size ≤ base ∨ base + size ≤ b

/-- A flush of `base` is on record as an SC event at `base`. -/
def FlushedAt (s : BaseSystem) (base : Nat) : Prop :=
  ∃ ev ∈ s.shared.events, ev.loc = base ∧ ev.order = .sc

/-- A space may be reused: no live allocation overlaps it, and a previously mapped space was
    flushed first. The second conjunct is the flush-before-reuse obligation of the address space. -/
def ReusableAt (s : BaseSystem) (base size : Nat) : Prop :=
  FreeAt s base size ∧
    (∀ cell, s.shared.cells base = some cell → cell.state = .freed → FlushedAt s base)

/-- The event recording a flush of `base` as an SC read; no word is changed by a read. -/
def flushEvent (c : Ref.Ctx) (base : Nat) : Ref.Event :=
  { ctx := c, kind := .read, loc := base, order := .sc, value := 0, rf := none }

/-- Apply a reference step to a system the way the reference machine applies it to the projection.
    The system-only fields (locks, questions, devices, core assignment, scheduling status) stay put. -/
def applyStep (s : BaseSystem) (step : Ref.Step) : BaseSystem :=
  let rs := s.toRef
  let rs' := Ref.Step.apply rs step
  { s with
    domain := rs'.dom
    shared :=
      { s.shared with
        cells := rs'.cells
        word := rs'.word
        held := rs'.held
        events := rs'.events
        answered := rs'.answered
        elapsed := rs'.elapsed
        noncesSeen := rs'.noncesSeen
        ended := rs'.ended
        locks := rs'.locks
        refLockQueue := rs'.lockQueue
        asked := rs'.asked
        status := rs'.status
        refCoreOf := rs'.coreOf
        durable := rs'.durable
        devPhase := rs'.devPhase
        declared := rs'.declared
        groupMembers := rs'.groupMembers
        barriersReached := rs'.barriersReached } }

theorem applyStep_toRef (s : BaseSystem) (step : Ref.Step) :
    (applyStep s step).toRef = Ref.Step.apply s.toRef step := by
  rfl

/-- Everything a group step is allowed to leave alone in `Shared`. -/
def Frame (s t : BaseSystem) : Prop :=
  t.contexts = s.contexts ∧ t.status = s.status ∧
    t.shared.lockOwner = s.shared.lockOwner ∧
    t.shared.lockQueue = s.shared.lockQueue ∧
    t.shared.questions = s.shared.questions ∧
    t.shared.devices = s.shared.devices ∧
    t.shared.coreOf = s.shared.coreOf

theorem frame_refl (s : BaseSystem) : Frame s s := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem applyStep_frame (s : BaseSystem) (step : Ref.Step) : Frame s (applyStep s step) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem applyStep_active (s : BaseSystem) (step : Ref.Step) (c : Ref.Ctx)
    (h : Active s c) : Active (applyStep s step) c := by
  have hf := applyStep_frame s step
  constructor
  · rw [hf.1]
    exact h.1
  · rw [hf.2.1]
    exact h.2

theorem applyStep_coreOf (s : BaseSystem) (step : Ref.Step) (c : Ref.Ctx) :
    (applyStep s step).shared.coreOf c = s.shared.coreOf c := by
  rfl

/-- One rule with exactly one success and one error branch. -/
def ruleFrom (P : BaseSystem → Prop) (mstep : Option Ref.Step)
    (F : BaseSystem → BaseSystem) (k : ErrorKind) : GroupRule :=
  fun s e t =>
    (P s ∧ e = Option.map BaseEvent.ref mstep ∧ t = F s) ∨
      (¬ P s ∧ e = some (BaseEvent.error k) ∧ t = s)

theorem ruleFrom_error_iff (P : BaseSystem → Prop) (mstep : Option Ref.Step)
    (F : BaseSystem → BaseSystem) (k k' : ErrorKind) (s t : BaseSystem) :
    ruleFrom P mstep F k s (some (BaseEvent.error k')) t ↔ ¬ P s ∧ t = s ∧ k' = k := by
  constructor
  · intro h
    rcases h with ⟨hP, he, ht⟩ | ⟨hnot, he, ht⟩
    · cases mstep with
      | none => cases he
      | some step =>
          simp only [Option.map_some] at he
          cases he
    · cases he
      exact ⟨hnot, ht, rfl⟩
  · rintro ⟨hnot, ht, hk⟩
    subst k'
    exact Or.inr ⟨hnot, rfl, ht⟩

/-- The reference guarantees affected by the steps of this group. -/
def RefGuarantees (s : Ref.State) (step : Ref.Step) : Prop :=
  Ref.memorySafeAt s step ∧ Ref.toctouFreeAt s step ∧ Ref.leakFreeAt s step ∧
    Ref.noDownFlowAt s step ∧ Ref.cryptoHygienicAt s step ∧ Ref.erasureAt s step ∧
    Ref.confinementAt s step

theorem allocGuarantees (s : Ref.State) (c base size label dur : Nat)
    (hm : Ref.memorySafeAt s (Ref.Step.alloc c base size label .data 0 dur)) :
    RefGuarantees s (Ref.Step.alloc c base size label .data 0 dur) := by
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Ref.toctouFreeAt]
  · simp only [Ref.leakFreeAt]
  · simp only [Ref.noDownFlowAt]
  · simp only [Ref.cryptoHygienicAt]
  · simp only [Ref.erasureAt]
  · simp only [Ref.confinementAt]

theorem freeGuarantees (s : Ref.State) (c : Ref.Ctx) (via : Ref.Cap) (dur : Nat)
    (hm : Ref.memorySafeAt s (Ref.Step.free c via dur)) :
    RefGuarantees s (Ref.Step.free c via dur) := by
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Ref.toctouFreeAt]
  · simp only [Ref.leakFreeAt]
  · simp only [Ref.noDownFlowAt]
  · simp only [Ref.cryptoHygienicAt]
  · simp only [Ref.erasureAt]
  · simp only [Ref.confinementAt]

theorem accessGuarantees (s : Ref.State) (c : Ref.Ctx) (via : Ref.Cap)
    (ev : Ref.Event) (dur : Nat)
    (hm : Ref.memorySafeAt s (Ref.Step.access c via ev none dur))
    (hkey : ∀ cell, s.cells via.loc = some cell → cell.kind ≠ .key) :
    RefGuarantees s (Ref.Step.access c via ev none dur) := by
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Ref.toctouFreeAt]
  · simp only [Ref.leakFreeAt]
  · simp only [Ref.noDownFlowAt]
  · exact hkey
  · simp only [Ref.erasureAt]
  · simp only [Ref.confinementAt]

/-- The complete case split of a rule whose success branch emits a reference step. -/
def StepRuleCase {α : Type} (P : BaseSystem → α → Prop) (step : α → Ref.Step)
    (rule : GroupRule) : Prop :=
  ∀ s t e, rule s e t →
    (∃ p : α, P s p ∧ t.toRef = Ref.Step.apply s.toRef (step p) ∧
      e = some (.ref (step p)) ∧ RefGuarantees s.toRef (step p)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem stepRule_case {α : Type} {P : BaseSystem → α → Prop} {step : α → Ref.Step}
    {k : ErrorKind} {rule : GroupRule}
    (hg : ∀ p s, P s p → RefGuarantees s.toRef (step p))
    (h : ∀ s e t, rule s e t ↔
      ∃ p : α, ruleFrom (fun u => P u p) (some (step p))
        (fun u => applyStep u (step p)) k s e t) :
    StepRuleCase P step rule := by
  intro s t e hr
  rcases (h s e t).mp hr with ⟨p, hp⟩
  rcases hp with ⟨hP, he, ht⟩ | ⟨hnot, he, ht⟩
  · left
    refine ⟨p, hP, ?_, ?_, hg p s hP⟩
    · rw [ht]
      exact applyStep_toRef s (step p)
    · simpa only [Option.map_some] using he
  · right
    exact ⟨k, he, ht⟩

/-- The complete case split of a rule whose success branch emits no event. -/
def SilentRuleCase {α : Type} (P : BaseSystem → α → Prop) (rule : GroupRule) : Prop :=
  ∀ s t e, rule s e t →
    (∃ p : α, P s p ∧ t = s ∧ e = none) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem silentRule_case {α : Type} {P : BaseSystem → α → Prop} {k : ErrorKind}
    {rule : GroupRule}
    (h : ∀ s e t, rule s e t ↔
      ∃ p : α, ruleFrom (fun u => P u p) none (fun u => u) k s e t) :
    SilentRuleCase P rule := by
  intro s t e hr
  rcases (h s e t).mp hr with ⟨p, hp⟩
  rcases hp with ⟨hP, he, ht⟩ | ⟨hnot, he, ht⟩
  · left
    refine ⟨p, hP, ht, ?_⟩
    simpa only [Option.map_none] using he
  · right
    exact ⟨k, he, ht⟩

/-- Error completeness: an error event occurs exactly when the success premise fails. -/
def RuleErrorIff {α : Type} (P : BaseSystem → α → Prop) (k : ErrorKind)
    (rule : GroupRule) : Prop :=
  ∀ s t k', rule s (some (.error k')) t ↔
    ∃ p : α, ¬ P s p ∧ t = s ∧ k' = k

theorem stepRule_errorIff {α : Type} {P : BaseSystem → α → Prop} {step : α → Ref.Step}
    {k : ErrorKind} {rule : GroupRule}
    (h : ∀ s e t, rule s e t ↔
      ∃ p : α, ruleFrom (fun u => P u p) (some (step p))
        (fun u => applyStep u (step p)) k s e t) : RuleErrorIff P k rule := by
  intro s t k'
  constructor
  · intro hr
    rcases (h s (some (.error k')) t).mp hr with ⟨p, hp⟩
    rcases hp with ⟨hP, he, ht⟩ | ⟨hnot, he, ht⟩
    · simp only [Option.map_some] at he
      cases he
    · refine ⟨p, hnot, ht, ?_⟩
      cases he
      rfl
  · rintro ⟨p, hnot, ht, hk⟩
    subst k'
    exact (h s (some (.error k)) t).mpr ⟨p, Or.inr ⟨hnot, rfl, ht⟩⟩

theorem silentRule_errorIff {α : Type} {P : BaseSystem → α → Prop} {k : ErrorKind}
    {rule : GroupRule}
    (h : ∀ s e t, rule s e t ↔
      ∃ p : α, ruleFrom (fun u => P u p) none (fun u => u) k s e t) :
    RuleErrorIff P k rule := by
  intro s t k'
  constructor
  · intro hr
    rcases (h s (some (.error k')) t).mp hr with ⟨p, hp⟩
    rcases hp with ⟨hP, he, ht⟩ | ⟨hnot, he, ht⟩
    · simp only [Option.map_none] at he
      cases he
    · refine ⟨p, hnot, ht, ?_⟩
      cases he
      rfl
  · rintro ⟨p, hnot, ht, hk⟩
    subst k'
    exact (h s (some (.error k)) t).mpr ⟨p, Or.inr ⟨hnot, rfl, ht⟩⟩

/-- Frame: only the reference-mirrored part of `Shared` may change. -/
def RuleFrame (rule : GroupRule) : Prop :=
  ∀ s e t, rule s e t → Frame s t

theorem stepRule_frame {α : Type} {P : BaseSystem → α → Prop} {step : α → Ref.Step}
    {k : ErrorKind} {rule : GroupRule}
    (h : ∀ s e t, rule s e t ↔
      ∃ p : α, ruleFrom (fun u => P u p) (some (step p))
        (fun u => applyStep u (step p)) k s e t) : RuleFrame rule := by
  intro s e t hr
  rcases (h s e t).mp hr with ⟨p, hp⟩
  rcases hp with ⟨_, _, ht⟩ | ⟨_, _, ht⟩
  · rw [ht]
    exact applyStep_frame s (step p)
  · rw [ht]
    exact frame_refl s

theorem silentRule_frame {α : Type} {P : BaseSystem → α → Prop} {k : ErrorKind}
    {rule : GroupRule}
    (h : ∀ s e t, rule s e t ↔
      ∃ p : α, ruleFrom (fun u => P u p) none (fun u => u) k s e t) : RuleFrame rule := by
  intro s e t hr
  rcases (h s e t).mp hr with ⟨p, hp⟩
  rcases hp with ⟨_, _, ht⟩ | ⟨_, _, ht⟩
  · rw [ht]
    exact frame_refl s
  · rw [ht]
    exact frame_refl s

end Gabbro.Core.Base.Impl.Group
