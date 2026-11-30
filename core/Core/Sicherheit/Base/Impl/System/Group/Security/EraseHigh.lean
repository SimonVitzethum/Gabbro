module

public import Core.Sicherheit.Base.Impl.System.Group.Security.Common
public import Core.Sicherheit.Base.Impl.System.Group.CommonRef

/-
  The `eraseHigh` rule. At the end of a high value's lifetime its storage is erased with
  `Ref.Step.erase`; the step is admitted through a live handle and satisfies the reference memory
  safety guarantee, which for an erase is exactly `Ref.Usable`. Register and stack slots remain
  outside `Shared` and `Ref.State` and are not invented here.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- Erasure is a zero write through a live handle. -/
def eraseHighSpec (op : AccessOp) : Prop := op.read = false ∧ op.value = 0

/-- The reference step of an erasure. -/
def eraseStep (op : AccessOp) : Ref.Step := Ref.Step.erase op.ctx op.via

/-- Erasure clears the cell of a held handle. -/
def eraseApply (s : BaseSystem) (op : AccessOp) : BaseSystem := applyStep s (eraseStep op)

def eraseHighRule : GroupRule := fun s e t =>
  ∃ op, eraseHighSpec op ∧ ruleFrom (fun u => accessCan u op) (some (eraseStep op))
    (fun u => eraseApply u op) ErrorKind.accessWithoutHandle s e t

def eraseHighRules (r : GroupRules) : GroupRules := { r with eraseHigh := eraseHighRule }

/-- A successful erasure projects onto its `Ref` application and satisfies the memory safety and
    common trace guarantees; an error changes nothing. -/
def EraseHighAussage : Prop :=
  ∀ s e t, eraseHighRule s e t →
    (∃ op : AccessOp, eraseHighSpec op ∧ accessCan s op ∧
      e = some (.ref (eraseStep op)) ∧ t.toRef = Ref.Step.apply s.toRef (eraseStep op) ∧
      RefGuarantees s.toRef (eraseStep op)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem eraseHighToRef : EraseHighAussage := by
  intro s e t hr
  rcases hr with ⟨op, hspec, hp | hp⟩
  · rcases hp with ⟨hcan, he, ht⟩
    left
    refine ⟨op, hspec, hcan, ?_, ?_, ?_⟩
    · simpa only [Option.map_some] using he
    · rw [ht]
      exact applyStep_toRef s (eraseStep op)
    · rcases hcan with ⟨cell, hcell, hheld, hlive, hgen, _, _, _⟩
      simp only [eraseStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
        Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt]
      exact ⟨⟨hheld, cell, hcell, hlive, hgen⟩, True.intro, True.intro, True.intro, True.intro,
        True.intro, True.intro⟩
  · exact Or.inr ⟨ErrorKind.accessWithoutHandle, hp.2.1, hp.2.2⟩

/-- The erasure error occurs exactly when the access precondition fails. -/
def EraseHighErrorIffAussage : Prop :=
  ∀ s t, eraseHighRule s (some (.error ErrorKind.accessWithoutHandle)) t ↔
    ∃ op, eraseHighSpec op ∧ ¬ accessCan s op ∧ t = s

theorem eraseHighErrorIff : EraseHighErrorIffAussage := by
  intro s t
  constructor
  · intro hr
    rcases hr with ⟨op, hspec, hp⟩
    rcases hp with ⟨_, he, _⟩ | ⟨hnot, _, ht⟩
    · cases he
    · exact ⟨op, hspec, hnot, ht⟩
  · intro h
    rcases h with ⟨op, hspec, hnot, ht⟩
    exact ⟨op, hspec, Or.inr ⟨hnot, rfl, ht⟩⟩

/-- An erasure changes only the reference-mirrored part of `Shared`. -/
def EraseHighFrameAussage : Prop := RuleFrame eraseHighRule

theorem eraseHighFrame : EraseHighFrameAussage := by
  intro s e t hr
  rcases hr with ⟨op, _, hp | hp⟩
  · rw [hp.2.2]
    exact applyStep_frame s (eraseStep op)
  · rw [hp.2.2]
    exact frame_refl s

theorem eraseHighCan_erfuellbar : ∃ (s : BaseSystem) (op : AccessOp), eraseHighSpec op ∧ accessCan s op :=
  ⟨accessTestStart, eraseOp0, ⟨rfl, rfl⟩, accessCan_erase⟩

end Gabbro.Core.Base.Impl
