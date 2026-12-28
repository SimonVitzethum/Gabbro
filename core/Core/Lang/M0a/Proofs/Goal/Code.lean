module

public import Core.Lang.M0a.Model
public import Core.Lang.M0a.Proofs.Decls.Image
public import Core.Trusted.Goal.Statement

/-
  The conjuncts of the goal about the code of an accepted text, its device base and its sites, and about the forms and
  the elaboration of the model, one theorem each.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

theorem goal_elaborate (M : CodeModel) (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) :
    ∀ p, M.elaborate p = Gabbro.Core.Ref.elaborateText p := fun p => (he p).1

theorem goal_siteOf (M : CodeModel) (hs : M.siteOf = siteOfAddr) : ∀ p pc, M.siteOf p pc = siteOfAddr p pc :=
  fun p pc => congrFun (congrFun hs p) pc

theorem goal_splits (M : CodeModel) {image : String → List (S.SInstr × Option S.SOp)} (hr : M.srules = rules image) :
    ∀ p, M.srules.Splits p := fun p => by rw [hr]; exact splits image p

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
include ha he

theorem goal_osCatalogue : ∀ p, M.accepts p → (S.osCatalogue (osOfText p)).isSome :=
  fun p h => (code_conjuncts M ha he p h).1

theorem goal_durableMappable : ∀ p, M.accepts p → durableMappableS p :=
  fun p h => (code_conjuncts M ha he p h).2.1

theorem goal_closed : ∀ p, M.accepts p → Code.Closed (M.elaborate p) :=
  fun p h => (code_conjuncts M ha he p h).2.2.1

theorem goal_noAlloc : ∀ p, M.accepts p → ∀ pc k size label kind purpose layout exec, (M.code p).instr pc ≠
    some (.alloc k size label kind purpose layout exec) :=
  fun p h => (code_conjuncts M ha he p h).2.2.2.1

theorem goal_belowDevices : ∀ p, M.accepts p → ∀ a, deviceBaseOfText p ≤ a → (M.elaborate p).instr a = none :=
  fun p h => (code_conjuncts M ha he p h).2.2.2.2.1

theorem goal_jumps : ∀ p, M.accepts p →
    ∀ pc t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.jump t) → t < deviceBaseOfText p :=
  fun p h => (code_conjuncts M ha he p h).2.2.2.2.2.1

theorem goal_branches : ∀ p, M.accepts p →
    ∀ pc r t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.branch r t) → t < deviceBaseOfText p :=
  fun p h => (code_conjuncts M ha he p h).2.2.2.2.2.2.1

theorem goal_lastInstr : ∀ p, M.accepts p → ∀ pc i, pc + 1 = deviceBaseOfText p → (M.code p).instr pc = some i →
    (∃ t, i = .jump t) ∨ i = .stop :=
  fun p h => (code_conjuncts M ha he p h).2.2.2.2.2.2.2.1

/-- The model of the stage meets the premises of every theorem of the stage. -/
theorem model_of (image : String → List (S.SInstr × Option S.SOp)) :
    (∀ t, (model image).accepts t = accepts t) ∧ (∀ t, (model image).elaborate t = elaborateText t ∧ (model image).pool
        t = none) ∧
      (model image).siteOf = siteOfAddr ∧ (model image).srules = rules image :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩

end Gabbro.Core.Lang.M0a
