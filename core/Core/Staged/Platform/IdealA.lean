module

public import Core.Trusted.Goal.Legs2

/-
  Machine A as an implementation of the ideal run: `implA` is `implOf` at `(code, decl, hw)`.
  `RefinesIdealA` is the refinement from `codeInit` over runs keeping the usable-cap discipline.
  Staged: this module enters the trusted base with the ideal-run refinement leg over A, when a goal leg reads it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The implementation machine A of a code, its declarations and a hardware choice, read as
    an `IdealRun.Impl` for the ideal construction (`Goal.implOf` at `(code, decl, hw)`). -/
noncomputable def implA (code : Code) (decl : Decl) (hw : Hw) : IdealRun.Impl :=
  Gabbro.Core.Goal.implOf code decl hw

/-- A step keeps the usable-cap discipline at `u`: every access/comparison through a handle goes through
    a held, generation-live handle of the acting context, inside the cell's extent for an access (`Exec`
    is unguarded, so this is the path condition). -/
def UsableCapStep (u : CSys) (l : Option (CEv × Bool)) : Prop :=
  ∀ (c : Ctx) (r : Option Step) (vis : Bool) (d cell w : Nat) (rd b : Bool),
    l = some (.act c r vis d cell w rd, b) →
    (∀ (cap : Cap) (ev : Event) (a : Option Msg) (du : Nat),
      r = some (.access c cap ev a du) →
      cap ∈ u.ref.held c ∧ ∃ cell, u.ref.cells cap.loc = some cell ∧ cell.gen = cap.gen ∧
        cell.state = .live ∧ cap.loc ≤ ev.loc ∧ ev.loc < cap.loc + cell.size) ∧
    (∀ (ca cb : Cap) (du : Nat), r = some (.ctEq c ca cb du) →
      (ca ∈ u.ref.held c ∧ ∃ cell, u.ref.cells ca.loc = some cell ∧ cell.gen = ca.gen ∧
        cell.state = .live ∧ 0 < cell.size) ∧
      (cb ∈ u.ref.held c ∧ ∃ cell, u.ref.cells cb.loc = some cell ∧ cell.gen = cb.gen ∧
        cell.state = .live ∧ 0 < cell.size))

/-- Refinement on A (statement): from every start state, every run keeping the usable-cap discipline
    (supplied by the memory-safety leg, `usableCapStep_of_memorySafeAt`) shows the visible steps of an
    ideal run ending in an equivalent state, leaving suspended only contexts the run leaves inside a unit. -/
def RefinesIdealA (code : Code) (decl : Decl) (hw : Hw) : Prop :=
  (implA code decl hw).Lawful ∧ ∀ (dom : Ctx → Domain) (dur : Option (Nat × Nat))
    (ls : List (Option (CEv × Bool))) (t : CSys),
    IdealRun.Path (implA code decl hw)
        (fun s l => UsableCapStep s l) (codeInit code dom dur) ls t →
    ∃ t' obs, IdealRun.IRun (implA code decl hw)
        (fun c => ¬ IdealRun.Done (implA code decl hw) c t') []
        (codeInit code dom dur) obs t' ∧ (implA code decl hw).equiv t' t ∧
      IdealRun.Hoist (implA code decl hw) obs (ls.filter (implA code decl hw).shown)

end Gabbro.Core.Ref
