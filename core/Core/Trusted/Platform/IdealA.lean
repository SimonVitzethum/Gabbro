module

public import Core.Trusted.Goal.Legs2

/-
  Machine A read as an implementation of the ideal run (PERFECT-MODEL §8 step M4): `implA` is
  `Goal.Legs2`'s `implOf` at `(code, decl, hw)`, so later M4 steps (the base calculus above A)
  can use the same instance. `RefinesIdealA` states the refinement from the code's start states
  over runs that keep the usable-cap discipline; its proof is the Sim reduction for A, the next
  M4 step (the generic construction does not refine for arbitrary machines, `race_not_refines`).
  The statement quantifies over the code's start states (`codeInit`) only: from an arbitrary
  state, or through a handle that is unheld, of a stale generation, or used outside its cell's
  extent (the initial `noCap` registers included), the private-or-visible classification is
  unsound and refinement can fail.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The implementation machine A of a code, its declarations and a hardware choice, read as
    an `IdealRun.Impl` for the ideal construction (`Goal.implOf` at `(code, decl, hw)`). -/
def implA (code : Code) (decl : Decl) (hw : Hw) : IdealRun.Impl :=
  Gabbro.Core.Goal.implOf code decl hw

/-- A step keeps the usable-cap discipline at `u` when every memory access and comparison
    it makes through a handle register goes through a usable handle of the acting context:
    held, generation-live (the cell at its base is live with the handle's generation) and,
    for an access, inside the cell's extent. `Exec` itself is unguarded, so held,
    generation and extent are the path condition, not conclusions: without them an access
    can stay invisible while writing another context's cell (offset escape, stale
    generation after free and reallocation). -/
def UsableCapStep (u : CSys) (l : Option (CEv × Bool)) : Prop :=
  ∀ (c : Ctx) (r : Option Step) (vis : Bool) (d cell w : Nat) (b : Bool),
    l = some (.act c r vis d cell w, b) →
    (∀ (cap : Cap) (ev : Event) (a : Option Msg) (du : Nat),
      r = some (.access c cap ev a du) →
      cap ∈ u.ref.held c ∧ ∃ cell, u.ref.cells cap.loc = some cell ∧ cell.gen = cap.gen ∧
        cell.state = .live ∧ cap.loc ≤ ev.loc ∧ ev.loc < cap.loc + cell.size) ∧
    (∀ (ca cb : Cap) (du : Nat), r = some (.ctEq c ca cb du) →
      (ca ∈ u.ref.held c ∧ ∃ cell, u.ref.cells ca.loc = some cell ∧ cell.gen = ca.gen ∧
        cell.state = .live ∧ 0 < cell.size) ∧
      (cb ∈ u.ref.held c ∧ ∃ cell, u.ref.cells cb.loc = some cell ∧ cell.gen = cb.gen ∧
        cell.state = .live ∧ 0 < cell.size))

/-- Refinement on A (statement): from every start state of the code, every run that keeps
    the usable-cap discipline — which every run keeping the memory-safety leg keeps
    (`usableCapStep_of_memorySafeAt`), so the goal's leg supplies it — shows the visible steps
    of an ideal run of `implA` that leaves
    suspended only contexts the run leaves inside a unit, takes the same faults in the units
    they struck in, forces out the preempted, and ends every context at a crash. The proof
    is the Sim reduction for A, the next M4 step. -/
def RefinesIdealA (code : Code) (decl : Decl) (hw : Hw) : Prop :=
  ∀ (dom : Ctx → Domain) (dur : Option (Nat × Nat))
    (ls : List (Option (CEv × Bool))) (t : CSys),
    IdealRun.Path (implA code decl hw)
        (fun s l => UsableCapStep s l) (codeInit code dom dur) ls t →
    ∃ t' obs, IdealRun.IRun (implA code decl hw)
        (fun c => ¬ IdealRun.Done (implA code decl hw) c t') []
        (codeInit code dom dur) obs t' ∧ (implA code decl hw).equiv t' t ∧
      IdealRun.Hoist (implA code decl hw) obs (ls.filter (implA code decl hw).shown)

end Gabbro.Core.Ref
