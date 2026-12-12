module

public import Core.Trusted.Goal.Legs2

/-
  Machine A read as an implementation of the ideal run (PERFECT-MODEL §8 step M4): the
  classification of `Goal.Legs2`'s `impl` at the parameters `(code, decl, hw)` instead of a
  program text's elaboration, so later M4 steps (the base calculus above A) can use the same
  instance. Labels are untimed (`CEv.untimed`, with the `readsOthers` bit): the ideal run
  reorders steps, so durations and clock values in labels would make refinement false (a
  clock shows what the environment chooses, `Goal.Legs2`), and the wall function is chosen
  per step in `step`, as there. A step is visible when `visibleTo` marked it or it reads what
  others write (`readsOthers`), so a unit is a whole private stretch of one context; a fault
  of memory and a glitch are error steps of the environment; a `preempt` reference step
  forces its target out; a crash ends every context. There are no probes and no peeks on A
  (no environment step reads without changing state), as in `Goal.Legs2`'s `impl`.
  `RefinesIdealA` states the refinement for every start state; its proof is the Sim
  reduction for A, the next M4 step (the generic construction does not refine for arbitrary
  machines, `race_not_refines`). The statement quantifies over the code's start states
  (`codeInit`) and over runs that keep the held-cap discipline (every memory access through
  a handle register goes through a handle the acting context holds): from an arbitrary
  state, or through an unheld handle (the initial `noCap` registers included), the
  private-or-visible classification is unsound and refinement can fail.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The implementation machine A of a code, its declarations and a hardware choice, read as
    an `IdealRun.Impl` for the ideal construction (the classification of `Goal.impl` at
    `(code, decl, hw)`). -/
def implA (code : Code) (decl : Decl) (hw : Hw) : IdealRun.Impl where
  State := CSys
  Label := CEv × Bool
  step u e v := ∃ e' w, CStep code decl { hw with isolated := fun _ => false, wall := w } u e' v ∧
    e = e'.map fun x => (Gabbro.Core.Goal.CEv.untimed x, Gabbro.Core.Goal.readsOthers code u x)
  actor := fun _ e => match e with
    | some (.act c .., _) => some c
    | _ => none
  visible e := match e with
    | some (.act _ _ v _ _ _, b) => v || b
    | some (.env (.fault ..), _) => false
    | some (.env _, _) => true
    | some (.spec .., _) => false
    | some (.noise _ _, _) => true
    | some (.glitch .., _) => false
    | none => false
  error e := match e with
    | some (.env (.fault ..), _) | some (.glitch .., _) => true
    | _ => false
  strikes e := match e with
    | some (.glitch c .., _) => some c
    | _ => none
  forces := fun e => match e with
    | some (.act _ (some (.preempt _ c')) .., _) => some c'
    | _ => none
  endsAll e := match e with
    | some (.env .crash, _) => true
    | _ => false

/-- At a program's code and declarations, `implA` is the goal's `impl`. -/
theorem implA_eq_impl (M : Gabbro.Core.Goal.CodeModel) (p : String) (hw : Hw) :
    implA (M.code p) (M.decl p) hw = Gabbro.Core.Goal.impl M p hw :=
  rfl

theorem implA_actor_act {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx}
    {r : Option Step} {vis : Bool} {d cell w : Nat} {b : Bool} :
    (implA code decl hw).actor u (some (.act c r vis d cell w, b)) = some c :=
  rfl

theorem implA_visible_act {code : Code} {decl : Decl} {hw : Hw} {c : Ctx}
    {r : Option Step} {vis : Bool} {d cell w : Nat} {b : Bool} :
    (implA code decl hw).visible (some (.act c r vis d cell w, b)) = (vis || b) :=
  rfl

theorem implA_error_glitch {code : Code} {decl : Decl} {hw : Hw} {c : Ctx}
    {pc : Nat} {r : Reg} {v : Nat} {cap : Cap} {b : Bool} :
    (implA code decl hw).error (some (.glitch c pc r v cap, b)) = true :=
  rfl

theorem implA_error_fault {code : Code} {decl : Decl} {hw : Hw} {l : Loc} {v : Nat} {b : Bool} :
    (implA code decl hw).error (some (.env (.fault l v), b)) = true :=
  rfl

theorem implA_endsAll_crash {code : Code} {decl : Decl} {hw : Hw} {b : Bool} :
    (implA code decl hw).endsAll (some (.env .crash, b)) = true :=
  rfl

theorem implA_forces_preempt {code : Code} {decl : Decl} {hw : Hw} {c c' : Ctx}
    {vis : Bool} {d cell w : Nat} {b : Bool} :
    (implA code decl hw).forces (some (.act c (some (.preempt c c')) vis d cell w, b)) =
      some c' :=
  rfl

def HeldCapStep (u : CSys) (l : Option (CEv × Bool)) : Prop :=
  ∀ (c : Ctx) (r : Option Step) (vis : Bool) (d cell w : Nat) (b : Bool),
    l = some (.act c r vis d cell w, b) →
    (∀ (cap : Cap) (ev : Event) (a : Option Msg) (du : Nat),
      r = some (.access c cap ev a du) → cap ∈ u.ref.held c) ∧
    (∀ (ca cb : Cap) (du : Nat), r = some (.ctEq c ca cb du) →
      ca ∈ u.ref.held c ∧ cb ∈ u.ref.held c)

"/-- Refinement on A (statement): from every start state of the code, every run that keeps
    the held-cap discipline shows the visible steps of an ideal run of `implA` that leaves
    suspended only contexts the run leaves inside a unit, takes the same faults in the units
    they struck in, forces out the preempted, and ends every context at a crash. The proof
    is the Sim reduction for A, the next M4 step. -/
def RefinesIdealA (code : Code) (decl : Decl) (hw : Hw) : Prop :=
  ∀ (dom : Ctx → Domain) (dur : Option (Nat × Nat))
    (ls : List (Option (CEv × Bool))) (t : CSys),
    IdealRun.Path (implA code decl hw)
        (fun s l => HeldCapStep s l) (codeInit code dom dur) ls t →
    ∃ t' obs, IdealRun.IRun (implA code decl hw)
        (fun c => ¬ IdealRun.Done (implA code decl hw) c t) []
        (codeInit code dom dur) obs t' ∧
      IdealRun.Hoist (implA code decl hw) obs (ls.filter (implA code decl hw).shown)
    IdealRun.RefinesIdeal (implA code decl hw) (codeInit code dom dur)

end Gabbro.Core.Ref
