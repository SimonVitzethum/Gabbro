module

public import Core.Trusted.Code
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Ideal

/-
  The goal over the trusted base. The model of the language supplies its programs, the code each program
  elaborates to, the declarations, the hardware rows and the checker, a relation defined by rules. The
  language therefore runs on both base machines itself: machine A executes the code operationally, machine
  B executes the same code as a set of event graphs, without A. The goal says, for every accepted program
  and every hardware choice its rows admit: every run of A satisfies every guarantee of A, every execution
  in B satisfies every guarantee of B, the declared memory limits, the labels of stored data and the
  clearance of outside parties, the program refines its ideal run, and under fair hardware and host
  OS a context of the program can always step until the run is final. The model is not degenerate. The
  hardware rows and the fairness of hardware and host are the only premises; the outside is free in both
  machines.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- What the model of the language supplies. -/
structure CodeModel where
  Program : Type
  /-- A choice of the hardware and the host for a whole run. -/
  Hw : Type
  /-- The hardware rows the program selects hold of `h`: the only premise of every guarantee. -/
  rows : Program → Hw → Prop
  /-- Hardware and host OS are fair in `h`: the only further premise, used by progress alone. -/
  fair : Program → Hw → Prop
  /-- The code a program elaborates to. -/
  code : Program → Code
  /-- Its declarations. -/
  decl : Program → Decl
  /-- The domain every context starts in. -/
  initDom : Program → Ctx → Domain
  /-- The hardware's duration of every instruction. -/
  dur : Hw → Instr → Nat
  /-- The outside parties the hardware confines to the cells they hold (by an IOMMU or the host's memory
      protection); every other outside party may write any cell. -/
  confined : Hw → Ctx → Bool
  /-- The checker: a relation defined by rules. -/
  accepts : Program → Prop

/-- A step of machine A running program `p` under hardware choice `h`. -/
def CodeModel.step (M : CodeModel) (p : M.Program) (h : M.Hw) : Sys Ctl → Option CEv → Sys Ctl → Prop :=
  CStep (M.code p) (M.decl p) (M.dur h) (M.confined h)

/-- The start of program `p` on machine A. -/
def CodeModel.init (M : CodeModel) (p : M.Program) : Sys Ctl := codeInit (M.code p) (M.initDom p)

/-- The implementation machine of program `p` as the ideal construction reads it: a step of a program
    context is that context's step, the outside steps are the environment's, and a step is visible exactly
    when it performs a reference step. -/
def impl (M : CodeModel) (p : M.Program) (h : M.Hw) : IdealRun.Impl where
  State := Sys Ctl
  Label := CEv
  step := M.step p h
  actor := fun _ e => match e with
    | some (.act c _) => some c
    | _ => none
  visible e := (CEv.emit e).isSome
  error _ := False

/-- The model is not degenerate: accepted and refused programs exist, the hardware rows and fairness of
    every accepted program can hold together, and every kind of reference step is taken in some run of an
    accepted program. -/
def CodeModel.NonVacuous (M : CodeModel) : Prop :=
  (∃ p, M.accepts p) ∧ (∃ p, ¬ M.accepts p) ∧ (∀ p, M.accepts p → ∃ h, M.rows p h ∧ M.fair p h) ∧
  ∀ r : Step, ∃ p h, M.accepts p ∧ M.rows p h ∧ ∃ s e t r', Reaches (M.step p h) (M.init p) s ∧
    M.step p h s e t ∧ CEv.emit e = some r' ∧ r'.ctorIdx = r.ctorIdx

/-- The goal over the trusted base for the model `M`. -/
def GabbroGoal (M : CodeModel) : Prop :=
  M.NonVacuous ∧
  (∀ p h, M.accepts p → M.rows p h → ∀ {es u}, ReachesBy (M.step p h) (M.init p) es u →
    RunGuarantees (M.decl p) (State.empty (M.initDom p)) (emitted CEv.emit es)) ∧
  (∀ p h, M.accepts p → M.rows p h → ∀ x,
    ExecutionOf (M.code p) (M.dur h) (M.decl p).outside (M.confined h) (M.initDom p) x →
    Consistent x (M.decl p).constDuration (M.decl p).budget ∧ MemoryWithin x (M.decl p).memLimit ∧
      StoresWithinLabel x ∧ OutsideCleared x (M.decl p).outside (M.decl p).clearance ∧ SharesConfined x) ∧
  (∀ p h, M.accepts p → M.rows p h → IdealRun.RefinesIdeal (impl M p h) (M.init p)) ∧
  (∀ p h, M.accepts p → M.rows p h → M.fair p h → ∀ s, Reaches (M.step p h) (M.init p) s →
    ¬ CodeFinal (M.decl p) s → ∃ c r t, M.step p h s (some (.act c r)) t)

end Gabbro.Core.Goal
