module

public import Core.Trusted.Code
public import Core.Trusted.DeclText
public import Core.Trusted.Reading
public import Core.Trusted.Hardware
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Ideal

/-
  The goal over the trusted base. The model is the language: the code each program text elaborates to and
  the checker, a relation defined by rules. The declarations, starting domains and selected rows of the
  catalogue are read from the program text by the trusted base (`DeclText`), and every accepted program
  declares only in the listed forms. The language runs on both base machines itself: machine A executes the code operationally, machine
  B executes the same code as a set of event graphs, without A. The goal says, for every accepted program
  and every hardware choice the selected rows of the fixed catalogue `K` admit: every run of A satisfies
  every guarantee of A; every run of A, read event by event, is an execution in B; every execution in B
  satisfies every guarantee of B, the declared memory limits, the
  labels of stored data, the declared clauses, the clearance of outside parties and the confinement of
  shares; high answers influence no low observation (noninterference); the program refines its ideal run, in which every private stretch of a context runs as one indivisible
  unit;
  and under fair hardware and host every context of the program that is ready steps again. The model is not
  degenerate. The rows of `K` are the only assumptions; the outside is free in both machines.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- What the model of the language supplies: for every program text, the code it elaborates to, and the
    checker. The declarations, the starting domains and the selected rows are not supplied by the model:
    the trusted base reads them from the text itself (`DeclText`). -/
structure CodeModel where
  /-- The code a program text elaborates to. -/
  code : String → Code
  /-- The checker: a relation defined by rules. -/
  accepts : String → Prop

/-- The declarations of program `p`, read from its text. -/
def CodeModel.decl (_ : CodeModel) (p : String) : Decl := Decl.ofText p

/-- The domain every context of program `p` starts in, read from its text. -/
def CodeModel.initDom (_ : CodeModel) (p : String) : Ctx → Domain := domainsOfText p

/-- The rows of the catalogue program `p` selects, read from its text. -/
def CodeModel.rowsOf (_ : CodeModel) (p : String) : List Nat := rowsOfText p

/-- The selected rows of the catalogue `K` hold of the hardware choice `h`. -/
def CodeModel.rowsHold (K : Nat → Row) (M : CodeModel) (p : String) (h : Hw) : Prop :=
  ∀ i ∈ M.rowsOf p, (K i).holds h

/-- A step of machine A running program `p` under hardware choice `h`. -/
def CodeModel.step (M : CodeModel) (p : String) (h : Hw) : CSys → Option CEv → CSys → Prop :=
  CStep (M.code p) (M.decl p) h

/-- The start of program `p` on machine A. -/
def CodeModel.init (M : CodeModel) (p : String) : CSys := codeInit (M.code p) (M.initDom p)

/-- The implementation machine of program `p` as the ideal construction reads it: a step of a program context
    is that context's step, the outside steps are the environment's, and a step is visible when another
    context or the outside can see it (`visibleTo`), so a unit is a whole private stretch of one context. -/
def impl (M : CodeModel) (p : String) (h : Hw) : IdealRun.Impl where
  State := CSys
  Label := CEv
  step := M.step p h
  actor := fun _ e => match e with
    | some (.act c _ _) => some c
    | _ => none
  visible e := match e with
    | some (.act _ _ v) => v
    | some (.env _) => true
    | none => false
  error _ := False

/-- Every answer of a label above zero carries the payload zero. -/
def HighZero (run : Run) : Prop :=
  ∀ c m, Step.recv c m ∈ run → 0 < m.label → m.payload = 0

/-- The model is not degenerate: accepted and refused programs exist, a refused program has a run that
    breaks a guarantee, the selected rows and fairness of every accepted program hold together, and every
    kind of reference step is taken in some run of an accepted program. -/
def CodeModel.NonVacuous (K : Nat → Row) (M : CodeModel) : Prop :=
  (∃ p, M.accepts p) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold K p h ∧ ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
    ¬ RunGuarantees (M.decl p) (State.empty (M.initDom p)) (emitted CEv.emit es)) ∧
  (∀ p, M.accepts p → ∃ h, M.rowsHold K p h ∧ h.fair = true) ∧
  ∀ r : Step, ∃ p h, M.accepts p ∧ M.rowsHold K p h ∧ ∃ s e t r', Reaches (M.step p h) (M.init p) s ∧
    M.step p h s e t ∧ CEv.emit e = some r' ∧ r'.ctorIdx = r.ctorIdx

/-- The goal over the trusted base for the catalogue `K` and the model `M`. -/
def GabbroGoal (K : Nat → Row) (M : CodeModel) : Prop :=
  M.NonVacuous K ∧
  (∀ p, M.accepts p → DeclsWellFormed p) ∧
  (∀ p h, M.accepts p → M.rowsHold K p h → ∀ {es u}, ReachesBy (M.step p h) (M.init p) es u →
    RunGuarantees (M.decl p) (State.empty (M.initDom p)) (emitted CEv.emit es)) ∧
  (∀ p h, M.accepts p → M.rowsHold K p h → ∀ x,
    ExecutionOf (M.code p) h.dur h.hash (M.decl p).outside h.confined (M.initDom p) x →
    Consistent x (M.decl p).constDuration (M.decl p).budget (M.decl p).recover ∧ MemoryWithin x (M.decl p).memLimit ∧
      StoresWithinLabel x ∧ ClausesKept x ∧ OutsideCleared x (M.decl p).outside (M.decl p).clearance ∧
      SharesConfined x ∧ HoldWithin x (M.decl p).holdLimit) ∧
  (∀ p h, M.accepts p → M.rowsHold K p h → ∀ {es u}, ReachesBy (M.step p h) (M.init p) es u →
    ExecutionOf (M.code p) h.dur h.hash (M.decl p).outside h.confined (M.initDom p)
      (Execution.ofList (AB.readRun (State.empty (M.initDom p)) [] (emitted CEv.emit es)) (M.initDom p))) ∧
  (∀ p h, M.accepts p → M.rowsHold K p h → ∀ {es u}, ReachesBy (M.step p h) (M.init p) es u →
    ∃ es' u', ReachesBy (M.step p h) (M.init p) es' u' ∧ HighZero (emitted CEv.emit es') ∧
      lowInputs (emitted CEv.emit es') = lowInputs (emitted CEv.emit es) ∧
      lowOutputs (emitted CEv.emit es') = lowOutputs (emitted CEv.emit es)) ∧
  (∀ p h, M.accepts p → M.rowsHold K p h → IdealRun.RefinesIdeal (impl M p h) (M.init p)) ∧
  (∀ p h, M.accepts p → M.rowsHold K p h → h.fair = true → ∀ s, Reaches (M.step p h) (M.init p) s →
    ∀ c, s.ref.started c = true → (M.decl p).outside c = false → s.ref.ended c = false →
      ∃ es t, ReachesBy (M.step p h) s es t ∧ ∃ r v, some (CEv.act c r v) ∈ es)

end Gabbro.Core.Goal
