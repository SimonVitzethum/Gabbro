module

public import Core.Sicherheit.Base.Impl.Measures

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Joint satisfiability and refutability of the indexed premise bundle. The witness has a loop with
    a written invariant and measure, a division with a static nonzero divisor and an indirect call
    whose target is in range. A loop whose body returns to its head without descending is refused. -/

abbrev satResult : Option (Ty .value) := some (.int 0 0)

def satCounterBinding : Binding := ⟨witnessName, .int 0 2, true, false, false⟩

abbrev satScope : Scope := [satCounterBinding]

def satCounterRef : Local satScope (.int 0 2) := .here

theorem satCounterVisible : satCounterRef.visible := by trivial

def satCounterExpr : Expr satScope (.int 0 2) :=
  Expr.variable satCounterRef satCounterVisible witnessOrdinary

def satMeasure : Measure satScope := ⟨0, 2, satCounterExpr, by omega⟩

/-- Invariant of the witness loop: the written measure stays inside its declared interval. -/
def satInv : Umgebung satScope → Prop := fun env => 0 ≤ (env satCounterRef).wert

def satLoop : BCore satResult satScope satScope :=
  .whileMeasure Expr.falseLit satMeasure (BBraced.braces (BBlock.done : BBlock satResult satScope satScope))

/-- A division whose divisor is statically nonzero. -/
def satDivExpr : Expr satScope (.int 0 2) :=
  Expr.div (Expr.lit 2) (Expr.lit 2) (by left; omega)

def satDivision : BStmt satResult satScope satScope :=
  .core (.assign satCounterRef satCounterVisible (by rfl) satDivExpr (by
    simp only [Fits]
    omega))

def satIndirect : BCore satResult satScope satScope := .callIndirect (Expr.lit 0) []

def satBodyBlock : BBlock satResult satScope satScope :=
  BBlock.step (BStmt.core satLoop)
    (BBlock.step satDivision (BBlock.step (BStmt.core satIndirect) BBlock.done))

def satFunction : BFunction :=
  ⟨witnessName, [satCounterBinding], satResult, BBraced.braces satBodyBlock⟩

def satFunctions : List BFunction := [satFunction]

/-- The written clauses supply this invariant assignment. -/
def satInvs : (l : LoopSite) → LoopInv l := fun _ _ => True

theorem satLoopInvEntry : InvEntry satInvs ⟨.while Expr.falseLit satMeasure
    (BBraced.braces (BBlock.done : BBlock satResult satScope satScope)), []⟩ := by
  intro env _hencl
  trivial

theorem satLoopVC : LoopVC satFunctions satInvs
    ⟨.while Expr.falseLit satMeasure
      (BBraced.braces (BBlock.done : BBlock satResult satScope satScope)), []⟩ := by
  intro env _hencl _hinv hcond
  simp only [exprBool, Expr.wert] at hcond
  cases hcond

theorem satTargetVC : TargetVC satFunctions satInvs
    { scope := satScope, lo := 0, hi := 0, target := (Expr.lit 0 : Expr satScope (.int 0 0)),
      arguments := [], enclosing := [] } := by
  intro env _hencl
  change 0 < satFunctions.length
  simp only [satFunctions, List.length_cons, List.length_nil]
  omega

/-- The bundle is inhabited. The loop premise holds because its written condition is never true;
    the division premise is discharged by the static divisor witness, and the target premise by the
    declared table. -/
theorem BCoreChecked_satisfiable : BCoreChecked satFunctions := by
  refine ⟨satInvs, ?_, ?_, ?_, ?_, ?_⟩
  · intro fn hmem
    simp only [satFunctions, List.mem_singleton] at hmem
    subst fn
    simp only [satFunction, BBraced.breakLabelsOk, BBlock.breakLabelsOk, BStmt.breakLabelsOk,
      BCore.breakLabelsOk, satBodyBlock, satDivision, satIndirect, satLoop, List.any_nil,
      Bool.and_true]
  · intro fn hmem
    simp only [satFunctions, List.mem_singleton] at hmem
    subst fn
    simp only [satFunction, BBraced.callsResolved, BBlock.callsResolved, BStmt.callsResolved,
      BCore.callsResolved, satBodyBlock, satDivision, satIndirect, satLoop,
      directCallResolves]
    decide
  · intro fn hmem occ hocc
    simp only [satFunctions, List.mem_singleton] at hmem
    subst fn
    simp only [satFunction, BFunction.loopSites, BBraced.loops, BBlock.loops, BStmt.loops,
      BCore.loops, satBodyBlock, satLoop, satDivision, satIndirect, List.mem_cons,
      List.mem_singleton, List.append_nil, List.nil_append] at hocc
    rcases hocc with rfl | hremaining
    · exact ⟨satLoopInvEntry, satLoopVC⟩
    · cases hremaining
  · intro fn hmem site hsite
    simp only [satFunctions, List.mem_singleton] at hmem
    subst fn
    simp only [satFunction, BFunction.indirectSites, BBraced.indirectCalls, BBlock.indirectCalls,
      BStmt.indirectCalls, BCore.indirectCalls, satBodyBlock, satDivision,
      satIndirect, satLoop, List.mem_cons, List.mem_singleton, List.append_nil, List.nil_append] at hsite
    rcases hsite with rfl | hremaining
    · exact satTargetVC
    · cases hremaining
  · intro fn hmem site hsite
    exact divisionVC_all satInvs site

/-- A loop whose body returns to its head with a constant measure is refused. -/
def refutableMeasure : Measure [] := ⟨0, 0, Expr.lit 0, by omega⟩

def refutableBody : BBraced satResult [] :=
  BBraced.braces (BBlock.done : BBlock satResult [] [])

def refutableLoop : BCore satResult [] [] := .whileMeasure Expr.trueLit refutableMeasure refutableBody

def refutableFunction : BFunction :=
  ⟨witnessName, [], satResult, BBraced.braces
    (BBlock.step (BStmt.core refutableLoop) (BBlock.done : BBlock satResult [] []))⟩

def refutableFunctions : List BFunction := [refutableFunction]

def refutableAtHead : BaseConfig :=
  mk leereUmgebung (BCont.cons
    (.loop Expr.trueLit refutableMeasure refutableBody 0 : BFrame [] [])
    BCont.nil) .running refutableFunctions

theorem refutableBodyRel :
    BodyRel refutableFunctions Expr.trueLit refutableMeasure refutableBody
      leereUmgebung leereUmgebung := by
  refine ⟨refutableAtHead, ?_⟩
  exact BaseSteps.tail (by rfl) (BaseSteps.tail (by rfl) BaseSteps.refl)

theorem checked_refutable : ¬ BCoreChecked refutableFunctions := by
  rintro ⟨invs, _hbreak, _hcalls, hloops, _htarget, _hdiv⟩
  have hbundle := hloops refutableFunction (by simp only [refutableFunctions, List.mem_singleton])
  simp only [refutableFunction, BFunction.loopSites, BBraced.loops, BBlock.loops, BStmt.loops,
    BCore.loops, refutableLoop, refutableBody, List.mem_singleton, List.append_nil, List.nil_append] at hbundle
  have hbundle2 := hbundle
    { loop := .while Expr.trueLit refutableMeasure refutableBody, enclosing := [] } rfl
  rcases hbundle2 with ⟨hentry, hvc⟩
  have henvInv : invs (.while Expr.trueLit refutableMeasure refutableBody) leereUmgebung :=
    hentry leereUmgebung (by intro e he; cases he)
  have hdescent := hvc leereUmgebung (by intro e he; cases he) henvInv (by rfl) leereUmgebung
    refutableBodyRel
  exact (Nat.lt_irrefl (measureValue leereUmgebung refutableMeasure)) hdescent.2

end Gabbro.Core.Base.Impl

end
