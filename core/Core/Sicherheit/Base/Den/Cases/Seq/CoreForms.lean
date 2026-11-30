module

public import Core.Sicherheit.Base.Den.SoundProof
public import Core.Sicherheit.Base.Impl.Measures

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- An integer assignment cannot divide by zero: the typed expression rules out that branch. -/
theorem denSound_assign {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (ref : Local before (.int lo hi)) (visible : ref.visible)
    (writable : ref.binding.mutable = true) (value : Expr before (.int valueLo valueHi))
    (fits : Fits (.int valueLo valueHi) (.int lo hi)) (env : DenEnv before) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.assign ref visible writable value fits :
          BCore result before before) env) rest functions) c ∧
        DenTarget functions rest
          (.normal (DenEnv.ofEnv (Umgebung.update ref
            (Wert.widen (exprType value) (.int lo hi) fits (value.wert env.toEnv)) env.toEnv)) :
            Outcome result before) c := by
  have safe : exprDividesByZero env.toEnv value = false := exprDividesByZero_false env.toEnv value
  intro rest
  apply Den.coreNormalSound env (.assign ref visible writable value fits)
    (Umgebung.update ref (Wert.widen (exprType value) (.int lo hi) fits (value.wert env.toEnv)) env.toEnv) rest
  change Option.getD
    (stepCore env.toEnv functions (.assign ref visible writable value fits)
      (BBlock.done : BBlock result before before) rest)
    (mk env.toEnv BCont.nil .running functions) =
    mk (Umgebung.update ref (Wert.widen (exprType value) (.int lo hi) fits (value.wert env.toEnv)) env.toEnv)
      (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest) .running functions
  simp only [stepCore, safe, Bool.false_eq_true, if_false, advance]
  rfl

/-- A record-field assignment cannot divide by zero either. -/
theorem denSound_assignField {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (ref : Local before (recordValueType name labels types))
    (visible : ref.visible) (writable : ref.binding.mutable = true) (field : Identifier)
    (index : Fin types.length) (written : RecordFieldAt labels field index.val)
    (value : Expr before source) (fits : Fits source (types.get index)) (env : DenEnv before) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.assignField ref visible writable field index written value fits :
          BCore result before before) env) rest functions) c ∧
        DenTarget functions rest
          (.normal (DenEnv.ofEnv (Umgebung.update ref
            (let old : Wert (recordValueType name labels types) := env.toEnv ref;
             tupleSet types index (Wert.widen (exprType value) (types.get index) fits (value.wert env.toEnv)) old)
            env.toEnv)) : Outcome result before) c := by
  have safe : exprDividesByZero env.toEnv value = false := exprDividesByZero_false env.toEnv value
  intro rest
  apply Den.coreNormalSound env (.assignField ref visible writable field index written value fits)
    (Umgebung.update ref
      (let old : Wert (recordValueType name labels types) := env.toEnv ref;
       tupleSet types index (Wert.widen (exprType value) (types.get index) fits (value.wert env.toEnv)) old)
      env.toEnv) rest
  change Option.getD
    (stepCore env.toEnv functions (.assignField ref visible writable field index written value fits)
      (BBlock.done : BBlock result before before) rest)
    (mk env.toEnv BCont.nil .running functions) =
    mk (Umgebung.update ref
      (let old : Wert (recordValueType name labels types) := env.toEnv ref;
       tupleSet types index (Wert.widen (exprType value) (types.get index) fits (value.wert env.toEnv)) old)
      env.toEnv)
      (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest) .running functions
  simp only [stepCore, safe, Bool.false_eq_true, if_false, advance]
  rfl

end Gabbro.Core.Base.Den

end
