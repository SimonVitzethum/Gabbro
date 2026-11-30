module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A tuple binding with no fitting slot halts at the invalid-value reason. -/
theorem denSound_letTuple {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {first second : Ty .value} {types : List (Ty .value)}
    (pattern : TuplePattern) (annotation : Option WrittenType)
    (checked : pattern.valid before annotation (first :: second :: types))
    (value : Expr before (tupleType (first :: second :: types))) (env : DenEnv before) :
    ∀ rest : BCont (pattern.bindings (tupleTypes value) ++ before),
      ∃ c, BaseSteps (startOfSubject
          (DenSubject.core (result := result) (.letTuple pattern annotation checked value) env)
          rest functions) c ∧
        DenTarget functions rest
          (match prependSlots env.toEnv
              (tupleNamedSlots pattern (tupleTypes value) (value.wert env.toEnv))
              (pattern.bindings (tupleTypes value)) with
           | none => (.error .ungueltigerWert : Outcome result (pattern.bindings (tupleTypes value) ++ before))
           | some extended => (.normal (DenEnv.ofEnv extended) : Outcome result (pattern.bindings (tupleTypes value) ++ before))) c := by
  intro rest
  cases h : prependSlots env.toEnv
      (tupleNamedSlots pattern (tupleTypes value) (value.wert env.toEnv))
      (pattern.bindings (tupleTypes value)) with
  | none =>
      apply Den.coreErrorSound env (.letTuple pattern annotation checked value) .ungueltigerWert rest
        (mk env.toEnv BCont.nil (.held .ungueltigerWert) functions)
      · unfold startOfSubject
        change Option.getD (stepCore env.toEnv functions (.letTuple pattern annotation checked value)
          (BBlock.done : BBlock result (pattern.bindings (tupleTypes value) ++ before)
            (pattern.bindings (tupleTypes value) ++ before)) rest)
          (mk env.toEnv BCont.nil .running functions) =
          mk env.toEnv BCont.nil (.held .ungueltigerWert) functions
        simp only [stepCore, h, Option.getD, mk]
      · rfl
  | some extended =>
      apply Den.coreNormalSound env (.letTuple pattern annotation checked value) extended rest
      · unfold startOfSubject
        change Option.getD (stepCore env.toEnv functions (.letTuple pattern annotation checked value)
          (BBlock.done : BBlock result (pattern.bindings (tupleTypes value) ++ before)
            (pattern.bindings (tupleTypes value) ++ before)) rest)
          (mk env.toEnv BCont.nil .running functions) =
          mk extended
            (BCont.cons (BFrame.block (BBlock.done :
              BBlock result (pattern.bindings (tupleTypes value) ++ before)
                (pattern.bindings (tupleTypes value) ++ before))) rest)
            .running functions
        simp only [stepCore, h, Option.getD, advance, mk]

end Gabbro.Core.Base.Den

end
