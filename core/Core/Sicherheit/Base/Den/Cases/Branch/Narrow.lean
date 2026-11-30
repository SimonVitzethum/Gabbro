module

public import Core.Sicherheit.Base.Den.Cases.Branch.Compose

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A source value inside the written intersection enters a narrowed local, and the trailing done
     block pops itself; the resulting normal target is exactly the constructor's outcome. -/
theorem denSound_narrowOk {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (source : Local before (.int lo hi))
    (visible : source.visible) (publicSource : source.binding.secret = false)
    (lower upper : Int) (ordered : lower ≤ upper) (failure : NarrowFailure result before)
    (env : DenEnv before)
    (inside : lower ≤ (env.toEnv source).wert ∧ (env.toEnv source).wert ≤ upper) :
    let binding := narrowBinding source lower upper
    let snapshot : Wert binding.type := by
      dsimp only [binding, narrowBinding]
      exact ⟨(env.toEnv source).wert, max_le (env.toEnv source).unten inside.1,
        le_min (env.toEnv source).oben inside.2⟩
    ∀ rest : BCont (binding :: before),
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.narrowElse source visible publicSource lower upper ordered failure) env)
        rest functions) c ∧ DenTarget functions rest
          (Outcome.top (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv binding snapshot)) :
            Outcome result (binding :: before))) c := by
  intro binding snapshot rest
  apply Den.coreNormalSound env
    (.narrowElse source visible publicSource lower upper ordered failure)
    (Umgebung.erweitere env.toEnv binding snapshot) rest
  change Option.getD
    (stepCore env.toEnv functions
      (.narrowElse source visible publicSource lower upper ordered failure)
      (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest)
    (mk env.toEnv BCont.nil .running functions) =
    mk (Umgebung.erweitere env.toEnv binding snapshot)
      (BCont.cons (BFrame.block (BBlock.done : BBlock result (binding :: before) (binding :: before)))
        rest) .running functions
  simp only [stepCore]
  rw [dif_pos inside]
  rfl

/-- A zero divisor in a failing value narrow cannot occur: every typed expression has a nonzero
     divisor. The constructor is therefore uninhabited and the case follows. -/
theorem denSound_narrowFailValueZero {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (source : Local before (.int lo hi))
    (visible : source.visible) (publicSource : source.binding.secret = false)
    (lower upper : Int) (ordered : lower ≤ upper)
    (expected ty : Ty .value) (declared : result = some expected)
    (value : Expr before ty) (fits : Fits ty expected) (env : DenEnv before)
    (outside : ¬ (lower ≤ (env.toEnv source).wert ∧ (env.toEnv source).wert ≤ upper))
    (zero : exprDividesByZero env.toEnv value = true) :
    let binding := narrowBinding source lower upper
    ∀ rest : BCont (binding :: before),
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.narrowElse source visible publicSource lower upper ordered
          (.value declared value fits)) env) rest functions) c ∧
        DenTarget functions rest
          (Outcome.top (.error .ungueltigerWert : Outcome result (binding :: before))) c := by
  intro binding rest
  exact (Den.returnValueError_impossible (functions := functions) declared value fits env zero).elim

/-- A failing void narrow returns without binding: the return search from the core step and the
     target agree, and the scope-erased witness carries the source environment. -/
theorem denSound_narrowFailVoid {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (source : Local before (.int lo hi))
    (visible : source.visible) (publicSource : source.binding.secret = false)
    (lower upper : Int) (ordered : lower ≤ upper) (declared : result = none)
    (env : DenEnv before)
    (outside : ¬ (lower ≤ (env.toEnv source).wert ∧ (env.toEnv source).wert ≤ upper)) :
    let binding := narrowBinding source lower upper
    ∀ rest : BCont (binding :: before),
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.narrowElse source visible publicSource lower upper ordered
          (.void declared)) env) rest functions) c ∧
        DenTarget functions rest
          (Outcome.top (.returned none : Outcome result (binding :: before))) c := by
  intro binding rest
  apply Den.coreReturnSound env
    (.narrowElse source visible publicSource lower upper ordered (.void declared))
    none ⟨env.toEnv⟩ rest
    ((seekReturn none env.toEnv functions
      (restCont (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest)).getD
      (mk env.toEnv BCont.nil (.done none) functions))
  · change Option.getD
      (stepCore env.toEnv functions
        (.narrowElse source visible publicSource lower upper ordered (.void declared))
        (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest)
      (mk env.toEnv BCont.nil .running functions) = _
    simp only [stepCore]
    rw [dif_neg outside]
    rcases seekReturn_isSome none env.toEnv functions
        (restCont (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest) with
      ⟨c, hc⟩
    rw [hc]
    rfl
  · rfl

/-- A failing value narrow with a nonzero divisor returns the widened value. -/
theorem denSound_narrowFailValueOk {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (source : Local before (.int lo hi))
    (visible : source.visible) (publicSource : source.binding.secret = false)
    (lower upper : Int) (ordered : lower ≤ upper)
    {expected ty : Ty .value} (declared : result = some expected)
    (value : Expr before ty) (fits : Fits ty expected) (env : DenEnv before)
    (outside : ¬ (lower ≤ (env.toEnv source).wert ∧ (env.toEnv source).wert ≤ upper))
    (safe : exprDividesByZero env.toEnv value = false) :
    let binding := narrowBinding source lower upper
    ∀ rest : BCont (binding :: before),
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.narrowElse source visible publicSource lower upper ordered
          (.value declared value fits)) env) rest functions) c ∧
        DenTarget functions rest
          (Outcome.top (.returned (some ⟨expected,
            Wert.widen (exprType value) expected fits (value.wert env.toEnv)⟩) :
              Outcome result (binding :: before))) c := by
  intro binding rest
  let slot : Option Slot := some ⟨expected,
    Wert.widen (exprType value) expected fits (value.wert env.toEnv)⟩
  apply Den.coreReturnSound env
    (.narrowElse source visible publicSource lower upper ordered (.value declared value fits))
    slot ⟨env.toEnv⟩ rest
    ((seekReturn slot env.toEnv functions
      (restCont (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest)).getD
      (mk env.toEnv BCont.nil (.done slot) functions))
  · change Option.getD
      (stepCore env.toEnv functions
        (.narrowElse source visible publicSource lower upper ordered (.value declared value fits))
        (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest)
      (mk env.toEnv BCont.nil .running functions) = _
    simp only [stepCore]
    rw [dif_neg outside]
    rcases seekReturn_isSome slot env.toEnv functions
        (restCont (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest) with
      ⟨c, hc⟩
    rw [hc]
    rfl
  · rfl

end Gabbro.Core.Base.Den

end
