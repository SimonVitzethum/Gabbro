module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A `forRange` statement enters the range subject under the trailing done block. For a normal
    completion that extra block frame is popped by one more machine step; abrupt outcomes skip it
    in `seekReturn`/`seekBreak`, and errors are continuation-independent. -/
theorem denSound_forRange {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (name : Identifier) (ordinary : ordinaryLocal name)
    (lo : Expr before (.int low lowHi)) (hi : Expr before (.int highLo high))
    (staticLo : lo.static) (staticHi : hi.static) (env : DenEnv before)
    (body : BBraced result ((denRangeBounds name env.toEnv lo hi).binding :: before))
    (outcome : Outcome result before)
    (eval : Den functions (DenSubject.range name (denRangeBounds name env.toEnv lo hi)
      (lo.wert env.toEnv).wert (le_refl _) body env) outcome)
    (ih : DenSound eval) :
    ∀ rest : BCont before,
      (∀ (label : Identifier) (pack : EnvPack), outcome = .broke label pack →
        (seekBreak label functions rest).isSome = true) →
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.forRange name ordinary lo hi staticLo staticHi body) env) rest functions) c ∧
        DenTarget functions rest outcome c := by
  intro rest caught
  cases body with
  | braces block =>
      let bounds := denRangeBounds name env.toEnv lo hi
      let rangeRest : BCont (DenSubject.range name bounds (lo.wert env.toEnv).wert
          (le_refl _) (.braces block) env).scope :=
        BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest
      have start :
          startOfSubject (DenSubject.core
            (.forRange name ordinary lo hi staticLo staticHi (.braces block)) env) rest functions =
            startOfSubject (DenSubject.range name bounds (lo.wert env.toEnv).wert
              (le_refl _) (.braces block) env) rangeRest functions := by
        by_cases inside : (lo.wert env.toEnv).wert ≤ (hi.wert env.toEnv).wert
        · simp only [startOfSubject, stepCore, denRangeBounds, restCont, bounds, inside, dif_pos]
          rfl
        · have hnot : ¬ (lo.wert env.toEnv).wert ≤ bounds.stop := by
            simpa only [bounds, denRangeBounds] using inside
          simp only [startOfSubject, stepCore, denRangeBounds, restCont, bounds, inside, hnot,
            dif_pos, dif_neg]
          rfl
      rcases ih rangeRest with ⟨cMid, runMid, targetMid⟩
      cases outcome with
      | normal envFinal =>
          have hc : cMid = mk envFinal.toEnv rangeRest .running functions := by
            change cMid = mk envFinal.toEnv rangeRest .running functions at targetMid
            exact targetMid
          subst cMid
          refine ⟨mk envFinal.toEnv rest .running functions, ?_, ?_⟩
          · rw [start]
            refine runMid.tail ?_
            refine .tail ?step .refl
            change baseStep (mk envFinal.toEnv rangeRest .running functions) =
              some (mk envFinal.toEnv rest .running functions)
            simp only [baseStep, mk, stepFrameTotal, stepBlock]
          · simp only [DenTarget]
            rfl
      | returned value =>
          refine ⟨cMid, ?_, ?_⟩
          · rw [start]
            exact runMid
          · simpa only [DenTarget, seekReturn] using targetMid
      | broke label pack =>
          have sbSome : (seekBreak label functions rest).isSome = true := caught label pack rfl
          rcases Option.isSome_iff_exists.mp sbSome with ⟨next, hnext⟩
          have hnextRange : seekBreak label functions rangeRest = some next := by
            simpa only [rangeRest, seekBreak] using hnext
          refine ⟨cMid, ?_, ?_⟩
          · rw [start]
            exact runMid
          · simp only [DenTarget] at targetMid ⊢
            rcases targetMid with ⟨envS, hc⟩
            refine ⟨envS, ?_⟩
            rw [hc]
            rw [hnextRange]
            rfl
      | error kind =>
          refine ⟨cMid, ?_, ?_⟩
          · rw [start]
            exact runMid
          · simpa only [DenTarget] using targetMid

end Gabbro.Core.Base.Den

end
