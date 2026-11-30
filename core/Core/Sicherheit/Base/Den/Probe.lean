module

public import Core.Sicherheit.Base.Den.Eval

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- A normal outcome cannot be the source of an abrupt propagation. This is the local uniqueness
    fact used by the sequential and loop rules when one branch completes normally. -/
theorem Outcome.propagate_normal_false {result : Option (Ty .value)} {scope : Scope}
    {env : DenEnv scope} {outcome : Outcome result}
    (prop : Outcome.propagate (.normal env) outcome) : False := by
  cases prop

/-- Denotation is functional: two derivations of the same subject have the same outcome. The proof
    is structural induction on the first derivation; comparing it with the second at the same subject
    forces the same constructor, and complementary Boolean guards or an abrupt normal outcome rule
    out every mismatch. Intermediate environments are recovered from the uniqueness of the head
    derivation, so no choice survives in the result. -/
theorem Den.functionalAux {functions : List BFunction} {result : Option (Ty .value)}
    (subject : DenSubject result) (o₁ : Outcome result)
    (left : Den functions subject o₁) :
    ∀ o₂, Den functions subject o₂ → o₁ = o₂ := by
  induction left with
  | empty env =>
      intro o₂ right
      cases right
      rfl
  | seqNormal first second env envMiddle outcome headEval tailEval ihHead ihTail =>
      intro o₂ right
      cases right with
      | seqNormal _ _ _ envMiddle₂ outcome₂ headEval₂ tailEval₂ =>
          have hEq := ihHead _ headEval₂
          subst envMiddle₂
          exact ihTail _ tailEval₂
      | seqAbrupt _ _ _ abrupt₂ _ headEval₂ _ =>
          have hEq := ihHead _ headEval₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
  | seqAbrupt first second env abrupt outcome headEval prop ihHead =>
      intro o₂ right
      cases right with
      | seqAbrupt _ _ _ abrupt₂ _ headEval₂ prop₂ =>
          have hEq := ihHead _ headEval₂
          subst abrupt₂
          exact Outcome.propagate_det prop prop₂
      | seqNormal _ _ _ envMiddle₂ _ headEval₂ _ =>
          have hEq := ihHead _ headEval₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
  | core form env outcome eval ihEval =>
      intro o₂ right
      cases right with
      | core _ _ _ eval₂ => exact ihEval _ eval₂
  | memory form env =>
      intro o₂ right
      cases right
      rfl
  | concurrency form env =>
      intro o₂ right
      cases right
      rfl
  | external form env =>
      intro o₂ right
      cases right
      rfl
  | security form env =>
      intro o₂ right
      cases right
      rfl
  | done env =>
      intro o₂ right
      cases right
      rfl
  | blockNormal first rest env envMiddle outcome headEval tailEval ihHead ihTail =>
      intro o₂ right
      cases right with
      | blockNormal _ _ _ envMiddle₂ _ _ tailEval₂ =>
          have hEq := ihHead _ (by assumption)
          subst envMiddle₂
          exact ihTail _ tailEval₂
      | blockAbrupt _ _ _ _ _ headEval₂ _ =>
          have hEq := ihHead _ headEval₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
  | blockAbrupt first rest env abrupt outcome headEval prop ihHead =>
      intro o₂ right
      cases right with
      | blockAbrupt _ _ _ abrupt₂ _ _ prop₂ =>
          have hEq := ihHead _ (by assumption)
          subst abrupt₂
          exact Outcome.propagate_det prop prop₂
      | blockNormal _ _ _ envMiddle₂ _ headEval₂ _ =>
          have hEq := ihHead _ headEval₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
  | braces block env inner eval ihEval =>
      intro o₂ right
      cases right with
      | braces _ _ inner₂ eval₂ =>
          have hEq := ihEval _ eval₂
          subst inner₂
          rfl
  | letImmutable name ordinary value env =>
      intro o₂ right
      cases right
      rfl
  | letMutable name ordinary written valid value fits env =>
      intro o₂ right
      cases right
      rfl
  | letMutableValue name ordinary value env =>
      intro o₂ right
      cases right
      rfl
  | assign ref visible writable value fits env =>
      intro o₂ right
      cases right
      rfl
  | assignField ref visible writable field index written value fits env =>
      intro o₂ right
      cases right
      rfl
  | iteTrue condition yes no env outcome holds eval ihEval =>
      intro o₂ right
      cases right with
      | iteTrue _ _ _ _ _ _ eval₂ => exact ihEval _ eval₂
      | iteFalse _ _ _ _ _ holds₂ _ =>
          rw [holds] at holds₂
          cases holds₂
  | iteFalse condition yes no env outcome holds eval ihEval =>
      intro o₂ right
      cases right with
      | iteFalse _ _ _ _ _ _ eval₂ => exact ihEval _ eval₂
      | iteTrue _ _ _ _ _ holds₂ _ =>
          rw [holds] at holds₂
          cases holds₂
  | variantZero value arms env zero =>
      intro o₂ right
      cases right with
      | variantZero => rfl
      | variantOk _ _ _ _ safe _ =>
          rw [zero] at safe
          cases safe
  | variantOk value arms env outcome safe eval ihEval =>
      intro o₂ right
      cases right with
      | variantOk _ _ _ _ _ eval₂ => exact ihEval _ eval₂
      | variantZero _ _ _ zero =>
          rw [safe] at zero
          cases zero
  | optionSome value binder ordinary someBranch noneBranch env payload selected outcome inner evalBody shrink ihEvalBody =>
      intro o₂ right
      cases right with
      | optionSome _ _ _ _ _ _ payload₂ selected₂ _ inner₂ evalBody₂ shrink₂ =>
          have hp : payload = payload₂ := by injection selected with h; exact h
          subst payload₂
          have hInner := ihEvalBody _ (by assumption)
          subst inner₂
          rw [shrink, shrink₂]
      | optionNone _ _ _ _ _ _ _ selected₂ _ =>
          rw [selected] at selected₂
          cases selected₂
  | optionNone value binder ordinary someBranch noneBranch env outcome selected eval ihEval =>
      intro o₂ right
      cases right with
      | optionNone _ _ _ _ _ _ _ _ eval₂ => exact ihEval _ eval₂
      | optionSome _ _ _ _ _ _ _ selected₂ _ _ _ =>
          rw [selected] at selected₂
          cases selected₂
  | whileFalse condition measure body env holds =>
      intro o₂ right
      cases right with
      | whileFalse => rfl
      | whileNormal _ _ _ _ holds₂ _ _ _ =>
          rw [holds] at holds₂
          cases holds₂
      | whileBadMeasure _ _ _ _ holds₂ _ _ =>
          rw [holds] at holds₂
          cases holds₂
      | whileAbrupt _ _ _ _ holds₂ _ _ _ =>
          rw [holds] at holds₂
          cases holds₂
  | whileNormal condition measure body env envBody outcome holds evalBody descent loop ihEvalBody ihLoop =>
      intro o₂ right
      cases right with
      | whileNormal _ _ _ envBody₂ _ _ evalBody₂ _ loop₂ =>
          have hEq := ihEvalBody _ (by assumption)
          subst envBody₂
          exact ihLoop _ loop₂
      | whileBadMeasure _ _ _ envBody₂ holds₂ evalBody₂ bad₂ =>
          have hEq := ihEvalBody _ (by assumption)
          subst envBody₂
          exact (bad₂ descent).elim
      | whileAbrupt _ _ _ _ holds₂ abrupt₂ _ evalBody₂ prop₂ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
      | whileFalse _ _ _ _ holds₂ =>
          rw [holds] at holds₂
          cases holds₂
  | whileBadMeasure condition measure body env envBody holds evalBody bad ihEvalBody =>
      intro o₂ right
      cases right with
      | whileBadMeasure _ _ _ envBody₂ _ evalBody₂ _ =>
          have hEq := ihEvalBody _ (by assumption)
          subst envBody₂
          rfl
      | whileNormal _ _ _ envBody₂ _ _ evalBody₂ descent₂ _ =>
          have hEq := ihEvalBody _ (by assumption)
          subst envBody₂
          exact (bad descent₂).elim
      | whileAbrupt _ _ _ _ _ abrupt₂ _ evalBody₂ prop₂ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
      | whileFalse _ _ _ _ holds₂ =>
          rw [holds] at holds₂
          cases holds₂
  | whileAbrupt condition measure body env abrupt outcome holds evalBody prop ihEvalBody =>
      intro o₂ right
      cases right with
      | whileAbrupt _ _ _ _ abrupt₂ _ _ evalBody₂ prop₂ =>
          have hEq := ihEvalBody _ evalBody₂
          subst abrupt₂
          exact Outcome.propagate_det prop prop₂
      | whileNormal _ _ _ _ _ _ evalBody₂ _ _ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
      | whileBadMeasure _ _ _ _ _ _ evalBody₂ _ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
      | whileFalse _ _ _ _ holds₂ =>
          rw [holds] at holds₂
          cases holds₂
  | forRange name ordinary lo hi staticLo staticHi env body outcome eval ihEval =>
      intro o₂ right
      cases right with
      | forRange _ _ _ _ _ _ _ _ _ eval₂ => exact ihEval _ eval₂
  | foreverAbrupt label body env abrupt outcome evalBody prop unmatched ihEvalBody =>
      intro o₂ right
      cases right with
      | foreverAbrupt _ _ _ abrupt₂ _ _ evalBody₂ prop₂ _ =>
          have hEq := ihEvalBody _ evalBody₂
          subst abrupt₂
          exact Outcome.propagate_det prop prop₂
      | foreverNormal _ _ _ _ _ _ evalBody₂ _ _ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
      | foreverBreak label₂ _ _ _ evalBody₂ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
          simp only [denBreakMatches] at unmatched
          cases unmatched
  | foreverBreak label body env pack evalBody ihEvalBody =>
      intro o₂ right
      cases right with
      | foreverBreak _ _ _ _ evalBody₂ => exact ihEvalBody _ evalBody₂
      | foreverAbrupt _ _ _ abrupt₂ _ _ evalBody₂ _ unmatched₂ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
          simp only [denBreakMatches] at unmatched₂
          cases unmatched₂
      | foreverNormal _ _ _ _ _ _ evalBody₂ _ _ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
  | foreverNormal label body env envBody outcome evalBody loop ihEvalBody ihLoop =>
      intro o₂ right
      cases right with
      | foreverNormal _ _ _ envBody₂ _ _ evalBody₂ loop₂ =>
          have hEq := ihEvalBody _ (by assumption)
          subst envBody₂
          exact ihLoop _ loop₂
      | foreverAbrupt _ _ _ abrupt₂ _ _ evalBody₂ _ _ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
          exact (Outcome.propagate_normal_false (by assumption)).elim
      | foreverBreak label₂ _ _ _ evalBody₂ =>
          have hEq := ihEvalBody _ evalBody₂
          cases hEq
  | callMissing callee env missing =>
      intro o₂ right
      cases right with
      | callMissing => rfl
      | callBindFail _ _ _ found _ =>
          rw [missing] at found
          cases found
      | callOk _ _ _ _ _ found _ _ _ _ =>
          rw [missing] at found
          cases found
  | callBindFail callee env fn found failed =>
      intro o₂ right
      cases right with
      | callBindFail => rfl
      | callMissing _ _ missing =>
          rw [found] at missing
          cases missing
      | callOk _ _ fn₂ _ _ found₂ bound₂ _ _ _ =>
          injection found with hfn
          subst fn₂
          rw [failed] at bound₂
          cases bound₂
  | callOk callee env fn calleeEnv outcome found bound inner evalBody finish ihEvalBody =>
      intro o₂ right
      cases right with
      | callOk _ _ fn₂ calleeEnv₂ _ found₂ bound₂ _ evalBody₂ finish₂ =>
          injection found with hfn
          subst fn₂
          have heqv : some calleeEnv.toEnv = some calleeEnv₂.toEnv := bound.symm.trans bound₂
          injection heqv with henv
          have envEq : calleeEnv = calleeEnv₂ := by
            apply DenEnv.ext_get
            intro ty ref
            exact congrArg (fun f : Umgebung fn.parameters.reverse => f (type := ty) ref) henv
          subst calleeEnv₂
          have hInner := ihEvalBody _ evalBody₂
          subst inner
          exact VoidCallResult.det env.toEnv finish finish₂
      | callMissing _ _ missing =>
          rw [found] at missing
          cases missing
      | callBindFail _ _ fn₂ found₂ failed =>
          injection found with hfn
          subst fn₂
          rw [bound] at failed
          cases failed
  | indirectMissing target args env missing =>
      intro o₂ right
      cases right with
      | indirectMissing => rfl
      | indirectBindFail _ _ _ _ _ present _ =>
          rw [missing] at present
          cases present
      | indirectOk _ _ _ _ _ present _ _ _ _ =>
          rw [missing] at present
          cases present
  | indirectBindFail target args env fn present failed =>
      intro o₂ right
      cases right with
      | indirectBindFail => rfl
      | indirectMissing _ _ _ missing =>
          rw [present] at missing
          cases missing
      | indirectOk _ _ _ fn₂ _ present₂ bound₂ _ _ _ =>
          injection present with hfn
          subst fn₂
          rw [failed] at bound₂
          cases bound₂
  | indirectOk target args env fn calleeEnv outcome present bound inner evalBody finish ihEvalBody =>
      intro o₂ right
      cases right with
      | indirectOk _ _ _ fn₂ calleeEnv₂ _ present₂ bound₂ _ evalBody₂ finish₂ =>
          injection present with hfn
          subst fn₂
          have heqv : some calleeEnv.toEnv = some calleeEnv₂.toEnv := bound.symm.trans bound₂
          injection heqv with henv
          have envEq : calleeEnv = calleeEnv₂ := by
            apply DenEnv.ext_get
            intro ty ref
            exact congrArg (fun f : Umgebung fn.parameters.reverse => f (type := ty) ref) henv
          subst calleeEnv₂
          have hInner := ihEvalBody _ evalBody₂
          subst inner
          exact VoidCallResult.det env.toEnv finish finish₂
      | indirectMissing _ _ _ missing =>
          rw [present] at missing
          cases missing
      | indirectBindFail _ _ _ fn₂ present₂ failed =>
          injection present with hfn
          subst fn₂
          rw [bound] at failed
          cases failed
  | returnValueError declared value fits env zero =>
      intro o₂ right
      cases right with
      | returnValueError => rfl
      | returnValueOk _ _ _ _ safe =>
          rw [zero] at safe
          cases safe
  | returnValueOk declared value fits env safe =>
      intro o₂ right
      cases right with
      | returnValueOk => rfl
      | returnValueError _ _ _ _ zero =>
          rw [safe] at zero
          cases zero
  | returnVoid declared env =>
      intro o₂ right
      cases right
      rfl
  | «break» label env =>
      intro o₂ right
      cases right
      rfl
  | letTuple pattern annotation checked value env =>
      intro o₂ right
      cases right
      rfl
  | letOption mutable name ordinary carrier resolved initializer env =>
      intro o₂ right
      cases right
      rfl
  | bindMissing name ordinary written valid call env missing =>
      intro o₂ right
      cases right with
      | bindMissing => rfl
      | bindFail _ _ _ _ _ _ _ found _ =>
          rw [missing] at found
          cases found
      | bindOk _ _ _ _ _ _ fn _ found _ _ _ _ =>
          rw [missing] at found
          cases found
  | bindFail name ordinary written valid call env fn found failed =>
      intro o₂ right
      cases right with
      | bindFail => rfl
      | bindMissing _ _ _ _ _ _ missing =>
          rw [found] at missing
          cases missing
      | bindOk _ _ _ _ _ _ fn₂ _ found₂ bound₂ _ _ _ =>
          injection found with hfn
          subst fn₂
          rw [failed] at bound₂
          cases bound₂
  | bindOk name ordinary written valid call env fn calleeEnv outcome found bound inner evalBody finish ihEvalBody =>
      intro o₂ right
      cases right with
      | bindOk _ _ _ _ _ _ fn₂ calleeEnv₂ _ found₂ bound₂ _ evalBody₂ finish₂ =>
          injection found with hfn
          subst fn₂
          have heqv : some calleeEnv.toEnv = some calleeEnv₂.toEnv := bound.symm.trans bound₂
          injection heqv with henv
          have envEq : calleeEnv = calleeEnv₂ := by
            apply DenEnv.ext_get
            intro ty ref
            exact congrArg (fun f : Umgebung fn.parameters.reverse => f (type := ty) ref) henv
          subst calleeEnv₂
          have hInner := ihEvalBody _ evalBody₂
          subst inner
          exact BindCallResult.det env.toEnv (written.binding name false false) finish finish₂
      | bindMissing _ _ _ _ _ _ missing =>
          rw [found] at missing
          cases missing
      | bindFail _ _ _ _ _ _ fn₂ found₂ failed =>
          injection found with hfn
          subst fn₂
          rw [bound] at failed
          cases failed
  | returnOption declared initializer env =>
      intro o₂ right
      cases right
      rfl
  | narrowOk source visible publicSource lower upper ordered failure env inside =>
      intro o₂ right
      cases right with
      | narrowOk => rfl
      | narrowFailVoid _ _ _ _ _ _ _ _ outside =>
          exact (outside inside).elim
      | narrowFailValueZero _ _ _ _ _ _ _ _ outside _ =>
          exact (outside inside).elim
      | narrowFailValueOk _ _ _ _ _ _ _ _ outside _ =>
          exact (outside inside).elim
  | narrowFailVoid source visible publicSource lower upper ordered declared env outside =>
      intro o₂ right
      cases right with
      | narrowFailVoid => rfl
      | narrowOk _ _ _ _ _ _ _ _ inside =>
          exact (outside inside).elim
      | narrowFailValueZero _ _ _ _ _ _ _ _ inside _ =>
          exact (outside inside).elim
      | narrowFailValueOk _ _ _ _ _ _ _ _ inside _ =>
          exact (outside inside).elim
  | narrowFailValueZero source visible publicSource lower upper ordered declared value fits env outside zero =>
      intro o₂ right
      cases right with
      | narrowFailValueZero => rfl
      | narrowFailValueOk _ _ _ _ _ _ _ _ _ safe =>
          rw [zero] at safe
          cases safe
      | narrowOk _ _ _ _ _ _ _ _ inside =>
          exact (outside inside).elim
      | narrowFailVoid _ _ _ _ _ _ _ _ inside =>
          exact (outside inside).elim
  | narrowFailValueOk source visible publicSource lower upper ordered declared value fits env outside safe =>
      intro o₂ right
      cases right with
      | narrowFailValueOk => rfl
      | narrowFailValueZero _ _ _ _ _ _ _ _ _ zero =>
          rw [safe] at zero
          cases zero
      | narrowOk _ _ _ _ _ _ _ _ inside =>
          exact (outside inside).elim
      | narrowFailVoid _ _ _ _ _ _ _ _ inside =>
          exact (outside inside).elim
  | armsExhausted index payload env =>
      intro o₂ right
      cases right
      rfl
  | nullaryHere label caseName body rest env outcome here eval ihEval =>
      intro o₂ right
      cases right with
      | nullaryHere _ _ _ _ _ _ eval₂ => exact ihEval _ eval₂
      | nullaryLater _ _ _ _ _ later _ =>
          rw [here] at later
          cases later
  | nullaryLater label caseName body rest env outcome later eval ihEval =>
      intro o₂ right
      cases right with
      | nullaryLater _ _ _ _ _ _ eval₂ => exact ihEval _ eval₂
      | nullaryHere _ _ _ _ _ here _ =>
          rw [later] at here
          cases here
  | payloadHere label binder ordinary body rest env value outcome here selected typeEq inner evalBody shrink ihEvalBody =>
      intro o₂ right
      cases right with
      | payloadHere _ _ _ _ _ _ value₂ selected₂ _ inner₂ evalBody₂ shrink₂ =>
          have hv : value = value₂ := by injection selected with h; exact h
          subst value₂
          have hInner := ihEvalBody _ (by assumption)
          subst inner₂
          rw [shrink, shrink₂]
      | payloadLater _ _ _ _ _ _ _ later _ =>
          rw [here] at later
          cases later
  | payloadLater label binder ordinary body rest env outcome later eval ihEval =>
      intro o₂ right
      cases right with
      | payloadLater _ _ _ _ _ _ eval₂ => exact ihEval _ eval₂
      | payloadHere _ _ _ _ _ _ _ here _ =>
          rw [later] at here
          cases here
  | wildcard body nonempty shape env outcome eval ihEval =>
      intro o₂ right
      cases right with
      | wildcard _ _ _ _ _ eval₂ => exact ihEval _ eval₂
  | rangeDone name bounds current fromStart body env past =>
      intro o₂ right
      cases right with
      | rangeDone => rfl
      | rangeStepNormal _ _ _ _ _ _ inside _ _ _ _ _ _ =>
          omega
      | rangeStepAbrupt _ _ _ _ _ _ inside _ _ _ _ _ =>
          omega
  | rangeStepNormal name bounds current fromStart body env outcome inside lower upper inner index evalBody envNext shrunk nextEval ihEvalBody ihNext =>
      intro o₂ right
      cases right with
      | rangeStepNormal _ _ _ _ _ _ _ _ _ _ _ evalBody₂ envNext₂ shrunk₂ nextEval₂ =>
          have hInner := ihEvalBody _ (by assumption)
          subst inner
          have heqv : .normal envNext = .normal envNext₂ := shrunk.symm.trans shrunk₂
          have envEq := DenEnv.eq_of_normal_eq heqv
          subst envNext₂
          exact ihNext _ nextEval₂
      | rangeStepAbrupt _ _ _ _ _ _ _ _ _ _ _ evalBody₂ abrupt₂ shrunk₂ prop₂ =>
          have hInner := ihEvalBody _ (by assumption)
          subst inner
          have habrupt : abrupt₂ = .normal envNext := by
            rw [← shrunk, shrunk₂]
          subst abrupt₂
          exact (Outcome.propagate_normal_false (by assumption)).elim
      | rangeDone _ _ _ _ _ _ past =>
          omega
  | rangeStepAbrupt name bounds current fromStart body env outcome inside lower upper inner index evalBody abrupt shrunk prop ihEvalBody =>
      intro o₂ right
      cases right with
      | rangeStepAbrupt _ _ _ _ _ _ _ _ _ _ _ evalBody₂ abrupt₂ shrunk₂ prop₂ =>
          have hInner := ihEvalBody _ (by assumption)
          subst inner
          have habrupt : abrupt = abrupt₂ := by
            rw [← shrunk, shrunk₂]
          subst abrupt₂
          exact Outcome.propagate_det prop prop₂
      | rangeStepNormal _ _ _ _ _ _ _ _ _ _ _ evalBody₂ envNext₂ shrunk₂ _ =>
          have hInner := ihEvalBody _ (by assumption)
          subst inner
          have habrupt : abrupt = .normal envNext₂ := by
            rw [← shrunk, shrunk₂]
          cases habrupt
          exact (Outcome.propagate_normal_false (by assumption)).elim
      | rangeDone _ _ _ _ _ _ past =>
          omega

/-- Denotation is functional: two derivations of the same subject have the same outcome. -/
theorem Den.functional {functions : List BFunction} {result : Option (Ty .value)}
    {subject : DenSubject result} {o₁ o₂ : Outcome result}
    (left : Den functions subject o₁) (right : Den functions subject o₂) : o₁ = o₂ :=
  Den.functionalAux subject o₁ left o₂ right

end Gabbro.Core.Base.Den

end
