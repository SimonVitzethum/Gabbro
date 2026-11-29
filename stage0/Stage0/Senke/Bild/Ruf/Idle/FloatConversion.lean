module

public import Stage0.Senke.Bild.Ruf.Idle.Expression
public import Stage0.Senke.Gleit.Native.SourceCode
public import Stage0.Senke.Anweisung.Faelle.Hilfen

@[expose] public section

namespace Gabbro.Stage0.Senke

open Gabbro.Grammatik Runner.IR

variable {D : Deklaration}

theorem integerLiteralBranch_withIdle {Γ : Ctx} {Λ : List (Res D)} {ty : Ty}
    (value : Expr D Γ Λ ty) {α : Type} (leftLiteral rightLiteral : Int → α) (left right : Unit → α)
    (literals : ∀ n, leftLiteral n = rightLiteral n) (other : left () = right ()) :
    integerLiteralBranch (ruE value) leftLiteral left = integerLiteralBranch value rightLiteral right := by
  cases value <;> first | exact other | exact literals _

private theorem widePosition_withIdle {Γ : Ctx} {Λ : List (Res D)} {lo hi : Int}
    (value : Expr D Γ Λ (.int lo hi)) (start fuel : Nat) :
    ruE (WideFloat.position value start fuel) = WideFloat.position (ruE value) start fuel := by
  cases fuel with
  | zero =>
    conv_lhs => rw [WideFloat.position.eq_def]
    conv_rhs => erw [WideFloat.position.eq_def]
    rfl
  | succ fuel =>
    conv_lhs => rw [WideFloat.position.eq_def]
    conv_rhs => erw [WideFloat.position.eq_def]
    simp only [ruE, widePosition_withIdle value start (fuel / 2),
      widePosition_withIdle value (start + fuel / 2 + 1) (fuel - fuel / 2)]
    rfl
termination_by fuel
decreasing_by all_goals omega

private theorem ruE_intUpper_cast {Γ : Ctx} {Λ : List (Res D)} {n m : Nat}
    (eq : n = m) (value : Expr D Γ Λ (.int 0 n)) :
    ruE (cast (congrArg (fun x : Nat => Expr D Γ Λ (.int 0 x)) eq) value) =
    cast (congrArg (fun x : Nat => Expr D.mitRuhe (Γ.map tyR) (Λ.map resR) (.int 0 x)) eq) (ruE value) := by
  cases eq
  rfl

private theorem wideLogarithm_withIdle {Γ : Ctx} {Λ : List (Res D)} {lo hi : Int}
    (w : Nat) (value : Expr D Γ Λ (.int lo hi)) :
    ruE (WideFloat.logarithm w value) = WideFloat.logarithm w (ruE value) := by
  have source := ruE_intUpper_cast (Nat.zero_add w) (WideFloat.position (WideFloat.magnitude w value) 0 w)
  have magnitude : ruE (WideFloat.magnitude w value) = WideFloat.magnitude w (ruE value) := rfl
  have position := widePosition_withIdle (WideFloat.magnitude w value) 0 w
  rw [magnitude] at position
  exact source.trans (congrArg (cast (congrArg
    (fun x : Nat => Expr D.mitRuhe (Γ.map tyR) (Λ.map resR) (.int 0 x)) (Nat.zero_add w))) position)

private theorem wideGuard_withIdle {Γ : Ctx} {Λ : List (Res D)} {lo hi : Int}
    (w : Nat) (value : Expr D Γ Λ (.int lo hi)) :
    ruE (WideFloat.guard w value) = WideFloat.guard w (ruE value) := by
  simp only [WideFloat.guard, WideFloat.quotient, WideFloat.sticky, WideFloat.denominator,
    WideFloat.shift, WideFloat.magnitude, WideFloat.zero, ruE, wideLogarithm_withIdle]
  rfl

private theorem wideIndex_withIdle {Γ : Ctx} {Λ : List (Res D)} {lo hi : Int}
    (w : Nat) (value : Expr D Γ Λ (.int lo hi)) :
    ruE (WideFloat.index w value) = WideFloat.index w (ruE value) := by
  simp only [WideFloat.index, ruE, wideLogarithm_withIdle]
  rfl

theorem computedFloatOfE_withIdle (L : Lay D) {Γ : Ctx} {Λ : List (Res D)} {lo hi : Int}
    (value : Expr D Γ Λ (.int lo hi)) (dest reserved : Nat) :
    computedFloatOfE L.withIdle (ruE value) dest reserved = computedFloatOfE L value dest reserved := by
  let w := WideFloat.width lo hi
  have flag := funext (lowE_withIdle L reserved true
    (.lt (WideFloat.magnitude w value) (.lit (2 ^ 55))))
  have sign := funext (lowE_withIdle L reserved true (.lt value (.lit 0)))
  have small := funext (lowE_withIdle L reserved true (WideFloat.small value))
  have guard := funext (lowE_withIdle L reserved true (WideFloat.guard w value))
  have index := funext (lowE_withIdle L reserved true (WideFloat.index w value))
  have plain := funext (lowE_withIdle L reserved true value)
  simp only [WideFloat.magnitude, WideFloat.small, WideFloat.zero, ruE] at flag sign small
  erw [wideGuard_withIdle] at guard
  erw [wideIndex_withIdle] at index
  have smallCode := funext fun j => congrArg (nativeIntegerFloatL true j) small
  have scaleCode (j : Nat) := congr (congrArg (nativeFloatScaleL (j + 1)) sign) index
  have largeCode := funext fun j =>
    congr (congrArg (nativeFPWordL (.mul .f64) j) (congrArg (nativeIntegerFloatL true j) guard)) (scaleCode j)
  unfold computedFloatOfE
  split
  · exact congrArg (nativeIntegerFloatL true dest) plain
  · split
    · exact congrArg (nativeIntegerFloatL false dest) plain
    · unfold wideComputedFloatOfE
      exact (congrFun (congr (congrArg (routineChooseL dest) flag) smallCode) _).trans
        (congrArg (routineChooseL dest _ _) largeCode)

end Gabbro.Stage0.Senke
