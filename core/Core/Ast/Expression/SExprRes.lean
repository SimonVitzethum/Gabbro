module

public import Core.Ast.Semantik.BatchRegistry
public import Core.Ast.Expression.Surface
public import Core.Ast.Program.HeaderTokens

@[expose] public section

namespace Gabbro.Core.Ast.SExpr

open Gabbro.Core.Text
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Waechter

/-- The contextual word that spells the result reference. -/
def resultName : Identifier :=
  keywordName 'r' ['e', 's', 'u', 'l', 't'] (by decide) (by
    intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide)

theorem resultName_ordinary : ordinaryLocal resultName := by
  unfold ordinaryLocal ordinaryAtomWord resultName
  simp only [keywordName]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

def printResult : PrintedToken := resultName.print

structure ResArgs (scope : Scope) where
  {type : Ty .value}
  ref : Local scope type
  visible : ref.visible
  ordinary : ordinaryLocal ref.binding.name
  named : ref.binding.name.val = "result".toList

/-- Inventory key `surface.SExpr.res`. The word `result` names the value bound by a
    postcondition: in the model it is sugar for the variable form at the result local of
    the enclosing contract context. The rule admits only a local named `result`; its tree
    is that variable, so meaning and duties are inherited without a new constructor. -/
def res (scope : Scope) : Surface.Rule (.expression scope) (ResArgs scope) where
  tree := fun a => (Expr.variable a.ref a.visible a.ordinary).typed
  production := fun a tokens => tokens = [.word a.ref.binding.name.val]

theorem res_print (scope : Scope) (a : ResArgs scope) :
    (res scope).production a (((Category.expression scope).printPieces ((res scope).tree a)).map PrintedToken.value) := by
  rfl

theorem res_reads (scope : Scope) (a : ResArgs scope) {tokens : List Token}
    (read : (res scope).production a tokens) :
    (Category.expression scope).reads tokens ((res scope).tree a) := by
  change tokens = [.word a.ref.binding.name.val] at read
  subst tokens
  exact .atom (.variable a.ref a.visible a.ordinary) (.stop noOperatorAtEnd)

theorem res_erfuellbar (scope : Scope) (a : ResArgs scope) : (res scope).Satisfiable :=
  Surface.Rule.satisfiableOfPrint a (res_print scope a)

theorem res_entry (scope : Scope) (a : ResArgs scope) : (res scope).Entry where
  reads := fun b _ => res_reads scope b
  prints := res_print scope
  erfuellbar := res_erfuellbar scope a

/-- Preservation statement: the `result` spelling reads and prints exactly the result
    variable and keeps the registered meaning and duties of the variable form. -/
def ResSugarAussage : Prop :=
  ∀ (scope : Scope) (a : ResArgs scope),
    (res scope).Entry ∧
    (res scope).production a (((Category.expression scope).printPieces ((res scope).tree a)).map PrintedToken.value) ∧
    Nonempty (RegistryEntry ``Expr.variable (exprSchema ``Expr.variable))

theorem resSugar : ResSugarAussage := by
  intro scope a
  exact ⟨res_entry scope a, res_print scope a, ⟨variableEntry⟩⟩

/-- The premise bundle of the sugar statement is jointly satisfiable: a scope with a
    local named `result` elaborates the spelling to the result variable. -/
def ResPremisesSatisfiableAussage : Prop :=
  ∃ (scope : Scope) (a : ResArgs scope),
    (res scope).production a (((Category.expression scope).printPieces ((res scope).tree a)).map PrintedToken.value)

theorem res_premises_erfuellbar : ResPremisesSatisfiableAussage := by
  let sc : Scope := [⟨resultName, .bool, false, false, false⟩]
  let a : ResArgs sc := ⟨.here, ⟨trivial, trivial⟩, resultName_ordinary, rfl⟩
  exact ⟨sc, a, res_print sc a⟩

end Gabbro.Core.Ast.SExpr
