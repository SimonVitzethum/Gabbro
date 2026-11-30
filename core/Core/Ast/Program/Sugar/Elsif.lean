module

public import Core.Ast.Program.BatchSurface
public import Core.Ast.Semantik.BatchRegistry

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text
open Gabbro.Core.Ast.Surface
open Gabbro.Core.Ast.Semantik
open Maschine Katalog Waechter

namespace Elsif

/-- Inventory key `surface.SAnw.elsif`. An ordered else-if arm is sugar for a nested
    `if`: its tree is the `Stmt.ite` that the arm denotes, so meaning, typing and every
    duty are inherited from the `ite` registry entry and no kernel constructor is added. -/
def elsif (scope : Scope) (result : Option (Ty .value)) : Rule (.statement scope result) (IfArgs scope result) where
  tree := fun a => ⟨scope, .ite a.condition a.yes a.no⟩
  production := fun a tokens => ∃ input first more,
    tokens = ifKeyword :: input ∧ ExprReads scope 0 input a.condition first ∧
    BlockReads result scope first a.yes (elseKeyword :: more) ∧ BlockReads result scope more a.no []

theorem elsif_print (args : IfArgs scope result) :
    (elsif scope result).production args
      (((Category.statement scope result).printPieces ((elsif scope result).tree args)).map PrintedToken.value) := by
  change (elsif scope result).production args (Stmt.ite args.condition args.yes args.no).printTokens
  unfold elsif
  simp only [Stmt.printTokens, Stmt.printPieces, BracedBlock.printPieces, Expr.printTokens,
    printOpenBrace, printCloseBrace, ifName, elseName, Identifier.print, printPunctuation,
    PrintedToken.unquoted, keywordName, ifKeyword, elseKeyword, String.reduceToList,
    List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc]
  refine ⟨args.condition.printTokens ++ args.yes.printPieces.map PrintedToken.value ++
      elseKeyword :: args.no.printPieces.map PrintedToken.value,
    args.yes.printPieces.map PrintedToken.value ++ elseKeyword :: args.no.printPieces.map PrintedToken.value,
    args.no.printPieces.map PrintedToken.value, ?_, ?_, ?_, ?_⟩
  · simpa only [Expr.printTokens, elseKeyword, String.reduceToList, List.append_assoc]
  · have hb : ¬ Continues 0
        (args.yes.printPieces.map PrintedToken.value ++ elseKeyword ::
          args.no.printPieces.map PrintedToken.value) := by
      cases args.yes with
      | braces body =>
        simp only [BracedBlock.printPieces, printOpenBrace, printPunctuation,
          PrintedToken.unquoted, String.reduceToList, List.map_append, List.map_cons,
          List.map_nil, List.cons_append]
        exact noOperatorAtOpenBrace
    simpa only [List.append_assoc] using (args.condition.printReads hb)
  · exact args.yes.printReads _
  · simpa only [List.append_nil] using args.no.printReads []

theorem elsif_reads (scope : Scope) (result : Option (Ty .value)) (args : IfArgs scope result)
    (read : (elsif scope result).production args tokens) :
    (Category.statement scope result).reads tokens ((elsif scope result).tree args) := by
  obtain ⟨input, first, more, rfl, condRead, yesRead, noRead⟩ := read
  exact .ite condRead yesRead noRead

theorem elsif_erfuellbar (scope : Scope) (result : Option (Ty .value)) :
    (elsif scope result).Satisfiable := by
  let args : IfArgs scope result := ⟨.trueLit, .braces .done, .braces .done⟩
  exact Surface.Rule.satisfiableOfPrint args (elsif_print args)

theorem elsif_entry (scope : Scope) (result : Option (Ty .value)) : (elsif scope result).Entry where
  reads := fun a _ => elsif_reads scope result a
  prints := elsif_print
  erfuellbar := elsif_erfuellbar scope result

/-- Preservation statement: the else-if spelling reads and prints the nested `if` it denotes
    and keeps the registered meaning and duties of the `ite` constructor. -/
def ElsifSugarAussage : Prop :=
  ∀ (scope : Scope) (result : Option (Ty .value)) (a : IfArgs scope result),
    (elsif scope result).Entry ∧
    (elsif scope result).production a
      (((Category.statement scope result).printPieces ((elsif scope result).tree a)).map PrintedToken.value) ∧
    Nonempty (RegistryEntry ``Stmt.ite (stmtSchema ``Stmt.ite))

theorem elsifSugar : ElsifSugarAussage := by
  intro scope result a
  exact ⟨elsif_entry scope result, elsif_print a, ⟨ifElseEntry⟩⟩

/-- The premise bundle is jointly satisfiable: there is a real executed `if` step whose spelling
    is produced by the else-if rule. -/
def ElsifPremisesSatisfiableAussage (platform : Plattform) (start : AussenStart) : Prop :=
  ∃ a : IfArgs [] none,
    (elsif [] none).production a
      (((Category.statement [] none).printPieces ((elsif [] none).tree a)).map PrintedToken.value) ∧
    (ifElseForm ([], none)).ErfuellbarAm platform start a

theorem elsif_premises_erfuellbar (platform : Plattform) (start : AussenStart) :
    ElsifPremisesSatisfiableAussage platform start := by
  obtain ⟨a, _, real⟩ := ifElse_erfuellbar platform start true
  exact ⟨a, elsif_print a, real⟩

end Elsif

end Gabbro.Core.Ast
