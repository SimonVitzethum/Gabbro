module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupplyF
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupply
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SchleifenZeilen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A call oracle built from a measured table charges the call site on top of
    the callee's own cost. -/
theorem tabelle_oracleGut (table : KostenTabelle) :
    oracleGut (fun callee site => (table.lookup callee).map (site + ·)) := by
  intro name site v lookup
  cases h : table.lookup name with
  | none =>
      simp only [h, Option.map_none] at lookup
      cases lookup
  | some cost =>
      simp only [h, Option.map_some] at lookup
      cases lookup
      exact Nat.le_add_right _ _

private theorem keinLoop_singletonF (b : Befehl) (art : KostenTaktart)
    (h : kostenTaktart b = art) (noStart : art ≠ .schleifenStart)
    (noTest : art ≠ .schleifenTest) : KeinLoopbefehl [b] := by
  apply KeinLoopbefehl.einzel
  · intro ha; exact noStart (h.symm.trans ha)
  · intro ha; exact noTest (h.symm.trans ha)

private theorem keinLoop_callInstructionF (call : DirectCall scope) (bind : Option (Ty .value)) :
    KeinLoopbefehl [callInstruction call bind] := by
  apply KeinLoopbefehl.einzel <;> simp only [callInstruction, kostenTaktart] <;> decide

private theorem keinLoop_optionOperandF (slot : Nat) (value : OptionInitializer scope count) :
    KeinLoopbefehl (optionOperand slot value).code := by
  cases value with
  | absent => simpa only [optionOperand, Fragment.leer] using (KeinLoopbefehl.nil : KeinLoopbefehl [])
  | present value _ => simpa only [optionOperand] using expr_keinLoop value slot

private theorem keinLoop_optionInstructionF (slot : Nat) (value : OptionInitializer scope count) :
    KeinLoopbefehl [optionInstruction slot value] := by
  apply KeinLoopbefehl.einzel <;> simp only [optionInstruction, kostenTaktart] <;> decide

private theorem keinLoop_accessCodeF (form : Access before after) :
    KeinLoopbefehl (accessCode form).code := by
  cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    repeat' first
      | exact KeinLoopbefehl.nil
      | exact keinLoop_narrowTestListF _ _ _ _
      | exact keinLoop_narrowFailureF _
      | exact keinLoop_narrowCodeF _ _ _
      | exact keinLoop_callInstructionF _ _
      | exact keinLoop_optionOperandF _ _
      | exact keinLoop_optionInstructionF _ _
      | exact keinLoop_accessCodeF _
      | exact expr_keinLoop _ _
      | apply KeinLoopbefehl.append
      | exact keinLoop_singletonF _ _ rfl
          (by simp only [kostenTaktart]; decide) (by simp only [kostenTaktart]; decide)

private theorem keinLoop_of_taktartF {code : List Befehl}
    (noLoop : ∀ b ∈ code, kostenTaktart b ≠ .schleifenStart ∧
      kostenTaktart b ≠ .schleifenTest) : KeinLoopbefehl code := by
  intro i b lookup
  exact noLoop b (List.mem_of_getElem? lookup)

private theorem keinLoop_narrowFailureF (failure : NarrowFailure result scope) :
    KeinLoopbefehl (narrowFailureCode failure).code := by
  cases failure with
  | void _ => exact keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide)
  | value _ payload _ =>
      exact KeinLoopbefehl.append (expr_keinLoop payload 0)
        (keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide))

private theorem keinLoop_narrowTestListF (source : Nat) (lower upper : Int) (len : Nat) :
    KeinLoopbefehl (narrowTest source lower upper len) := by
  apply keinLoop_of_taktartF
  intro b mem
  simp only [narrowTest, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [kostenTaktart]; decide
  · cases lower <;> simp only [signedLiteral, kostenTaktart] <;> decide
  · simp only [kostenTaktart]; decide
  · simp only [kostenTaktart]; decide
  · cases upper <;> simp only [signedLiteral, kostenTaktart] <;> decide
  · simp only [kostenTaktart]; decide
  · simp only [kostenTaktart]; decide
  · simp only [kostenTaktart]; decide

private theorem keinLoop_narrowCodeF (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) : KeinLoopbefehl (narrowCode source lower upper failure).code := by
  have noTest : ∀ b ∈ narrowTest source.index lower upper (narrowFailureCode failure).code.length,
      kostenTaktart b ≠ .schleifenStart ∧ kostenTaktart b ≠ .schleifenTest := by
    apply narrowTest_all
    · simp only [kostenTaktart]; decide
    · cases lower <;> simp only [signedLiteral, kostenTaktart] <;> decide
    · cases upper <;> simp only [signedLiteral, kostenTaktart] <;> decide
    · simp only [kostenTaktart]; decide
    · simp only [kostenTaktart]; decide
    · simp only [kostenTaktart]; decide
    · simp only [kostenTaktart]; decide
    · simp only [kostenTaktart]; decide
  simp only [narrowCode]
  exact KeinLoopbefehl.append (KeinLoopbefehl.append (keinLoop_of_taktartF noTest)
    (keinLoop_narrowFailureF failure))
    (keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide))

/-- A leaf statement emits no loop instruction. -/
theorem keinLoop_leafF (tree : Stmt result before after) (leaf : IstBlattStmt tree) :
    KeinLoopbefehl (stmt tree).code := by
  cases tree <;> simp only [IstBlattStmt] at leaf
  all_goals try exact False.elim leaf
  all_goals simp only [stmt, Fragment.mitScope, Fragment.mitScope_code, Fragment.anhaengen,
    Fragment.einzel, callCode, releaseFragment, narrowCode, narrowFailureCode,
    List.append_assoc]
  all_goals
    repeat' first
      | exact KeinLoopbefehl.nil
      | exact keinLoop_narrowTestListF _ _ _ _
      | exact keinLoop_narrowFailureF _
      | exact keinLoop_narrowCodeF _ _ _
      | exact keinLoop_callInstructionF _ _
      | exact keinLoop_optionOperandF _ _
      | exact keinLoop_optionInstructionF _ _
      | exact keinLoop_accessCodeF _
      | exact expr_keinLoop _ _
      | exact argsCode_keinLoop _ _
      | apply KeinLoopbefehl.append
      | exact keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide)
      | solve_by_elim

end Gabbro.Core.Beobachtung
