module

public import Core.Sicherheit.Ref.Policy.Scan
public import Core.Ast.Program.StatementGrammar
public import Core.Ast.Program.WrittenTypeGrammar
public import Core.Ast.LowLevel.Exec.ModuleLoad.Syntax

@[expose] public section

-- Agreement of the full parser with the trusted policy reader for the three parts whose source
-- production lives in the tree. Clauses, domains, budgets, `protected` parts and `Genuine`
-- descriptors are covered in AgreementParts, which adds their small source readers and records
-- the gap to the full grammar.
-- A statement read by `Parse` reduces to these productions through `Syntax.parse_iff`, so
-- each theorem below is the agreement for every text whose parse uses that production.

namespace Gabbro.Core.Policy

open Gabbro.Core.Text
open Gabbro.Core.Ast

/-- The release information held by a parsed statement. -/
def releaseOfStmt : Statement result scope → Option ReleaseDecl
| ⟨_, .release channel value _ _ _⟩ => some ⟨channel, value.binding.name.val⟩
| _ => none

/-- The label information held by a written type. -/
def labelOfWrittenType : WrittenType → Option LabelDecl
| .classified secret _ => some ⟨secret⟩
| _ => none

/-- The interface information held by a module-load tree. -/
def interfaceOfModule : LowLevel.ModuleTree form → Option InterfaceDecl
| .loadModule _ bytes «interface» _ _ => some ⟨bytes.val, «interface».val⟩
| _ => none

/-- Agreement for releases: the tokens of the `Stmt.release` production read by PolicyParse
    give exactly the release extracted from the parse tree. -/
theorem PolicyReleaseParseAgreementAussage {scope lo hi input rest channel} (result : Option (Ty .value))
    (value : Local scope (.int lo hi)) (visible : value.visible)
    (projection : ReleaseProjektion) (domain : projection.eingang = (lo, hi))
    (projectionRead : ReleaseProjektionReads lo hi input projection (semicolon :: rest)) :
    releaseAt (keyword "release" :: .natural channel :: comma ::
      .word value.binding.name.val :: comma :: input) =
      releaseOfStmt (⟨scope, Stmt.release (result := result) channel value visible projection domain⟩ :
        Statement result scope) := by
  simp only [releaseAt, releaseRest, releaseOfStmt, keyword, comma]
  rfl

/-- Agreement for labels: the tokens of the `classified` type production read by PolicyParse
    give exactly the label extracted from the parse tree. -/
theorem PolicyLabelParseAgreementAussage {scope input base rest secret}
    (read : TypeReads scope input base (closeParen :: rest)) :
    labelAt (.punctuation ['@'] :: (printTypeLevel secret).value :: openParen :: input) =
      labelOfWrittenType (.classified secret base) := by
  cases secret <;> rfl

/-- Agreement for module interfaces: every `ModuleTree` production token list read by
    PolicyParse gives exactly the interface extracted from the parse tree. -/
theorem PolicyInterfaceParseAgreementAussage {form} (tree : LowLevel.ModuleTree form)
    (tokens : List Token) (prod : tree.production tokens) :
    interfaceAt tokens = interfaceOfModule tree := by
  cases tree <;> simp only [LowLevel.ModuleTree.production] at prod <;> subst tokens <;> rfl

/-- For every text the full parser reads as a module form, the trusted interface reader agrees
    with the interface extracted from the parse tree. -/
theorem PolicyInterfaceTextAgreementAussage {text : RawText} {form : LowLevel.ModuleForm}
    {tree : LowLevel.ModuleTree form} (parsed : LowLevel.ModuleParse text tree) :
    ∃ tokens, interfaceAt tokens = interfaceOfModule tree := by
  obtain ⟨_, pieces, lex, derives⟩ := parsed
  rcases derives with ⟨production, children⟩
  rcases production with ⟨located, symbols, prod⟩
  exact ⟨located.map LocatedToken.value, PolicyInterfaceParseAgreementAussage tree _ prod⟩

end Gabbro.Core.Policy
