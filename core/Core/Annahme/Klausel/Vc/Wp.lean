/-
  File:      core/Core/Annahme/Klausel/Vc/Wp.lean
  Subject:   The verification-condition generator for the core statement group.

  Every obligation produced here is a `Formula` of the pinned clause language; the generator
  never invents a clause form and never checks a program-specific fact outside that language.
  A program is accepted iff every generated condition is decided `valid`. The generator covers
  let/assign, ite, sequence, whileMeasure with a written invariant and measure, forRange, call and
  return; the other statement groups are refused (`none`) in this stage.
-/
module

public import Core.Annahme.Klausel.Vc.Bridge
public import Core.Annahme.Klausel.Decision

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Base
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel

/-- One verification condition: its clause kind and the closed formula that must be valid. -/
structure VC where
  kind : ClauseKind
  formula : Formula

/-- A finite list of verification conditions, in generation order. -/
abbrev VCList := List VC

/-- All conditions of a program are valid. -/
def VCsValid (vcs : VCList) : Prop :=
  ∀ vc ∈ vcs, Gabbro.Core.Annahme.Klausel.decide vc.formula = Decision.valid

/-- Substitute a clause variable by a term in a term. Old-snapshot variables are
    never substituted. Every variable sort substitutes uniformly, so a substituted
    formula stays inside the clause language for integer, boolean, bit-vector,
    array and set arguments alike. -/
def substTerm (i : Nat) (t : Term) : Term → Term
  | .intLit z => .intLit z
  | .intVar j => if j = i then t else .intVar j
  | .oldIntVar j => .oldIntVar j
  | .intAdd a b => .intAdd (substTerm i t a) (substTerm i t b)
  | .intNeg a => .intNeg (substTerm i t a)
  | .intMulConst k a => .intMulConst k (substTerm i t a)
  | .boolLit b => .boolLit b
  | .boolVar j => if j = i then t else .boolVar j
  | .bitLit w v => .bitLit w v
  | .bitVar j => if j = i then t else .bitVar j
  | .bitAdd a b => .bitAdd (substTerm i t a) (substTerm i t b)
  | .bitNot a => .bitNot (substTerm i t a)
  | .arrVar j => if j = i then t else .arrVar j
  | .arrSelect a b => .arrSelect (substTerm i t a) (substTerm i t b)
  | .arrStore a b c => .arrStore (substTerm i t a) (substTerm i t b) (substTerm i t c)
  | .ufApp f k a => .ufApp f k (substTerm i t a)
  | .setVar j => if j = i then t else .setVar j
  | .setEmpty => .setEmpty
  | .setInsert a b => .setInsert (substTerm i t a) (substTerm i t b)
  | .setCard a => .setCard (substTerm i t a)
  | .intMul a b => .intMul (substTerm i t a) (substTerm i t b)

/-- Substitute in a formula body. -/
def substForm (i : Nat) (t : Term) : Form → Form
  | .truth => .truth
  | .falsity => .falsity
  | .notF f => .notF (substForm i t f)
  | .andF a b => .andF (substForm i t a) (substForm i t b)
  | .orF a b => .orF (substForm i t a) (substForm i t b)
  | .impF a b => .impF (substForm i t a) (substForm i t b)
  | .eqF a b => .eqF (substTerm i t a) (substTerm i t b)
  | .leF a b => .leF (substTerm i t a) (substTerm i t b)
  | .ltF a b => .ltF (substTerm i t a) (substTerm i t b)
  | .memF a b => .memF (substTerm i t a) (substTerm i t b)
  | .forallIntF j lo hi f => .forallIntF j lo hi (substForm i t f)
  | .forallIndexF j a f => .forallIndexF j (substTerm i t a) (substForm i t f)
  | .forallSetF j a f => .forallSetF j (substTerm i t a) (substForm i t f)

/-- Substitute in a closed formula, keeping its finite domain. -/
def substFormula (i : Nat) (t : Term) (φ : Formula) : Formula :=
  ⟨φ.sig, substForm i t φ.body⟩

/-- Read a current-snapshot variable from the old snapshot instead. -/
def shiftOldTerm : Term → Term
  | .intVar j => .oldIntVar j
  | .intLit z => .intLit z
  | .oldIntVar j => .oldIntVar j
  | .intAdd a b => .intAdd (shiftOldTerm a) (shiftOldTerm b)
  | .intNeg a => .intNeg (shiftOldTerm a)
  | .intMulConst k a => .intMulConst k (shiftOldTerm a)
  | .intMul a b => .intMul (shiftOldTerm a) (shiftOldTerm b)
  | a => a

/-- Transport a whole formula to the old snapshot. -/
def shiftOldForm : Form → Form
  | .truth => .truth
  | .falsity => .falsity
  | .notF f => .notF (shiftOldForm f)
  | .andF a b => .andF (shiftOldForm a) (shiftOldForm b)
  | .orF a b => .orF (shiftOldForm a) (shiftOldForm b)
  | .impF a b => .impF (shiftOldForm a) (shiftOldForm b)
  | .eqF a b => .eqF (shiftOldTerm a) (shiftOldTerm b)
  | .leF a b => .leF (shiftOldTerm a) (shiftOldTerm b)
  | .ltF a b => .ltF (shiftOldTerm a) (shiftOldTerm b)
  | .memF a b => .memF (shiftOldTerm a) (shiftOldTerm b)
  | .forallIntF j lo hi f => .forallIntF j lo hi (shiftOldForm f)
  | .forallIndexF j a f => .forallIndexF j (shiftOldTerm a) (shiftOldForm f)
  | .forallSetF j a f => .forallSetF j (shiftOldTerm a) (shiftOldForm f)

/-- Read an old-snapshot variable from the current snapshot instead. At a
    function entry the old snapshot repeats the entry state, so entry values
    read the same under both snapshots; unshifting the ensures precondition
    keeps the check exact on the diagonal the run link uses, instead of
    refusing over unrelated old snapshots. -/
def unshiftOldTerm : Term → Term
  | .oldIntVar j => .intVar j
  | .intLit z => .intLit z
  | .intVar j => .intVar j
  | .intAdd a b => .intAdd (unshiftOldTerm a) (unshiftOldTerm b)
  | .intNeg a => .intNeg (unshiftOldTerm a)
  | .intMulConst k a => .intMulConst k (unshiftOldTerm a)
  | .intMul a b => .intMul (unshiftOldTerm a) (unshiftOldTerm b)
  | a => a

/-- Transport a whole formula back to the current snapshot. -/
def unshiftOldForm : Form → Form
  | .truth => .truth
  | .falsity => .falsity
  | .notF f => .notF (unshiftOldForm f)
  | .andF a b => .andF (unshiftOldForm a) (unshiftOldForm b)
  | .orF a b => .orF (unshiftOldForm a) (unshiftOldForm b)
  | .impF a b => .impF (unshiftOldForm a) (unshiftOldForm b)
  | .eqF a b => .eqF (unshiftOldTerm a) (unshiftOldTerm b)
  | .leF a b => .leF (unshiftOldTerm a) (unshiftOldTerm b)
  | .ltF a b => .ltF (unshiftOldTerm a) (unshiftOldTerm b)
  | .memF a b => .memF (unshiftOldTerm a) (unshiftOldTerm b)
  | .forallIntF j lo hi f => .forallIntF j lo hi (unshiftOldForm f)
  | .forallIndexF j a f => .forallIndexF j (unshiftOldTerm a) (unshiftOldForm f)
  | .forallSetF j a f => .forallSetF j (unshiftOldTerm a) (unshiftOldForm f)

/-- Written clauses available to the generator: the loop invariant and the callee contract. -/
structure SpecEnv where
  invariant : Formula
  requires : Formula
  ensures : Formula

/-- Translate a Boolean expression into a clause formula. Comparisons and connectives are the
    formula fragment; expressions outside it are refused. -/
def formOfExprLayer (old : Bool) {scope : Scope} : Expr scope .bool → Option Form
  | .trueLit => some .truth
  | .falseLit => some .falsity
  | .not e => match formOfExprLayer old e with | some f => some (.notF f) | none => none
  | .logic .and l r =>
      match formOfExprLayer old l, formOfExprLayer old r with
      | some a, some b => some (.andF a b)
      | _, _ => none
  | .logic .or l r =>
      match formOfExprLayer old l, formOfExprLayer old r with
      | some a, some b => some (.orF a b)
      | _, _ => none
  | .variable ref _ _ =>
      if old then none else some (.eqF (.boolVar ref.index) (.boolLit true))
  | .compare op l r =>
      match termOfExprLayer old l, termOfExprLayer old r with
      | some a, some b =>
          match op with
          | .eq => some (.eqF a b)
          | .ne => some (.notF (.eqF a b))
          | .lt => some (.ltF a b)
          | .le => some (.leF a b)
          | .gt => some (.ltF b a)
          | .ge => some (.leF b a)
      | _, _ => none
  | _ => none

/-- Build a closed formula from a body over a given signature. -/
def formulaOf (sig : Signature) (body : Form) : Formula := ⟨sig, body⟩

end Gabbro.Core.Annahme.Klausel.Vc

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Base
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel

mutual

@[expose] def wpBlock (ctx : SpecEnv) {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) (post : Formula) : Option (Formula × VCList) :=
  match block with
  | .done => some (post, [])
  | .step stmt rest => do
      let (p, vs) ← wpBlock ctx rest post
      let (q, ws) ← wpStmt ctx stmt p
      some (q, ws ++ vs)

@[expose] def wpStmt (ctx : SpecEnv) {result : Option (Ty .value)} {before after : Scope}
    (stmt : BStmt result before after) (post : Formula) : Option (Formula × VCList) :=
  match stmt with
  | .empty => some (post, [])
  | .seq first second => do
      let (p, vs) ← wpStmt ctx second post
      let (q, ws) ← wpStmt ctx first p
      some (q, ws ++ vs)
  | .core form => wpCore ctx form post
  | .memory _ | .concurrency _ | .external _ | .security _ => none

@[expose] def wpBraced (ctx : SpecEnv) {result : Option (Ty .value)} {scope : Scope}
    (body : BBraced result scope) (post : Formula) : Option (Formula × VCList) :=
  match body with
  | .braces block => wpBlock ctx block post

@[expose] def wpCore (ctx : SpecEnv) {result : Option (Ty .value)} {before after : Scope}
    (form : BCore result before after) (post : Formula) : Option (Formula × VCList) :=
  match form with
  | .letImmutable _ _ value
  | .letMutableValue _ _ value =>
      match termOfExpr value with
      | none => none
      | some t => some (substFormula 0 t post, [])
  | .assign ref _ _ value _ =>
      match termOfExpr value with
      | none => none
      | some t => some (substFormula ref.index t post, [])
  | .ite condition yes no =>
      match formOfExprLayer false condition with
      | none => none
      | some c => do
          let (py, vy) ← wpBraced ctx yes post
          let (pn, vn) ← wpBraced ctx no post
          some (formulaOf post.sig (.andF (.impF c py.body) (.impF (.notF c) pn.body)), vy ++ vn)
  | .whileMeasure condition measure body =>
      match formOfExprLayer false condition, formOfExprLayer true condition,
          termOfExpr measure.expression, termOfExprLayer true measure.expression with
      | some cNew, some cOld, some mNew, some mOld => do
          let (pb, vb) ← wpBraced ctx body post
          let inv := ctx.invariant
          let stepBody := .impF (.andF inv.body cOld)
            (.andF pb.body (.ltF mNew mOld))
          let exitBody := .impF (.andF inv.body (.notF cNew)) post.body
          some (inv, ⟨.loopInvariant, formulaOf inv.sig stepBody⟩ ::
            ⟨.ensures, formulaOf inv.sig exitBody⟩ :: vb)
      | _, _, _, _ => none
  | .forRange _ _ _ _ _ _ body => do
      let (pb, vb) ← wpBraced ctx body post
      some (ctx.invariant, ⟨.loopInvariant, ctx.invariant⟩ :: vb)
  | .callDirect _ =>
      some (ctx.ensures, [⟨.requires, ctx.requires⟩, ⟨.ensures, ctx.ensures⟩])
  | .callIndirect _ _ =>
      some (ctx.ensures, [⟨.requires, ctx.requires⟩, ⟨.ensures, ctx.ensures⟩])
  | .returnValue _ _ _ => some (post, [])
  | .returnVoid _ => some (post, [])
  | _ => none

end

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Base
open Gabbro.Core.Annahme.Klausel

/-- The verification conditions generated for a statement. -/
@[expose] def wp (ctx : SpecEnv) {result : Option (Ty .value)} {before after : Scope}
    (stmt : BStmt result before after) (post : Formula) : Option VCList :=
  match wpStmt ctx stmt post with
  | none => none
  | some (_, vcs) => some vcs

end Gabbro.Core.Annahme.Klausel.Vc
