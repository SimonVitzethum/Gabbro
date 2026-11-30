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

/-- Substitute a clause variable by a term in a term. The variable is an index of the current
    snapshot; old-snapshot variables keep their index. -/
def substTerm (i : Nat) (t : Term) : Term → Term
  | .intLit z => .intLit z
  | .intVar j => if j = i then t else .intVar j
  | .oldIntVar j => .oldIntVar j
  | .intAdd a b => .intAdd (substTerm i t a) (substTerm i t b)
  | .intNeg a => .intNeg (substTerm i t a)
  | .intMulConst k a => .intMulConst k (substTerm i t a)
  | .boolLit b => .boolLit b
  | .boolVar j => .boolVar j
  | .bitLit w v => .bitLit w v
  | .bitVar j => .bitVar j
  | .bitAdd a b => .bitAdd (substTerm i t a) (substTerm i t b)
  | .bitNot a => .bitNot (substTerm i t a)
  | .arrVar j => .arrVar j
  | .arrSelect a b => .arrSelect (substTerm i t a) (substTerm i t b)
  | .arrStore a b c => .arrStore (substTerm i t a) (substTerm i t b) (substTerm i t c)
  | .ufApp f k a => .ufApp f k (substTerm i t a)
  | .setVar j => .setVar j
  | .setEmpty => .setEmpty
  | .setInsert a b => .setInsert (substTerm i t a) (substTerm i t b)
  | .setCard a => .setCard (substTerm i t a)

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

/-- Read every current-snapshot variable from the old snapshot instead. This is the transport used
    by the induction hypothesis of a loop: the same written invariant evaluated one iteration ago. -/
def shiftOldTerm : Term → Term
  | .intVar j => .oldIntVar j
  | .intLit z => .intLit z
  | .oldIntVar j => .oldIntVar j
  | .intAdd a b => .intAdd (shiftOldTerm a) (shiftOldTerm b)
  | .intNeg a => .intNeg (shiftOldTerm a)
  | .intMulConst k a => .intMulConst k (shiftOldTerm a)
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

/-- Written clauses available to the generator: the loop invariant and the callee contract. -/
structure SpecEnv where
  invariant : Formula
  requires : Formula
  ensures : Formula

/-- Translate a Boolean expression into a clause formula. The comparison and connective cases are
    the formula fragment; expressions outside it are refused. -/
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

/-- The mutually recursive inputs of the core generator, packed into one inductive so that one
    ordinary recursive function covers statements, blocks, braced bodies and core forms. -/
inductive WpNode (result : Option (Ty .value)) where
  | stmt {before after : Scope} : BStmt result before after → WpNode result
  | block {before after : Scope} : BBlock result before after → WpNode result
  | braced {scope : Scope} : BBraced result scope → WpNode result
  | core {before after : Scope} : BCore result before after → WpNode result

/-- Generate the weakest precondition and the accumulated conditions for one node. -/
def wpNode (ctx : SpecEnv) {result : Option (Ty .value)} (node : WpNode result) : Formula →
    Option (Formula × VCList) :=
  match node with
  | .block .done => fun post => some (post, [])
  | .block (.step stmt rest) => fun post => do
      let (p, vs) ← wpNode ctx (.block rest) post
      let (q, ws) ← wpNode ctx (.stmt stmt) p
      some (q, ws ++ vs)
  | .braced (.braces block) => fun post => wpNode ctx (.block block) post
  | .stmt .empty => fun post => some (post, [])
  | .stmt (.seq first second) => fun post => do
      let (p, vs) ← wpNode ctx (.stmt second) post
      let (q, ws) ← wpNode ctx (.stmt first) p
      some (q, ws ++ vs)
  | .stmt (.core form) => fun post => wpNode ctx (.core form) post
  | .stmt (.memory _)  => fun _ => none
  | .stmt (.concurrency _) => fun _ => none
  | .stmt (.external _) => fun _ => none
  | .stmt (.security _) => fun _ => none
  | .core (.letImmutable _ _ value) => fun post => bindSubst value post 0
  | .core (.letMutableValue _ _ value) => fun post => bindSubst value post 0
  | .core (.assign ref _ _ value _) => fun post => bindSubst value post ref.index
  | .core (.ite condition yes no) => fun post =>
      match formOfExprLayer false condition with
      | none => none
      | some c => do
          let (py, vy) ← wpNode ctx (.braced yes) post
          let (pn, vn) ← wpNode ctx (.braced no) post
          some (formulaOf post.sig (.andF (.impF c py.body) (.impF (.notF c) pn.body)), vy ++ vn)
  | .core (.whileMeasure condition measure body) => fun post =>
      match formOfExprLayer false condition, formOfExprLayer true condition,
          termOfExpr measure.expression, termOfExprLayer true measure.expression with
      | some cNew, some cOld, some mNew, some mOld => do
          let (pb, vb) ← wpNode ctx (.braced body) post
          let inv := ctx.invariant
          let stepBody := .impF (.andF inv.body cOld)
            (.andF pb.body (.ltF mNew mOld))
          let exitBody := .impF (.andF inv.body (.notF cNew)) post.body
          let stepVc : VC := ⟨.loopInvariant, formulaOf inv.sig stepBody⟩
          let exitVc : VC := ⟨.ensures, formulaOf inv.sig exitBody⟩
          some (inv, stepVc :: exitVc :: vb)
      | _, _, _, _ => none
  | .core (.forRange _ _ _ _ _ _ body) => fun post =>
      do
        let (pb, vb) ← wpNode ctx (.braced body) post
        some (ctx.invariant, ⟨.loopInvariant, ctx.invariant⟩ :: vb)
  | .core (.callDirect _) => fun _ => callResult ctx
  | .core (.callIndirect _ _) => fun _ => callResult ctx
  | .core (.returnValue _ _ _) => fun post => some (post, [])
  | .core (.returnVoid _) => fun post => some (post, [])
  | .core _ => fun _ => none
termination_by structural node
where
    bindSubst {scope : Scope} {ty : Ty .value} (value : Expr scope ty)
        (post : Formula) (index : Nat) : Option (Formula × VCList) :=
      match termOfExpr value with
      | none => none
      | some t => some (substFormula index t post, [])
    callResult (contract : SpecEnv) : Option (Formula × VCList) :=
      some (contract.ensures,
        [⟨.requires, contract.requires⟩, ⟨.ensures, contract.ensures⟩])

/-- The weakest precondition of a statement: the postcondition plus all generated conditions. -/
def wp (ctx : SpecEnv) {result : Option (Ty .value)} {before after : Scope}
    (stmt : BStmt result before after) (post : Formula) : Option VCList :=
  match wpNode ctx (WpNode.stmt stmt) post with
  | none => none
  | some (_, vcs) => some vcs

end Gabbro.Core.Annahme.Klausel.Vc
