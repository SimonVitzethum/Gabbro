module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RestLaderEintritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A generated fragment declares no entry for any context. Only
    `Fragment.rumpf` installs entries, and no source generator uses it. -/
def OhneEintritte (p : Fragment) : Prop := ∀ c, p.eintritte c = none

theorem ohneEintritte_einzel (b : Befehl) : OhneEintritte (Fragment.einzel b) := by
  intro c
  rfl

theorem ohneEintritte_leer : OhneEintritte Fragment.leer := by
  intro c
  rfl

theorem ohneEintritte_anhaengen {p q : Fragment} (hp : OhneEintritte p) (hq : OhneEintritte q) :
    OhneEintritte (p.anhaengen q) := by
  intro c
  change (p.eintritte c).or ((q.eintritte c).map (fun n => n + p.code.length)) = none
  rw [hp c, hq c]
  rfl

theorem ohneEintritte_mitScope (p : Fragment) (scope : Scope) (hp : OhneEintritte p) :
    OhneEintritte (p.mitScope scope) := by
  intro c
  change p.eintritte c = none
  exact hp c

theorem ohneEintritte_mitGrenzen (p : Fragment) (before after : Scope) (hp : OhneEintritte p) :
    OhneEintritte (p.mitGrenzen before after) := by
  intro c
  change p.eintritte c = none
  exact hp c

theorem ohneEintritte_schleifen {p : Fragment} (hp : OhneEintritte p)
    (schleifen : List (Nat × SchleifenGrenze)) :
    OhneEintritte ({ p with schleifen := schleifen }) := by
  intro c
  change p.eintritte c = none
  exact hp c

theorem ohneEintritte_leer_code (code : List Befehl) :
    OhneEintritte ({ Fragment.leer with code := code } : Fragment) := by
  intro c
  change Fragment.leer.eintritte c = none
  rfl

theorem ohneEintritte_releaseFragment (channel source : Nat) (secret : Bool)
    (projection : ReleaseProjektion) :
    OhneEintritte (releaseFragment channel source secret projection) := by
  intro c
  rfl

theorem ohneEintritte_matchPrepend (rest : MatchCode) (arm : Fragment) (payloadScope : Option Scope)
    (hrest : OhneEintritte rest.body) (harm : OhneEintritte arm) :
    OhneEintritte ((rest.prepend arm payloadScope).body) := by
  cases payloadScope with
  | none =>
      change OhneEintritte
        ((arm.anhaengen (.einzel (.springe (rest.body.code.length + 1)))).anhaengen rest.body)
      exact ohneEintritte_anhaengen (ohneEintritte_anhaengen harm (ohneEintritte_einzel _)) hrest
  | some scope =>
      change OhneEintritte
        (((arm.anhaengen ((Fragment.einzel (.blockEnde 1)).mitScope scope)).anhaengen
          (.einzel (.springe (rest.body.code.length + 1)))).anhaengen rest.body)
      exact ohneEintritte_anhaengen
        (ohneEintritte_anhaengen
          (ohneEintritte_anhaengen harm (ohneEintritte_mitScope _ _ (ohneEintritte_einzel _)))
          (ohneEintritte_einzel _)) hrest

mutual

theorem expr_ohneEintritte (slot : Nat) {scope : Scope} {type : Ty .value} (e : Expr scope type) :
    OhneEintritte (expr slot e) :=
  match e with
  | .lit value => by intro c; rfl
  | .binary op left right => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte slot left) (expr_ohneEintritte (slot + 1) right))
      (ohneEintritte_einzel _)
  | .trueLit => by intro c; rfl
  | .falseLit => by intro c; rfl
  | .variable ref visible ordinary => by intro c; rfl
  | .negativeLit value => by intro c; rfl
  | .neg operand => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte slot operand) (ohneEintritte_einzel _)
  | .not operand => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte slot operand) (ohneEintritte_einzel _)
  | .div left right nonzero => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte slot left) (expr_ohneEintritte (slot + 1) right))
      (ohneEintritte_einzel _)
  | .compare op left right => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte slot left) (expr_ohneEintritte (slot + 1) right))
      (ohneEintritte_einzel _)
  | .logic op left right => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte slot left) (ohneEintritte_einzel _))
      (expr_ohneEintritte slot right)
  | .arrayValue items principal fits => by
    exact ohneEintritte_anhaengen (itemCode_ohneEintritte slot items) (ohneEintritte_einzel _)
  | .arrayIndex base index lower upper => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte slot base) (expr_ohneEintritte (slot + 1) index))
      (ohneEintritte_einzel _)
  | .tupleValue first second rest => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen
        (ohneEintritte_anhaengen (expr_ohneEintritte slot first) (expr_ohneEintritte (slot + 1) second))
        (itemCode_ohneEintritte (slot + 2) rest))
      (ohneEintritte_einzel _)
  | .tupleField base index => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte slot base) (ohneEintritte_einzel _)
  | .recordValue ref args fields fits => by
    exact ohneEintritte_anhaengen (labeledCode_ohneEintritte slot args) (ohneEintritte_einzel _)
  | .recordField base field index written => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte slot base) (ohneEintritte_einzel _)
  | .variantValue ref label index written ordinary available payload => by
    exact ohneEintritte_anhaengen (caseCode_ohneEintritte slot payload) (ohneEintritte_einzel _)
  | .textLiteral decoded => by intro c; rfl
  | .textConcat left right => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte slot left) (expr_ohneEintritte (slot + 1) right))
      (ohneEintritte_einzel _)
  | .textIndex base offset => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte slot base) (expr_ohneEintritte (slot + 1) offset))
      (ohneEintritte_einzel _)
  | .substring base first last => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen
        (ohneEintritte_anhaengen (expr_ohneEintritte slot base) (expr_ohneEintritte (slot + 1) first))
        (expr_ohneEintritte (slot + 2) last))
      (ohneEintritte_einzel _)
  | .textLength base => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte slot base) (ohneEintritte_einzel _)
  | .optionIsSome ref visible ordinary => by
    exact ohneEintritte_anhaengen (ohneEintritte_einzel _) (ohneEintritte_einzel _)

termination_by structural e

theorem itemCode_ohneEintritte (slot : Nat) {scope : Scope} {types : List (Ty .value)}
    (items : ExprItems scope types) : OhneEintritte (itemCode slot items) :=
  match items with
  | .empty => ohneEintritte_leer
  | .next head tail => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte slot head) (itemCode_ohneEintritte (slot + 1) tail)
termination_by structural items

theorem labeledCode_ohneEintritte (slot : Nat) {scope : Scope} {labels : List Identifier}
    {types : List (Ty .value)} (items : LabeledItems scope labels types) :
    OhneEintritte (labeledCode slot items) :=
  match items with
  | .empty => ohneEintritte_leer
  | .next label head tail => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte slot head) (labeledCode_ohneEintritte (slot + 1) tail)
termination_by structural items

theorem caseCode_ohneEintritte (slot : Nat) {scope : Scope} {type : Option (Ty .value)}
    (payload : CasePayload scope type) : OhneEintritte (caseCode slot payload) :=
  match payload with
  | .nullary parenthesized => ohneEintritte_leer
  | .value expression => expr_ohneEintritte slot expression
termination_by structural payload

end

theorem argsCode_ohneEintritte (slot : Nat) {scope : Scope} :
    (args : List (TypedExpr scope)) → OhneEintritte (argsCode slot args)
  | [] => ohneEintritte_leer
  | value :: rest => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte slot value.2) (argsCode_ohneEintritte (slot + 1) rest)

theorem callCode_ohneEintritte {scope : Scope} (call : DirectCall scope) (bind : Option (Ty .value)) :
    OhneEintritte (callCode call bind) := by
  exact ohneEintritte_anhaengen (argsCode_ohneEintritte 0 call.args) (ohneEintritte_einzel _)

theorem optionOperand_ohneEintritte (slot : Nat) {scope : Scope} {count : Nat}
    (value : OptionInitializer scope count) : OhneEintritte (optionOperand slot value) := by
  cases value with
  | absent => exact ohneEintritte_leer
  | present expression fits => exact expr_ohneEintritte slot expression

theorem optionCode_ohneEintritte (slot : Nat) {scope : Scope} {count : Nat}
    (value : OptionInitializer scope count) : OhneEintritte (optionCode slot value) := by
  exact ohneEintritte_anhaengen (optionOperand_ohneEintritte slot value) (ohneEintritte_einzel _)

theorem accessCode_ohneEintritte {before after : Scope} (form : Access before after) :
    OhneEintritte (accessCode form) :=
  match form with
  | .load _ _ written _ region _ _ index mode => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte 0 index) (ohneEintritte_einzel _))
      (ohneEintritte_einzel _)
  | .store region _ _ index value mode => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte 0 index) (expr_ohneEintritte 1 value))
      (ohneEintritte_einzel _)
  | .swap _ _ written _ region _ _ index value mode => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen
        (ohneEintritte_anhaengen (expr_ohneEintritte 0 index) (expr_ohneEintritte 1 value))
        (ohneEintritte_einzel _))
      (ohneEintritte_einzel _)
  | .vergleicheTausche _ _ written _ region _ _ index expected neu mode => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen
        (ohneEintritte_anhaengen
          (ohneEintritte_anhaengen (expr_ohneEintritte 0 index) (expr_ohneEintritte 1 expected))
          (expr_ohneEintritte 2 neu))
        (ohneEintritte_einzel _))
      (ohneEintritte_einzel _)
  | .holeUndAddiere _ _ written _ region _ _ index betrag mode => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen
        (ohneEintritte_anhaengen (expr_ohneEintritte 0 index) (expr_ohneEintritte 1 betrag))
        (ohneEintritte_einzel _))
      (ohneEintritte_einzel _)
  | .erwarte _ _ written _ region _ _ index marker mode => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte 0 index) (ohneEintritte_einzel _))
      (ohneEintritte_einzel _)
  | .veroeffentliche region _ _ index value mode => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte 0 index) (expr_ohneEintritte 1 value))
      (ohneEintritte_einzel _)
  | .zaun mode => by
    exact ohneEintritte_einzel _
termination_by structural form

mutual

theorem stmt_ohneEintritte {result : Option (Ty .value)} {before after : Scope}
    (s : Stmt result before after) : OhneEintritte (stmt s) :=
  match s with
  | .letValue name ordinary value => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .assignVar ref visible writable value fits => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .ret declared value fits => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .ite condition yes no => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen
        (ohneEintritte_anhaengen
          (ohneEintritte_anhaengen (expr_ohneEintritte 0 condition) (ohneEintritte_einzel _))
          (bracedBlock_ohneEintritte yes))
        (ohneEintritte_einzel _))
      (bracedBlock_ohneEintritte no)
  | .retVoid declared => ohneEintritte_einzel (.rueckVoid : Befehl)
  | .letMutable name ordinary written valid value fits => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .directCall call => callCode_ohneEintritte call none
  | .bindDirect name ordinary written valid call => callCode_ohneEintritte call (some written.type)
  | .whileBounded condition bound static nonnegative overflow body => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen
        (ohneEintritte_anhaengen
          (ohneEintritte_anhaengen
            (ohneEintritte_anhaengen (expr_ohneEintritte 0 bound) (ohneEintritte_einzel _))
            (expr_ohneEintritte 0 condition))
          (ohneEintritte_schleifen (ohneEintritte_einzel _) _))
        (bracedBlock_ohneEintritte body))
      (ohneEintritte_einzel _)
  | @Stmt.forRange _ scope low lowHi highLo high name ordinary loExpr hiExpr staticBounds overflow body => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen
        (ohneEintritte_anhaengen
          (ohneEintritte_anhaengen
            (ohneEintritte_anhaengen
              (ohneEintritte_anhaengen (expr_ohneEintritte 0 loExpr) (expr_ohneEintritte 1 hiExpr))
              (ohneEintritte_einzel _))
            (ohneEintritte_mitScope _ _ (ohneEintritte_schleifen (ohneEintritte_einzel _) _)))
          (bracedBlock_ohneEintritte body))
        (ohneEintritte_mitScope _ _ (ohneEintritte_einzel _)))
      (ohneEintritte_mitScope _ _ (ohneEintritte_einzel _))
  | .tupleBind pattern annotation checked value => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .assignField ref visible writable field index written value fits => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .letMutableValue name ordinary value => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .variantMatch value arms => by
    exact ohneEintritte_anhaengen
      (ohneEintritte_anhaengen (expr_ohneEintritte 0 value) (ohneEintritte_einzel _))
      (variantArms_ohneEintritte arms)
  | .letOption mutable name ordinary carrier resolved value => by
    exact ohneEintritte_anhaengen (optionCode_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .retOption declared value => by
    exact ohneEintritte_anhaengen (optionCode_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .letRegion name ordinary region visible receiverOrdinary initializer =>
    ohneEintritte_einzel (.bindeRegion region.index initializer)
  | .forever label body => by
    exact ohneEintritte_anhaengen (bracedBlock_ohneEintritte body) (ohneEintritte_einzel _)
  | .access form => accessCode_ohneEintritte form
  | .emit channel value visible => ohneEintritte_einzel (.emit channel value.index)
  | .release channel value visible projection domain => by
    exact ohneEintritte_mitScope _ _ (ohneEintritte_releaseFragment channel value.index value.binding.secret projection)
  | .narrowElse source _ _ lower upper _ failure => by
    refine ohneEintritte_mitScope _ _ ?_
    have fallback : OhneEintritte (narrowFailureCode failure) := by
      cases failure with
      | void _ => exact ohneEintritte_einzel _
      | value _ payload _ =>
        exact ohneEintritte_anhaengen (expr_ohneEintritte 0 payload) (ohneEintritte_einzel _)
    exact ohneEintritte_anhaengen (ohneEintritte_anhaengen (ohneEintritte_leer_code _) fallback)
      (ohneEintritte_einzel _)

termination_by structural s

theorem block_ohneEintritte {result : Option (Ty .value)} {before after : Scope}
    (b : Block result before after) : OhneEintritte (block b) :=
  match b with
  | .done => ohneEintritte_leer
  | .step first rest => by
    exact ohneEintritte_anhaengen (stmt_ohneEintritte first) (block_ohneEintritte rest)
termination_by structural b

theorem bracedBlock_ohneEintritte {result : Option (Ty .value)} {before : Scope}
    (b : BracedBlock result before) : OhneEintritte (bracedBlock b) :=
  match b with
  | @BracedBlock.braces _ _ after body => by
    exact ohneEintritte_anhaengen (block_ohneEintritte body)
      (ohneEintritte_mitScope _ _ (ohneEintritte_einzel _))
termination_by structural b

theorem variantArms_ohneEintritte {result : Option (Ty .value)} {scope : Scope} {allow : Bool}
    {labels : List Identifier} {payloads : List (Option (Ty .value))}
    (arms : VariantArms result scope allow labels payloads) :
    OhneEintritte (variantArms arms).body :=
  match arms with
  | .done => ohneEintritte_leer
  | .nullary label caseName body rest => by
    exact ohneEintritte_matchPrepend (variantArms rest) (bracedBlock body) none
      (variantArms_ohneEintritte rest) (bracedBlock_ohneEintritte body)
  | .payload (type := type) label binder ordinary body rest => by
    exact ohneEintritte_matchPrepend (variantArms rest) (bracedBlock body)
      (some (payloadBinding binder type :: scope))
      (variantArms_ohneEintritte rest) (bracedBlock_ohneEintritte body)
  | .wildcard body nonempty shape => bracedBlock_ohneEintritte body
termination_by structural arms

end

theorem measurePrologue_ohneEintritte {scope : Scope} (measure : Option (Measure scope)) :
    OhneEintritte (measurePrologue measure) := by
  cases measure with
  | none => exact ohneEintritte_leer
  | some m => exact ohneEintritte_anhaengen (expr_ohneEintritte 0 m.expression) (ohneEintritte_einzel _)

theorem functionCode_ohneEintritte (result : Option WrittenType) {scope : Scope}
    (measure : Option (Measure scope)) (body : BracedBlock (writtenResult result) scope) :
    OhneEintritte (functionCode result measure body) := by
  exact ohneEintritte_mitScope _ _ (ohneEintritte_anhaengen
    (ohneEintritte_anhaengen (measurePrologue_ohneEintritte measure) (bracedBlock_ohneEintritte body))
    (ohneEintritte_einzel _))

theorem asyncPollBody_ohneEintritte {body : Fragment} (hbody : OhneEintritte body)
    (name : Identifier) (params : List (Ty .value)) :
    OhneEintritte (asyncPollBody name params body) := by
  exact ohneEintritte_anhaengen (ohneEintritte_leer_code _) hbody

theorem asyncFunctionFragment_ohneEintritte {body : Fragment} (hbody : OhneEintritte body)
    (name : Identifier) (params : List (Ty .value)) (result : Option (Ty .value))
    (globals : Nat) (effects : Option (List CarrierEffect)) :
    OhneEintritte (asyncFunctionFragment name params result globals effects body) := by
  exact ohneEintritte_anhaengen (ohneEintritte_einzel _)
    (asyncPollBody_ohneEintritte hbody name params)

theorem decl_ohneEintritte {before after : Scope} (tree : Decl before after) :
    OhneEintritte (decl tree) :=
  match tree with
  | .constant name ordinary written valid value staticValue fits => by
    exact ohneEintritte_anhaengen (expr_ohneEintritte 0 value) (ohneEintritte_einzel _)
  | .function name ordinary parameters result valid decreases body distinct returns effects _ => by
    exact ohneEintritte_anhaengen (ohneEintritte_einzel _)
      (functionCode_ohneEintritte result decreases body)
  | .record exported name fields valid distinct => by intro c; rfl
  | .tagged exported name first tail valid distinct => by intro c; rfl
  | .table item => by intro c; rfl
  | .effectGroup item => by intro c; rfl
  | .environment name abi row secret => by intro c; rfl
  | .asyncFunction args => by
    exact ohneEintritte_mitScope _ _ (asyncFunctionFragment_ohneEintritte
      (functionCode_ohneEintritte args.1.result none args.1.body)
      args.1.name (args.1.parameters.map fun p => (Parameter.written p).type)
      (writtenResult args.1.result) before.length (declaredEffects args.1.effects))
termination_by structural tree

theorem unitBody_ohneEintritte {before after : Scope} (body : UnitBody before after) :
    OhneEintritte (unitBody body) :=
  match body with
  | .done => ohneEintritte_leer
  | .step first rest => by
    exact ohneEintritte_anhaengen (decl_ohneEintritte first) (unitBody_ohneEintritte rest)
termination_by structural body

theorem programm_ohneEintritte (u : Ast.Unit) : OhneEintritte (programm u) := by
  exact ohneEintritte_anhaengen
    (ohneEintritte_anhaengen (unitBody_ohneEintritte u.2)
      (ohneEintritte_mitScope _ _ (ohneEintritte_einzel _)))
    (ohneEintritte_mitScope _ _ (ohneEintritte_einzel _))

theorem programm_eintritte_none (u : Ast.Unit) (c : Kontext) : (programm u).eintritte c = none :=
  programm_ohneEintritte u c

end Gabbro.Core.Beobachtung
