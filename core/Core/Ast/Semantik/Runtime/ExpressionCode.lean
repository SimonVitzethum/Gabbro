module

public import Core.Ast.Semantik.Runtime.Regeln

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog

/-- The static maximum counter and, for a range loop, the upper expression's
    static endpoint. Both are indexed by the address of the loop test. -/
structure SchleifenGrenze where
  paesse : Nat
  oben : Option Int

def SchleifenGrenze.whileBounded {lo hi : Int} (_ : Expr scope (.int lo hi)) :
    SchleifenGrenze :=
  ⟨hi.toNat, none⟩

def SchleifenGrenze.forRange {low lowHi highLo high : Int}
    (_ : Expr scope (.int low lowHi)) (_ : Expr scope (.int highLo high)) :
    SchleifenGrenze :=
  ⟨(high - low).toNat, some high⟩

/-- Elaborating a fragment records both its executable instructions and its written clauses.
    Sequencing preserves the order of the instructions and of each kind of clause. -/
structure Fragment where
  code : List Befehl
  klauseln : Quellklauseln Zustand
  eingang : Scope
  /-- The position where the body of a context other than `eintritt` starts. The body of
      `eintritt` is the fragment itself, from its first instruction; its entry here is unused. -/
  eintritte : Kontext → Option Nat
  /-- The memory the fragment declares: its locks, its address spaces and the initial content of the
      cells of its regions. -/
  speicher : Speicherplan
  schleifen : List (Nat × SchleifenGrenze) := []
  /-- Local-stack classifications on half-open instruction spans, innermost scope first. -/
  lokalePegel : List (Nat × Nat × List Bool) := []
  ausgangPegel : Option (List Bool) := none
  geheimeEndpunkte : List Endpunkt := []
  /-- Pure source projections indexed by their instruction positions. -/
  freigaben : List (Nat × (Nat × Beobachtung.ReleaseDekl)) := []
  /-- Typed source scopes in half-open instruction spans, innermost first. -/
  quellScopes : List (Nat × Nat × Scope) := []

def Fragment.leer : Fragment := ⟨[], .leer, [], fun _ => none, .leer, [], [], none, [], [], []⟩

def Fragment.einzel (b : Befehl) : Fragment :=
  ⟨[b], .leer, [], fun _ => none, .leer, [], [], none, [], [], []⟩

/-- The executable domain test and the source projection originate at one site. -/
def releaseFragment (channel source : Nat) (secret : Bool) (projection : ReleaseProjektion) : Fragment :=
  let label := (if secret then Beobachtung.Pegel.geheim else Beobachtung.Pegel.offen).zuEtikett
  { Fragment.einzel (.release channel source secret projection.eingang.1 projection.eingang.2) with
    freigaben := [(0, channel, ⟨0, label, ∅, projection⟩)] }

def Befehl.funktionsname : Befehl → Option (List Char)
  | .definiere name .. => some name.val
  | _ => none

/-- Keep every definition, including ones that no entry or call site refers to. -/
def Fragment.funktionsnamen (p : Fragment) : List (List Char) :=
  p.code.filterMap Befehl.funktionsname

def Fragment.pruefeFunktionsnamen (p : Fragment) : Bool :=
  decide p.funktionsnamen.Nodup

theorem Fragment.pruefeFunktionsnamen_iff (p : Fragment) :
    p.pruefeFunktionsnamen = true ↔ p.funktionsnamen.Nodup :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- Sequencing shifts the entries of the second fragment behind the first one's instructions; the
    first fragment's entry of a context wins. -/
def Fragment.anhaengen (a b : Fragment) : Fragment :=
  ⟨a.code ++ b.code, a.klauseln.anhaengen b.klauseln, a.eingang,
    fun c => (a.eintritte c).or ((b.eintritte c).map (· + a.code.length)), a.speicher.anhaengen b.speicher,
    a.schleifen ++ b.schleifen.map (fun (pc, grenze) => (pc + a.code.length, grenze)),
    a.lokalePegel ++ b.lokalePegel.map (fun (start, stop, row) =>
      (start + a.code.length, stop + a.code.length, row)), b.ausgangPegel,
    a.geheimeEndpunkte ++ b.geheimeEndpunkte,
    a.freigaben ++ b.freigaben.map (fun (pc, row) => (pc + a.code.length, row)),
    a.quellScopes ++ b.quellScopes.map (fun (pc, stop, scope) =>
      (a.code.length + pc, a.code.length + stop, scope))⟩

theorem Fragment.funktionsnamen_anhaengen (a b : Fragment) :
    (a.anhaengen b).funktionsnamen = a.funktionsnamen ++ b.funktionsnamen :=
  List.filterMap_append

def Fragment.mitScope (p : Fragment) (scope : Scope) : Fragment :=
  { p with
    lokalePegel := p.lokalePegel ++ [(0, p.code.length, scope.map Binding.secret)]
    quellScopes := p.quellScopes ++ [(0, p.code.length, scope)] }

def Fragment.quellScopeAt (p : Fragment) (pc : Nat) : Option Scope :=
  (p.quellScopes.find? (fun (first, past, _) => first ≤ pc && pc < past)).map (fun (_, _, scope) => scope)

def Fragment.mitGrenzen (p : Fragment) (before after : Scope) : Fragment :=
  { p.mitScope before with eingang := before, ausgangPegel := some (after.map Binding.secret) }

def Fragment.functionHeader (body : Fragment) (name : Identifier) (params : List (Ty .value))
    (result : Option (Ty .value)) (globals : Nat) (hasMeasure : Bool)
    (effects : Option (List CarrierEffect)) : Befehl :=
  .definiere name params result globals (body.code.length + 1) hasMeasure
    (body.code.filterMap fun
      | .rufe target args bind => some ⟨target, args, bind, effects⟩
      | _ => none) effects

theorem Fragment.mitScope_code (p : Fragment) (scope : Scope) :
    (p.mitScope scope).code = p.code := rfl

theorem Fragment.mitScope_klauseln (p : Fragment) (scope : Scope) :
    (p.mitScope scope).klauseln = p.klauseln := rfl

theorem Fragment.mitGrenzen_code (p : Fragment) (before after : Scope) :
    (p.mitGrenzen before after).code = p.code := rfl

theorem Fragment.mitGrenzen_klauseln (p : Fragment) (before after : Scope) :
    (p.mitGrenzen before after).klauseln = p.klauseln := rfl

/-- **A body for the contexts selected by `gilt`**: the whole fragment is what each of them runs
    from its first instruction (handlers, NMI handlers and threads started by the program). -/
def Fragment.rumpf (gilt : Kontext → Bool) (body : Fragment) : Fragment :=
  { body with eintritte := fun c => if gilt c then some 0 else body.eintritte c }

mutual

/-- An expression writes its result to the requested temporary. Its right
    operand starts above its left result, which must survive that operand. -/
def expr (slot : Nat) : Expr scope type → Fragment
  | .lit value => .einzel (.literal slot value)
  | .binary op left right =>
    ((expr slot left).anhaengen (expr (slot + 1) right)).anhaengen (.einzel (.binaer op slot))
  | .trueLit => .einzel (.wahrheitswert slot true)
  | .falseLit => .einzel (.wahrheitswert slot false)
  | .variable ref _ _ => .einzel (.lesen slot ref.index)
  | .negativeLit value => .einzel (.negativ slot value)
  | .neg operand => (expr slot operand).anhaengen (.einzel (.negieren slot))
  | .not operand => (expr slot operand).anhaengen (.einzel (.verneinen slot))
  | .div left right _ =>
    ((expr slot left).anhaengen (expr (slot + 1) right)).anhaengen (.einzel (.teilen slot))
  | .compare op left right =>
    ((expr slot left).anhaengen (expr (slot + 1) right)).anhaengen (.einzel (.vergleichen op slot))
  | .logic op left right =>
    let rhs := expr slot right
    ((expr slot left).anhaengen (.einzel (.springeWenn slot op.skips (rhs.code.length + 1)))).anhaengen rhs

  | .arrayValue (types := types) (element := element) items _ _ =>
    (itemCode slot items).anhaengen (.einzel (.baueArray slot element types.length))
  | .arrayIndex (element := element) (count := count) base index _ _ =>
    ((expr slot base).anhaengen (expr (slot + 1) index)).anhaengen
      (.einzel (.liesArray slot element count))
  | .tupleValue (firstType := a) (secondType := b) (types := tail) first second rest =>
    (((expr slot first).anhaengen (expr (slot + 1) second)).anhaengen
      (itemCode (slot + 2) rest)).anhaengen (.einzel (.baueTupel slot (a :: b :: tail)))
  | .tupleField (first := a) (second := b) (types := tail) base index =>
    (expr slot base).anhaengen (.einzel (.liesTupelfeld slot (a :: b :: tail) index))
  | .recordValue (labels := labels) (types := types) ref args fields _ =>
    let sources := List.ofFn fun i : Fin types.length => slot + (fields.slot i).val
    (labeledCode slot args).anhaengen (.einzel (.baueRecord slot ref.name.val labels types sources))
  | .recordField (name := name) (labels := labels) (types := types) base _ index _ =>
    (expr slot base).anhaengen (.einzel (.liesRecordFeld slot name labels types index))
  | .variantValue (labels := labels) (payloads := payloads) ref _ index _ _ _ payload =>
    (caseCode slot payload).anhaengen (.einzel (.baueVariante slot ref.name.val labels payloads index))
  | .textLiteral decoded => .einzel (.textLiteral slot decoded)
  | .textConcat (a := a) (b := b) left right =>
    ((expr slot left).anhaengen (expr (slot + 1) right)).anhaengen (.einzel (.textConcat slot a b))
  | .textIndex (capacity := capacity) base offset =>
    ((expr slot base).anhaengen (expr (slot + 1) offset)).anhaengen (.einzel (.textIndex slot capacity))
  | .substring (capacity := capacity) base first last =>
    (((expr slot base).anhaengen (expr (slot + 1) first)).anhaengen (expr (slot + 2) last)).anhaengen
      (.einzel (.substring slot capacity))
  | .textLength (capacity := capacity) base =>
    (expr slot base).anhaengen (.einzel (.textLength slot capacity))
  | .optionIsSome (count := count) ref _ _ =>
    (Fragment.einzel (.lesen slot ref.index)).anhaengen (.einzel (.optionIstBesetzt slot count))

def itemCode (slot : Nat) : ExprItems scope types → Fragment
  | .empty => .leer
  | .next head tail => (expr slot head).anhaengen (itemCode (slot + 1) tail)

def labeledCode (slot : Nat) : LabeledItems scope labels types → Fragment
  | .empty => .leer
  | .next _ head tail => (expr slot head).anhaengen (labeledCode (slot + 1) tail)

def caseCode (slot : Nat) : CasePayload scope payload → Fragment
  | .nullary _ => .leer
  | .value expression => expr slot expression

end

def argsCode (slot : Nat) : List (TypedExpr scope) → Fragment
  | [] => .leer
  | value :: rest => (expr slot value.2).anhaengen (argsCode (slot + 1) rest)

end Gabbro.Core.Ast.Semantik
