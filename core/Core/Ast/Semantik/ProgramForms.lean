module

public import Core.Ast.Semantik.BatchForms
public import Core.Ast.ProgramSurface
public import Core.Ast.Semantik.Elaborierung
public import Core.Ast.Semantik.Runtime.Atom.Quelle

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog

def emitForm (scope : Scope) (result : Option (Ty .value)) :
    Quellform (.statement scope result) (Surface.EmitArgs scope) where
  produktion := Surface.emit scope result
  befehl := fun a => .emit a.channel a.value.index
  position := fun _ => 0

def EmitJointAussage : Prop :=
  ∀ platform start, ∃ (scope : Scope) (a : Surface.EmitArgs scope),
    (emitForm scope none).ErfuellbarAm platform start a

def releaseForm (scope : Scope) (result : Option (Ty .value)) :
    Quellform (.statement scope result) (Surface.ReleaseArgs scope) where
  produktion := Surface.release scope result
  befehl := fun a => .release a.channel a.value.index a.value.binding.secret
    a.projection.eingang.1 a.projection.eingang.2
  position := fun _ => 0

def ReleaseJointAussage : Prop :=
  ∀ platform start, ∃ (scope : Scope) (a : Surface.ReleaseArgs scope),
    (releaseForm scope none).ErfuellbarAm platform start a
def narrowForm (scope : Scope) (result : Option (Ty .value)) :
    Quellform (.statement scope result) (Surface.NarrowArgs scope result) where
  produktion := Surface.narrowElse scope result
  befehl := fun a => .lesen 2 a.source.index
  position := fun _ => 0

/-- Both outcomes are reached at the same source occurrence under distinct inputs.
    The emitted span is compared at the reached snapshot head of the whole unit. -/
def NarrowSourceOutcome (platform : Plattform) (start : AussenStart)
    (a : Surface.NarrowArgs scope none) (input : Int) (accepted : Bool) : Prop :=
  ∃ (tree : Ast.Unit) (text : Text.RawText) (head edge : Zustand),
    let p := fragment .unit tree
    let E := p.einheit platform
    let startState := (I.startzustand E start).2
    let first := (head.lokal eintritt).pc
    let fallback := narrowFailureCode a.failure
    let target := (narrowBinding a.source a.lower a.upper).type
    let branch := if accepted then Befehl.bindeWert 2 target false else Befehl.rueckVoid
    Ast.Parse (category := .unit) text tree ∧
    E.system.IErreichbar startState head ∧
    E.system.kopf head eintritt = some (.lesen 2 a.source.index) ∧
    ((p.code.drop first).take (narrowCode a.source a.lower a.upper a.failure).code.length =
      (narrowCode a.source a.lower a.upper a.failure).code) ∧
    E.system.IErreichbar head edge ∧
    (edge.lokal eintritt).pc = first + 8 + (if accepted then fallback.code.length else 0) ∧
    ((edge.lokal eintritt).zahl 2).map (fun number => number.zahl.wert) = some input ∧
    let after := branch.nach eintritt edge
    let plan := branch.plan (edge.lokal eintritt) 0
    (E.system.ISchritt eintritt edge () [plan] after ∧ E.system.ImplSchritt eintritt edge () [plan] after) ∧
    (if accepted then
      ∃ narrowed, (after.lokal eintritt).lokale = some narrowed :: (head.lokal eintritt).lokale ∧
        narrowed.1 = target ∧ (alsGanzzahl narrowed).map (fun number => number.zahl.wert) = some input
     else (edge.lokal eintritt).lokale = (head.lokal eintritt).lokale)

def NarrowJointAussage : Prop :=
  ∀ platform start, ∃ (scope : Scope) (a : Surface.NarrowArgs scope none) (inside outside : Int),
    inside ≠ outside ∧ (narrowForm scope none).ErfuellbarAm platform start a ∧
    NarrowSourceOutcome platform start a inside true ∧ NarrowSourceOutcome platform start a outside false

def returnVoidForm (scope : Scope) (result : Option (Ty .value)) : Quellform (.statement scope result) (Surface.ReturnVoidArgs scope result) where
  produktion := Surface.returnVoid scope result
  befehl := fun _ => .rueckVoid
  position := fun _ => 0

def returnVoidJoint : Prop :=
  ∀ platform start, ∃ a, (returnVoidForm [] none).ErfuellbarAm platform start a

def mutableLocalForm (scope : Scope) (result : Option (Ty .value)) : Quellform (.statement scope result) (Surface.MutableLocalArgs scope result) where
  produktion := Surface.mutableLocal scope result
  befehl := fun a => .bindeWert 0 a.written.type false
  position := fun a => (expr 0 a.value).code.length

def mutableLocalJoint : Prop :=
  ∀ platform start, ∃ (ctx : StatementContext), ∃ a, ((fun ctx => mutableLocalForm ctx.1 ctx.2) ctx).ErfuellbarAm platform start a

def directCallForm (scope : Scope) (result : Option (Ty .value)) : Quellform (.statement scope result) (Surface.DirectCallArgs scope result) where
  produktion := Surface.directCall scope result
  befehl := fun a => callInstruction a none
  position := fun a => (argsCode 0 a.args).code.length

/-- Joint call premises include a successful transfer inside a whole source unit. -/
def LaufenderRuf (platform : Plattform) (start : AussenStart) (b : Befehl) : Prop :=
  ∃ (unit : Ast.Unit) (text : Text.RawText) (s : Zustand),
    Ast.Parse (category := .unit) text unit ∧
    let E := elaborieren platform (category := .unit) unit
    let next := b.nach eintritt s
    E.system.IErreichbar (I.startzustand E start).2 s ∧ E.system.kopf s eintritt = some b ∧
      E.system.ISchritt eintritt s () [b.plan (s.lokal eintritt) 0] next ∧
      E.system.ImplSchritt eintritt s () [b.plan (s.lokal eintritt) 0] next ∧
      (next.lokal eintritt).stopp = none ∧
      (next.lokal eintritt).fortsetzungen.length = (s.lokal eintritt).fortsetzungen.length + 1

def directCallJoint : Prop :=
  ∀ platform start, ∃ (ctx : StatementContext), ∃ a,
    (directCallForm ctx.1 ctx.2).ErfuellbarAm platform start a ∧
      LaufenderRuf platform start ((directCallForm ctx.1 ctx.2).befehl a)

def bindDirectForm (scope : Scope) (result : Option (Ty .value)) : Quellform (.statement scope result) (Surface.BindDirectArgs scope result) where
  produktion := Surface.bindDirect scope result
  befehl := fun a => callInstruction a.call (some a.written.type)
  position := fun a => (argsCode 0 a.call.args).code.length

def bindDirectJoint : Prop :=
  ∀ platform start, ∃ (ctx : StatementContext), ∃ a,
    (bindDirectForm ctx.1 ctx.2).ErfuellbarAm platform start a ∧
      LaufenderRuf platform start ((bindDirectForm ctx.1 ctx.2).befehl a)

def boundedWhileForm (scope : Scope) (result : Option (Ty .value)) : Quellform (.statement scope result) (Surface.BoundedWhileArgs scope result) where
  produktion := Surface.boundedWhile scope result
  befehl := fun a => whileInstruction a.condition (bracedBlock a.body) a.overflow
  position := fun a => (expr 0 a.bound).code.length + 1 + (expr 0 a.condition).code.length

def boundedWhileJoint : Prop :=
  ∀ platform start, ∃ (ctx : StatementContext), ∃ a, ((fun ctx => boundedWhileForm ctx.1 ctx.2) ctx).ErfuellbarAm platform start a

def forRangeForm (scope : Scope) (result : Option (Ty .value)) : Quellform (.statement scope result) (Surface.ForRangeArgs scope result) where
  produktion := Surface.forRange scope result
  befehl := fun a => forInstruction (bracedBlock a.body) a.overflow
  position := fun a => (expr 0 a.lower).code.length + (expr 1 a.upper).code.length + 1

def forRangeJoint : Prop :=
  ∀ platform start, ∃ (ctx : StatementContext), ∃ a, ((fun ctx => forRangeForm ctx.1 ctx.2) ctx).ErfuellbarAm platform start a

def foreverForm (scope : Scope) (result : Option (Ty .value)) : Quellform (.statement scope result) (Surface.ForeverArgs scope result) where
  produktion := Surface.forever scope result
  befehl := fun a => .zurueckSprung (bracedBlock a.body).code.length
  position := fun a => (bracedBlock a.body).code.length

def foreverJoint : Prop :=
  ∀ platform start, ∃ (ctx : StatementContext), ∃ a, ((fun ctx => foreverForm ctx.1 ctx.2) ctx).ErfuellbarAm platform start a

/-- The descriptor of an access statement: the elaboration evaluates the index (and the value) into
    the temporaries `0` (and `1`), then ONE access instruction names the region by the position of its
    owner local (`accessCode`); the instruction is at the end of the evaluated operands. -/
def accessForm (scope : Scope) (result : Option (Ty .value)) :
    Zugriffsquelle (.statement scope result) (AccessStatement scope) where
  produktion := Surface.access scope result
  form := fun ⟨_, form⟩ => match form with
    | .load _ _ written _ region _ _ _ mode => .lade 0 region.index 0 written.type mode.modus
    | .store region _ _ _ _ mode => .speichere region.index 0 1 mode.modus
    | .swap _ _ written _ region _ _ _ _ mode => .tausche 0 region.index 0 1 written.type mode.modus
    | .vergleicheTausche _ _ written _ region _ _ _ _ _ mode =>
      .vergleicheTausche 0 region.index 0 1 2 written.type mode.modus
    | .holeUndAddiere _ _ written _ region _ _ _ _ mode =>
      .holeUndAddiere 0 region.index 0 1 written.type mode.modus
    | .erwarte _ _ written _ region _ _ _ marker mode =>
      .erwarte 0 region.index 0 marker written.type mode.modus
    | .veroeffentliche region _ _ _ _ mode => .veroeffentliche region.index 0 1 mode.modus
    | .zaun mode => .zaun mode.modus
  position := fun ⟨_, form⟩ => match form with
    | .load _ _ _ _ _ _ _ index _ => (expr 0 index).code.length
    | .store _ _ _ index value _ => (expr 0 index).code.length + (expr 1 value).code.length
    | .swap _ _ _ _ _ _ _ index value _ => (expr 0 index).code.length + (expr 1 value).code.length
    | .vergleicheTausche _ _ _ _ _ _ _ index expected neu _ =>
      (expr 0 index).code.length + (expr 1 expected).code.length + (expr 2 neu).code.length
    | .holeUndAddiere _ _ _ _ _ _ _ index betrag _ =>
      (expr 0 index).code.length + (expr 1 betrag).code.length
    | .erwarte _ _ _ _ _ _ _ index _ _ => (expr 0 index).code.length
    | .veroeffentliche _ _ _ index value _ => (expr 0 index).code.length + (expr 1 value).code.length
    | .zaun _ => 0

def accessJoint : Prop :=
  ∀ platform start, ∃ (ctx : StatementContext), ∃ a, ((fun ctx => accessForm ctx.1 ctx.2) ctx).ErfuellbarAm platform start a

def constantForm (scope : Scope) : Quellform (.declaration scope) (Surface.ConstantArgs scope) where
  produktion := Surface.constant scope
  befehl := fun a => .bindeWert 0 a.written.type true
  position := fun a => (expr 0 a.value).code.length

def constantJoint : Prop :=
  ∀ platform start, ∃ (ctx : Scope), ∃ a, ((constantForm) ctx).ErfuellbarAm platform start a

def functionForm (scope : Scope) : Quellform (.declaration scope) (Surface.FunctionArgs scope) where
  produktion := Surface.function scope
  befehl := fun a => functionInstruction scope a.name a.parameters a.result a.measure.isSome
    (functionCode a.result a.measure a.body) (declaredEffects a.effects)
  position := fun _ => 0

def functionJoint : Prop :=
  ∀ platform start, ∃ (ctx : Scope), ∃ a, ((functionForm) ctx).ErfuellbarAm platform start a

def asyncFunctionForm (scope : Scope) : Quellform (.declaration scope) (Surface.AsyncFunctionArgs scope) where
  produktion := Surface.asyncFunction scope
  befehl := fun a =>
    let params := a.1.parameters.map (fun p => (Parameter.written p).type)
    asyncFunctionHeader a.1.name params (writtenResult a.1.result) scope.length
      (declaredEffects a.1.effects) (asyncPollBody a.1.name params (functionCode a.1.result none a.1.body))
  position := fun _ => 0

def AsyncFunctionErfuellbarAussage : Prop :=
  ∀ platform start, ∃ args, (asyncFunctionForm []).ErfuellbarAm platform start args

def programForm  : Quellform (.unit) (Surface.ProgramArgs) where
  produktion := Surface.program
  befehl := fun _ => .starte mainName
  position := fun a => (unitBody a.unit.2).code.length

def programJoint : Prop :=
  ∀ platform start, ∃ a, programForm.ErfuellbarAm platform start a ∧
    LaufenderRuf platform start (programForm.befehl a)

end Gabbro.Core.Ast.Semantik
