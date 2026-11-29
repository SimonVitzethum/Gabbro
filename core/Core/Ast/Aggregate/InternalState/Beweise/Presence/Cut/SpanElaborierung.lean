/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SpanElaborierung.lean
  Subject:   The span table is generated in parallel with elaboration: a
             separate recursion over statements, blocks, variant arms,
             declarations and units records one entry per expression emission
             at its absolute offset. No definition, model or pinned statement
             changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanDaten
public import Core.Ast.Semantik.Elaborierung
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A fragment whose code carries no expression emission. -/
def CutFragment.vonFragment (f : Fragment) : CutFragment where
  code := f.code
  spans := []
  beleg := by intro s hs; cases hs
  innen := by intro s hs; cases hs
  disj := by simp

theorem CutFragment.code_vonFragment (f : Fragment) : (CutFragment.vonFragment f).code = f.code := rfl

def spanArgsCode (slot : Nat) : List (TypedExpr scope) → CutFragment
  | [] => CutFragment.leer
  | value :: rest =>
      (CutFragment.ausdruck slot value.2).anhaengen (spanArgsCode (slot + 1) rest)

theorem spanArgsCode_code (slot : Nat) (args : List (TypedExpr scope)) :
    (spanArgsCode slot args).code = (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => rfl
  | cons arg args ih => simp only [spanArgsCode, argsCode, CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel, CutFragment.leer,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code, ih]

def spanOptionCode (slot : Nat) (value : OptionInitializer scope count) : CutFragment :=
  (match value with
    | .absent => CutFragment.leer
    | .present value _ => CutFragment.ausdruck slot value).anhaengen
    (CutFragment.einzel (optionInstruction slot value))

theorem spanOptionCode_code (slot : Nat) (value : OptionInitializer scope count) :
    (spanOptionCode slot value).code = (optionCode slot value).code := by
  cases value <;> rfl

def spanCallCode (call : DirectCall scope) (bind : Option (Ty .value)) : CutFragment :=
  (spanArgsCode 0 call.args).anhaengen (CutFragment.einzel (callInstruction call bind))

theorem spanCallCode_code (call : DirectCall scope) (bind : Option (Ty .value)) :
    (spanCallCode call bind).code = (callCode call bind).code := by
  simp only [spanCallCode, callCode, CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel, CutFragment.leer,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code, spanArgsCode_code]

def spanAccessCode : Access before after → CutFragment
  | .load _ _ written _ region _ _ index mode =>
      ((CutFragment.ausdruck 0 index).anhaengen
        (CutFragment.vonFragment (.einzel (.zugriff (.lade 0 region.index 0 written.type mode.modus))))).anhaengen
        (CutFragment.vonFragment (.einzel (.bindeWert 0 written.type false)))
  | .store region _ _ index value mode =>
      ((CutFragment.ausdruck 0 index).anhaengen (CutFragment.ausdruck 1 value)).anhaengen
        (CutFragment.vonFragment (.einzel (.zugriff (.speichere region.index 0 1 mode.modus))))
  | .swap _ _ written _ region _ _ index value mode =>
      ((((CutFragment.ausdruck 0 index).anhaengen (CutFragment.ausdruck 1 value)).anhaengen
        (CutFragment.vonFragment (.einzel (.zugriff (.tausche 0 region.index 0 1 written.type mode.modus))))).anhaengen
        (CutFragment.vonFragment (.einzel (.bindeWert 0 written.type false))))
  | .vergleicheTausche _ _ written _ region _ _ index expected neu mode =>
      (((((CutFragment.ausdruck 0 index).anhaengen (CutFragment.ausdruck 1 expected)).anhaengen
        (CutFragment.ausdruck 2 neu)).anhaengen
        (CutFragment.vonFragment (.einzel (.zugriff (.vergleicheTausche 0 region.index 0 1 2 written.type mode.modus))))).anhaengen
        (CutFragment.vonFragment (.einzel (.bindeWert 0 written.type false))))
  | .holeUndAddiere _ _ written _ region _ _ index betrag mode =>
      ((((CutFragment.ausdruck 0 index).anhaengen (CutFragment.ausdruck 1 betrag)).anhaengen
        (CutFragment.vonFragment (.einzel (.zugriff (.holeUndAddiere 0 region.index 0 1 written.type mode.modus))))).anhaengen
        (CutFragment.vonFragment (.einzel (.bindeWert 0 written.type false))))
  | .erwarte _ _ written _ region _ _ index marker mode =>
      (((CutFragment.ausdruck 0 index).anhaengen
        (CutFragment.vonFragment (.einzel (.zugriff (.erwarte 0 region.index 0 marker written.type mode.modus))))).anhaengen
        (CutFragment.vonFragment (.einzel (.bindeWert 0 written.type false))))
  | .veroeffentliche region _ _ index value mode =>
      ((CutFragment.ausdruck 0 index).anhaengen (CutFragment.ausdruck 1 value)).anhaengen
        (CutFragment.vonFragment (.einzel (.zugriff (.veroeffentliche region.index 0 1 mode.modus))))

theorem spanAccessCode_code (form : Access before after) :
    (spanAccessCode form).code = (accessCode form).code := by
  cases form <;> simp only [spanAccessCode, accessCode, CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel, CutFragment.leer,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code,
    CutFragment.code_vonFragment]

def spanNarrowFailure : NarrowFailure result scope → CutFragment
  | .void _ => CutFragment.vonFragment (.einzel .rueckVoid)
  | .value (expected := expected) _ payload _ =>
      (CutFragment.ausdruck 0 payload).anhaengen
        (CutFragment.vonFragment (.einzel (.zurueck 0 expected)))

theorem spanNarrowFailure_code (failure : NarrowFailure result scope) :
    (spanNarrowFailure failure).code = (narrowFailureCode failure).code := by
  cases failure <;> simp only [spanNarrowFailure, narrowFailureCode,
    CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel, CutFragment.leer,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code, CutFragment.code_vonFragment]

structure CutMatchCode where
  body : CutFragment
  branches : List (Nat × Bool)

def CutMatchCode.prepend (rest : CutMatchCode) (arm : CutFragment)
    (payloadScope : Option Scope) : CutMatchCode :=
  let effective := match payloadScope with
    | some _ => arm.anhaengen (CutFragment.einzel (.blockEnde 1))
    | none => arm
  let length := effective.code.length + 1
  let branch := effective.anhaengen
    (CutFragment.einzel (.springe (rest.body.code.length + 1)))
  ⟨branch.anhaengen rest.body,
    (1, payloadScope.isSome) :: rest.branches.map (fun (offset, payload) => (length + offset, payload))⟩

def spanMeasurePrologue : Option (Measure scope) → CutFragment
  | none => CutFragment.leer
  | some m => (CutFragment.ausdruck 0 m.expression).anhaengen
      (CutFragment.vonFragment (.einzel (.pruefeMass 0)))

theorem spanMeasurePrologue_code (m : Option (Measure scope)) :
    (spanMeasurePrologue m).code = (measurePrologue m).code := by
  cases m <;> simp only [spanMeasurePrologue, measurePrologue,
    CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel, CutFragment.leer,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code, CutFragment.code_vonFragment]

mutual
def spanStmt (tree : Stmt result before after) : CutFragment := (match tree with
  | .letValue name _ value =>
      (CutFragment.ausdruck 0 value).anhaengen (CutFragment.einzel (.binden name 0))
  | .assignVar ref _ _ value _ =>
      (CutFragment.ausdruck 0 value).anhaengen
        (CutFragment.einzel (.zuweisen 0 ref.index ref.binding.type))
  | @Stmt.ret _ expected _ _ _ value _ =>
      (CutFragment.ausdruck 0 value).anhaengen (CutFragment.einzel (.zurueck 0 expected))
  | .ite condition yes no =>
      let yesCode := spanBracedBlock yes
      let noCode := spanBracedBlock no
      let head := (CutFragment.ausdruck 0 condition).anhaengen
        (CutFragment.einzel (.springeWenn 0 false ((bracedBlock yes).code.length + 2)))
      ((head.anhaengen yesCode).anhaengen
        (CutFragment.einzel (.springe ((bracedBlock no).code.length + 1)))).anhaengen noCode
  | .retVoid _ => CutFragment.einzel .rueckVoid
  | .letMutable _ _ written _ value _ =>
      (CutFragment.ausdruck 0 value).anhaengen
        (CutFragment.einzel (.bindeWert 0 written.type false))
  | .directCall call => spanCallCode call none
  | .bindDirect _ _ written _ call => spanCallCode call (some written.type)
  | .whileBounded condition bound _ _ handler body =>
      let test := CutFragment.ausdruck 0 condition
      let spanBody := spanBracedBlock body
      let set := CutFragment.einzel (.setzePasszahl 0 (test.code.length + 1))
      let branch := CutFragment.einzel (whileInstruction condition (bracedBlock body) handler)
      let again := CutFragment.einzel (.zurueckSprung (test.code.length + spanBody.code.length + 1))
      (((((CutFragment.ausdruck 0 bound).anhaengen set).anhaengen test).anhaengen branch).anhaengen spanBody).anhaengen again
  | @Stmt.forRange _ scope low _ _ high name _ lo hi _ overflow body =>
      let spanBody := spanBracedBlock body
      let endpoints := (CutFragment.ausdruck 0 lo).anhaengen (CutFragment.ausdruck 1 hi)
      let setup := CutFragment.einzel (.forAnfang 0 1 (rangeBinding name low high).type
        ((bracedBlock body).code.length + 4)
        (BracedBlock.rangeUses name body).1
        ((BracedBlock.rangeUses name body).2 && overflow.isNone))
      let branch := CutFragment.einzel (forInstruction (bracedBlock body) overflow)
      let again := CutFragment.einzel (.forNaechster ((bracedBlock body).code.length + 1)
        (rangeBinding name low high).type)
      ((((endpoints.anhaengen setup).anhaengen branch).anhaengen spanBody).anhaengen again).anhaengen
        (CutFragment.einzel (.blockEnde 1))
  | .tupleBind (first := first) (second := second) (types := tail) pattern _ _ value =>
      (CutFragment.ausdruck 0 value).anhaengen (CutFragment.einzel (.bindeTupel 0
        (first :: second :: tail) (pattern.names.map Option.isSome)))
  | .assignField (name := name) (labels := labels) (types := types) ref _ _ _ index _ value _ =>
      (CutFragment.ausdruck 0 value).anhaengen (CutFragment.einzel (.setzeRecordFeld 0 ref.index name labels types index))
  | .letMutableValue (type := type) _ _ value =>
      (CutFragment.ausdruck 0 value).anhaengen (CutFragment.einzel (.bindeWert 0 type false))
  | .variantMatch (name := name) (labels := labels) (payloads := payloads) value arms =>
      let matchCode := spanVariantArms arms
      ((CutFragment.ausdruck 0 value).anhaengen
        (CutFragment.einzel (.waehleVariante 0 name labels payloads matchCode.branches))).anhaengen
        matchCode.body
  | .letOption (count := count) _ _ _ _ _ value =>
      (spanOptionCode 0 value).anhaengen
        (CutFragment.einzel (.bindeWert 0 (indexOptionType count) false))
  | .retOption (count := count) _ value =>
      (spanOptionCode 0 value).anhaengen (CutFragment.einzel (.zurueck 0 (indexOptionType count)))
  | .letRegion _ _ region _ _ init => CutFragment.einzel (.bindeRegion region.index init)
  | .forever _ body =>
      let pass := spanBracedBlock body
      pass.anhaengen (CutFragment.einzel (.zurueckSprung pass.code.length))
  | .access form => spanAccessCode form
  | .emit channel value _ => CutFragment.einzel (.emit channel value.index)
  | .release channel value _ projection _ =>
      CutFragment.vonFragment (releaseFragment channel value.index value.binding.secret projection)
  | .narrowElse source _ _ lower upper _ failure =>
      let fallback := spanNarrowFailure failure
      let test := CutFragment.vonFragment
        ({ Fragment.leer with code := narrowTest source.index lower upper (narrowFailureCode failure).code.length } : Fragment)
      (test.anhaengen fallback).anhaengen
        (CutFragment.einzel (.bindeWert 2 (narrowBinding source lower upper).type false))
  )

def spanBlock : Block result before after → CutFragment
  | .done => CutFragment.leer
  | .step first rest => (spanStmt first).anhaengen (spanBlock rest)

def spanBracedBlock : BracedBlock result before → CutFragment
  | @BracedBlock.braces _ _ after body =>
      (spanBlock body).anhaengen
        (CutFragment.einzel (.blockEnde (after.length - before.length)))

def spanVariantArms : VariantArms result scope allowed labels payloads → CutMatchCode
  | .done => ⟨CutFragment.leer, []⟩
  | .nullary _ _ body rest => (spanVariantArms rest).prepend (spanBracedBlock body) none
  | .payload (type := type) _ binder _ body rest =>
      (spanVariantArms rest).prepend (spanBracedBlock body)
        (some (payloadBinding binder type :: scope))
  | .wildcard (labels := labels) body _ _ =>
      ⟨spanBracedBlock body, List.replicate labels.length (1, false)⟩
end

set_option maxHeartbeats 200000 in
mutual
theorem spanStmt_code (tree : Stmt result before after) :
    (spanStmt tree).code = (stmt tree).code := by
  cases tree <;> simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
    CutFragment.einzel, CutFragment.leer, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
    Fragment.mitScope_code, spanCallCode_code, spanOptionCode_code, spanAccessCode_code,
    spanNarrowFailure_code, narrowCode, CutFragment.code_vonFragment, spanBracedBlock_code,
    spanVariantArms_body_code, spanVariantArms_branches]
termination_by sizeOf tree
decreasing_by simp_all <;> omega

theorem spanBlock_code (tree : Block result before after) :
    (spanBlock tree).code = (block tree).code := by
  match tree with
  | .done => rfl
  | .step first rest =>
      have h1 := spanStmt_code first
      have h2 := spanBlock_code rest
      simp only [spanBlock, block, CutFragment.code_anhaengen, Fragment.anhaengen, h1, h2]
termination_by sizeOf tree
decreasing_by simp_all <;> omega

theorem spanBracedBlock_code (tree : BracedBlock result before) :
    (spanBracedBlock tree).code = (bracedBlock tree).code := by
  cases tree with
  | braces body =>
      simp only [spanBracedBlock, bracedBlock, CutFragment.code_anhaengen,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, spanBlock_code]
termination_by sizeOf tree
decreasing_by simp_all <;> omega

theorem spanVariantArms_body_code (arms : VariantArms result scope allowed labels payloads) :
    (spanVariantArms arms).body.code = (variantArms arms).body.code := by
  match arms with
  | .done => rfl
  | .nullary _ _ body rest =>
      have ih := spanVariantArms_body_code rest
      simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
        CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, spanBracedBlock_code, ih]
  | .payload (type := type) _ binder _ body rest =>
      have ih := spanVariantArms_body_code rest
      simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
        CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, spanBracedBlock_code, ih]
  | .wildcard (labels := labels) body _ _ =>
      simp only [spanVariantArms, variantArms, spanBracedBlock_code]
termination_by sizeOf arms
decreasing_by simp_all <;> omega

theorem spanVariantArms_branches (arms : VariantArms result scope allowed labels payloads) :
    (spanVariantArms arms).branches = (variantArms arms).branches := by
  match arms with
  | .done => rfl
  | .nullary _ _ body rest =>
      have ih := spanVariantArms_branches rest
      simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
        CutMatchCode, CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen,
        Fragment.einzel, Fragment.mitScope_code, spanBracedBlock_code, ih]
  | .payload (type := type) _ binder _ body rest =>
      have ih := spanVariantArms_branches rest
      simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
        CutMatchCode, CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen,
        Fragment.einzel, Fragment.mitScope_code, spanBracedBlock_code, ih]
  | .wildcard (labels := labels) body _ _ => rfl
termination_by sizeOf arms
decreasing_by simp_all <;> omega
end


def spanFunctionCode (result : Option WrittenType) (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) : CutFragment :=
  ((spanMeasurePrologue measure).anhaengen (spanBracedBlock body)).anhaengen
    (CutFragment.einzel .rueckVoid)

theorem spanFunctionCode_code (result : Option WrittenType) (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    (spanFunctionCode result measure body).code = (functionCode result measure body).code := by
  simp only [spanFunctionCode, functionCode, CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel, CutFragment.leer,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code,
    spanMeasurePrologue_code, spanBracedBlock_code]

def spanDecl : Decl before after → CutFragment
  | .constant _ _ written _ value _ _ =>
      (CutFragment.ausdruck 0 value).anhaengen (CutFragment.einzel (.bindeWert 0 written.type true))
  | .function name _ parameters result _ measure body _ _ effects =>
      let code := spanFunctionCode result measure body
      (CutFragment.einzel (functionInstruction before name parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects))).anhaengen code
  | .record _ name members _ _ =>
      CutFragment.einzel (.definiereRecord name.val (recordLabels members) (recordTypes members))
  | .tagged _ name first tail _ _ =>
      let cases := first :: tail
      CutFragment.einzel (.definiereVariante name.val (variantLabels cases) (variantPayloads cases))
  | .table item => CutFragment.einzel (tableInstruction item)
  | .effectGroup item => CutFragment.einzel (.definiereEffektgruppe item.resolved)
  | .environment name abi row _ =>
      CutFragment.vonFragment ({ Fragment.einzel (.waehleUmgebung name abi row) with
        geheimeEndpunkte := [] } : Fragment)
  | .asyncFunction a =>
      let params := a.1.parameters.map fun p => (Parameter.written p).type
      let code := spanFunctionCode a.1.result none a.1.body
      let header := CutFragment.einzel (asyncFunctionHeader a.1.name params
        (writtenResult a.1.result) before.length (declaredEffects a.1.effects)
        (asyncPollBody a.1.name params (functionCode a.1.result none a.1.body)))
      let prefixCode := CutFragment.vonFragment (asyncPollBody a.1.name params Fragment.leer)
      (header.anhaengen prefixCode).anhaengen code

theorem spanDecl_code (tree : Decl before after) :
    (spanDecl tree).code = (decl tree).code := by
  cases tree <;> simp only [spanDecl, decl, CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel, CutFragment.leer,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code,
    spanFunctionCode_code, CutFragment.code_vonFragment, asyncFunctionFragment,
    asyncPollBody, List.append_assoc, List.nil_append, List.append_nil]

def spanUnitBody : UnitBody before after → CutFragment
  | .done => CutFragment.leer
  | .step first rest => (spanDecl first).anhaengen (spanUnitBody rest)

theorem spanUnitBody_code (tree : UnitBody before after) :
    (spanUnitBody tree).code = (unitBody tree).code := by
  induction tree with
  | done => rfl
  | step first rest ih =>
      simp only [spanUnitBody, unitBody, CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel, CutFragment.leer,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code, spanDecl_code, ih]

def spanProgramm (tree : Ast.Unit) : CutFragment :=
  (spanUnitBody tree.2).anhaengen
    ((CutFragment.einzel (.starte mainName)).anhaengen (CutFragment.einzel .ende))

theorem spanProgramm_code (tree : Ast.Unit) :
    (spanProgramm tree).code = (programm tree).code := by
  simp only [spanProgramm, programm, CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel, CutFragment.leer,
    Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code,
    spanUnitBody_code, List.append_assoc]

/-- The maximal expression spans of an elaborated unit: every entry is one
    top-level expression emission at its absolute offset. -/
def exprSpans (tree : Ast.Unit) : List (Nat × Nat) :=
  (spanProgramm tree).spans.map (fun s => (s.start, s.stop))

end Gabbro.Core.Ast.InternalState
