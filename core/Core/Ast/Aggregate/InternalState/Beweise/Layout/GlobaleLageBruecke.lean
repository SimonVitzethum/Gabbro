/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/GlobaleLageBruecke.lean
  Subject:   The bridge between source declarations and the global-extending
             commands of their elaborated code. Each global declaration emits
             exactly one extension and every other declaration emits none, so
             counting extensions in a unit prefix recovers the declaration
             counter. A function head carries the scope height of its declaration.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.KeinVerlaengert
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Number of global-extending commands in a command list. -/
def zaehleVerlaengert : List Befehl → Nat
  | [] => 0
  | b :: rest => (if verlaengertGlobale b then 1 else 0) + zaehleVerlaengert rest

theorem zaehleVerlaengert_append (a b : List Befehl) :
    zaehleVerlaengert (a ++ b) = zaehleVerlaengert a + zaehleVerlaengert b := by
  induction a with
  | nil => simp only [zaehleVerlaengert, List.nil_append, Nat.zero_add]
  | cons h t ih =>
      simp only [zaehleVerlaengert, List.cons_append, ih, Nat.add_assoc]

theorem zaehleVerlaengert_code_null {code : List Befehl}
    (h : KeinVerlaengertCode code) : zaehleVerlaengert code = 0 := by
  induction code with
  | nil => rfl
  | cons b rest ih =>
      have hb : verlaengertGlobale b = false := h 0 b rfl
      have hr : KeinVerlaengertCode rest := by
        intro i x lookup
        exact h (i + 1) x (by simpa using lookup)
      simp only [zaehleVerlaengert, hb, Bool.false_eq_true, if_false, ih hr, Nat.zero_add]

private theorem keinVerlaengert_zwei (b1 b2 : Befehl)
    (h1 : verlaengertGlobale b1 = false) (h2 : verlaengertGlobale b2 = false) :
    KeinVerlaengertCode [b1, b2] := by
  simpa only [List.cons_append, List.nil_append] using
    KeinVerlaengertCode.append (KeinVerlaengertCode.single h1) (KeinVerlaengertCode.single h2)

/-- One global extension per global declaration, none anywhere else. -/
theorem decl_zaehleVerlaengert (d : Decl before after) :
    zaehleVerlaengert (decl d).code = globaleDeklZahl d := by
  cases d with
  | constant name ordinary written valid value static fits =>
      change zaehleVerlaengert ((expr 0 value).code ++ [.bindeWert 0 written.type true]) = 1
      rw [zaehleVerlaengert_append,
        zaehleVerlaengert_code_null (ausdruck_keinVerlaengert 0 value)]
      simp only [zaehleVerlaengert, verlaengertGlobale, if_true]
  | function name ordinary parameters result valid measure body distinct returns effects _ =>
      change zaehleVerlaengert ([functionInstruction before name parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects)] ++
        (functionCode result measure body).code) = 0
      rw [zaehleVerlaengert_append,
        zaehleVerlaengert_code_null (keinVerlaengert_vonListe (by
          intro b mem
          simp only [List.mem_singleton] at mem
          subst b
          rfl)),
        zaehleVerlaengert_code_null (functionCode_keinVerlaengert measure body)]
  | record exported name fields valid distinct =>
      change zaehleVerlaengert [.definiereRecord name.val (recordLabels fields)
        (recordTypes fields)] = 1
      simp only [zaehleVerlaengert, verlaengertGlobale, if_true]
  | tagged exported name first tail valid distinct =>
      change zaehleVerlaengert [.definiereVariante name.val (variantLabels (first :: tail))
        (variantPayloads (first :: tail))] = 1
      simp only [zaehleVerlaengert, verlaengertGlobale, if_true]
  | table item =>
      change zaehleVerlaengert [tableInstruction item] = 1
      simp only [tableInstruction, zaehleVerlaengert, verlaengertGlobale, if_true]
  | effectGroup item =>
      change zaehleVerlaengert [.definiereEffektgruppe item.resolved] = 1
      simp only [zaehleVerlaengert, verlaengertGlobale, if_true]
  | environment name abi row secret =>
      change zaehleVerlaengert [.waehleUmgebung name abi row] = 0
      simp only [zaehleVerlaengert, verlaengertGlobale, Bool.false_eq_true, if_false, Nat.zero_add]
  | asyncFunction a =>
      let params := a.1.parameters.map fun p => (Parameter.written p).type
      let body := functionCode a.1.result none a.1.body
      let poll := asyncPollBody a.1.name params body
      let head := asyncFunctionHeader a.1.name params (writtenResult a.1.result)
        before.length (declaredEffects a.1.effects) poll
      have hhead : KeinVerlaengertCode [head] := keinVerlaengert_vonListe (by
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl)
      have hfirst : KeinVerlaengertCode [.lesen 0 0, .blockEnde 1] :=
        keinVerlaengert_zwei _ _ rfl rfl
      have hprologue : KeinVerlaengertCode (asyncPollPrologue a.1.name params 0) :=
        asyncPollPrologue_keinVerlaengert _ _ _
      have hbody : KeinVerlaengertCode body.code :=
        functionCode_keinVerlaengert none a.1.body
      have hpoll : KeinVerlaengertCode poll.code := by
        dsimp only [poll, asyncPollBody]
        change KeinVerlaengertCode (([.lesen 0 0, .blockEnde 1] ++
          asyncPollPrologue a.1.name params 0) ++ body.code)
        exact KeinVerlaengertCode.append
          (KeinVerlaengertCode.append hfirst hprologue) hbody
      change zaehleVerlaengert ([head] ++ poll.code) = 0
      rw [zaehleVerlaengert_append, zaehleVerlaengert_code_null hhead,
        zaehleVerlaengert_code_null hpoll]

/-- Extension count of a whole unit equals its declaration counter. -/
theorem unitBody_zaehleVerlaengert (body : UnitBody before after) :
    zaehleVerlaengert (unitBody body).code = zaehleGlobaleDekl body := by
  induction body with
  | done => rfl
  | step first rest ih =>
      simp only [unitBody, Fragment.anhaengen, zaehleGlobaleDekl]
      rw [zaehleVerlaengert_append, decl_zaehleVerlaengert, ih]

/-- Concatenation of unit-body prefixes. -/
def unitBodyAnhaengen : UnitBody before middle → UnitBody middle after → UnitBody before after
  | .done, rest => rest
  | .step first pre, rest => .step first (unitBodyAnhaengen pre rest)

theorem unitBody_anhaengen_code (pre : UnitBody before middle) (rest : UnitBody middle after) :
    (unitBody (unitBodyAnhaengen pre rest)).code =
      (unitBody pre).code ++ (unitBody rest).code := by
  induction pre with
  | done => rfl
  | step first pre ih =>
      simp only [unitBodyAnhaengen, unitBody, Fragment.anhaengen, ih, List.append_assoc]

theorem unitBody_anhaengen_zaehler (pre : UnitBody before middle) (rest : UnitBody middle after) :
    zaehleGlobaleDekl (unitBodyAnhaengen pre rest) =
      zaehleGlobaleDekl pre + zaehleGlobaleDekl rest := by
  induction pre with
  | done => simp only [unitBodyAnhaengen, zaehleGlobaleDekl, Nat.zero_add]
  | step first pre ih =>
      simp only [unitBodyAnhaengen, zaehleGlobaleDekl, ih, Nat.add_assoc]

/-- Before the band of the next declaration, the executed extensions are exactly
     those of the declarations already passed. -/
theorem zaehleVerlaengert_vor_band (pre : UnitBody before middle) (rest : UnitBody middle after) :
    zaehleVerlaengert ((unitBody (unitBodyAnhaengen pre rest)).code.take
      (unitBody pre).code.length) = zaehleGlobaleDekl pre := by
  rw [unitBody_anhaengen_code, List.take_left]
  exact unitBody_zaehleVerlaengert pre

/-- The globals operand of a definition header. -/
def Befehl.globaleZahl : Befehl → Option Nat
  | .definiere _ _ _ globals _ _ _ _ => some globals
  | _ => none

theorem functionKopf_globale {before : Scope} (name : Identifier)
    (parameters : List (Parameter before)) (result : Option WrittenType)
    (measure : Option (Measure (functionScope before parameters)))
    (effects : Option (EffectClause before parameters))
    (body : BracedBlock (writtenResult result) (functionScope before parameters)) :
    Befehl.globaleZahl (functionInstruction before name parameters result measure.isSome
      (functionCode result measure body) (declaredEffects effects)) = some before.length := rfl

/-- The header's globals operand is the declaration counter of the preceding unit
     prefix, starting from the empty scope. -/
theorem funktionKopf_globale_zaehler {before : Scope} (name : Identifier)
    (parameters : List (Parameter before)) (result : Option WrittenType)
    (measure : Option (Measure (functionScope before parameters)))
    (effects : Option (EffectClause before parameters))
    (body : BracedBlock (writtenResult result) (functionScope before parameters))
    (vorher : UnitBody [] before) :
    Befehl.globaleZahl (functionInstruction before name parameters result measure.isSome
      (functionCode result measure body) (declaredEffects effects)) =
        some (zaehleGlobaleDekl vorher) := by
  rw [functionKopf_globale]
  have h := zaehleGlobaleDekl_eq vorher
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]

end Gabbro.Core.Ast.InternalState
