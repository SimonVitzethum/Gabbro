/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/LaderZaehlungBasis.lean
  Subject:   Counting extensions in a taken code prefix, and the structural fact
             that a definition header lies at a loader position. These are the
             static ingredients of the run-level loader counting invariant.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderKopfZaehlung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderBand
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KeinGemessenKopf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

theorem zaehleVerlaengert_take_succ (code : List Befehl) {pc : Nat} {b : Befehl}
    (lookup : code[pc]? = some b) :
    zaehleVerlaengert (code.take (pc + 1)) =
      zaehleVerlaengert (code.take pc) + (if verlaengertGlobale b then 1 else 0) := by
  induction code generalizing pc with
  | nil => cases lookup
  | cons c rest ih =>
      cases pc with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
          subst c
          rfl
      | succ pc =>
          simp only [List.getElem?_cons_succ] at lookup
          change (if verlaengertGlobale c then 1 else 0) +
              zaehleVerlaengert (rest.take (pc + 1)) =
            ((if verlaengertGlobale c then 1 else 0) +
              zaehleVerlaengert (rest.take pc)) +
              (if verlaengertGlobale b then 1 else 0)
          rw [ih lookup]
          omega

private theorem kdcAppend {a b : List Befehl}
    (ha : KeinDefiniereCode a) (hb : KeinDefiniereCode b) :
    KeinDefiniereCode (a ++ b) := by
  intro i name ps res g skip m calls eff lookup
  by_cases within : i < a.length
  · rw [List.getElem?_append_left within] at lookup
    exact ha i name ps res g skip m calls eff lookup
  · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup
    exact hb (i - a.length) name ps res g skip m calls eff lookup

private theorem kdcVonListe {code : List Befehl}
    (h : ∀ b ∈ code, b.funktionsname = none) : KeinDefiniereCode code := by
  intro i name ps res g skip m calls eff lookup
  have hb := h (.definiere name ps res g skip m calls eff)
    (List.mem_iff_getElem?.mpr ⟨i, lookup⟩)
  simp only [Befehl.funktionsname] at hb
  cases hb

private theorem kdcAusdruck (slot : Nat) (e : Expr scope type) :
    KeinDefiniereCode (expr slot e).code := by
  intro i name ps res g skip m calls eff lookup
  exact (Ausdruckscode.keinDefiniere (expr_ausdruckscode slot e) i
    (.definiere name ps res g skip m calls eff) lookup name ps res g skip m calls eff) rfl

private theorem kdcMeasurePrologue (measure : Option (Measure scope)) :
    KeinDefiniereCode (measurePrologue measure).code := by
  cases measure with
  | none =>
      simp only [measurePrologue, Fragment.leer]
      intro i name ps res g skip m calls eff lookup
      cases lookup
  | some m =>
      change KeinDefiniereCode ((expr 0 m.expression).code ++ [.pruefeMass 0])
      exact kdcAppend (kdcAusdruck 0 m.expression) (kdcVonListe (by
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl))

private theorem kdcFunctionCode {result} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    KeinDefiniereCode (functionCode result measure body).code := by
  change KeinDefiniereCode
    (((measurePrologue measure).code ++ (bracedBlock body).code) ++ [.rueckVoid])
  exact kdcAppend (kdcAppend (kdcMeasurePrologue measure)
    (KeinGemessenKopf.2.2.1 _ _ body)) (kdcVonListe (by
      intro b mem
      simp only [List.mem_singleton] at mem
      subst b
      rfl))

private theorem kdcAsyncPollPrologue (name : Identifier) (params : List (Ty .value)) (slot : Nat) :
    KeinDefiniereCode (asyncPollPrologue name params slot) := by
  apply kdcVonListe
  intro b mem
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem kdcAsyncPollBody (name : Identifier) (params : List (Ty .value))
    (body : Fragment) (hbody : KeinDefiniereCode body.code) :
    KeinDefiniereCode (asyncPollBody name params body).code := by
  change KeinDefiniereCode
    (([.lesen 0 0, .blockEnde 1] ++ asyncPollPrologue name params 0) ++ body.code)
  exact kdcAppend (kdcAppend (kdcVonListe (by
    intro b mem
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl)) (kdcAsyncPollPrologue name params 0)) hbody

private theorem declCode_keinDefiniere_hinterNull {before after : Scope} (d : Decl before after)
    {i : Nat} (hi : 0 < i) {name : Identifier} {ps : List (Ty .value)}
    {res : Option (Ty .value)} {g skip : Nat} {m : Bool} {calls : List Rufstelle}
    {eff : Option (List CarrierEffect)} :
    (decl d).code[i]? ≠ some (.definiere name ps res g skip m calls eff) := by
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects =>
      have hb : KeinDefiniereCode (functionCode result measure body).code :=
        kdcFunctionCode measure body
      change ([functionInstruction before fn parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects)] ++
        (functionCode result measure body).code)[i]? ≠
          some (.definiere name ps res g skip m calls eff)
      rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      have idx : i - 1 < (functionCode result measure body).code.length := by
        have hsome := List.getElem?_eq_some_iff.mp (by assumption :
          (functionCode result measure body).code[i - 1]? =
            some (.definiere name ps res g skip m calls eff))
        omega
      intro lookup
      exact hb (i - 1) name ps res g skip m calls eff lookup
  | asyncFunction args =>
      let body := functionCode args.1.result none args.1.body
      let poll := asyncPollBody args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type) body
      let head := asyncFunctionHeader args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects) poll
      have hb : KeinDefiniereCode poll.code := kdcAsyncPollBody _ _ body (kdcFunctionCode none args.1.body)
      change ([head] ++ poll.code)[i]? ≠ some (.definiere name ps res g skip m calls eff)
      rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      intro lookup
      exact hb (i - 1) name ps res g skip m calls eff lookup
  | constant cn ordinary written valid value static fits =>
      have hb := Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value)
      change ((expr 0 value).code ++ [.bindeWert 0 written.type true])[i]? ≠
        some (.definiere name ps res g skip m calls eff)
      by_cases within : i < (expr 0 value).code.length
      · rw [List.getElem?_append_left within] at *
        exact hb i (.definiere name ps res g skip m calls eff) (by assumption)
          name ps res g skip m calls eff rfl
      · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at *
        have idx : i - (expr 0 value).code.length = 0 := by
          have hsome := List.getElem?_eq_some_iff.mp (by assumption :
            [.bindeWert 0 written.type true][i - (expr 0 value).code.length]? =
              some (.definiere name ps res g skip m calls eff))
          omega
        rw [idx] at *
        simp only [List.getElem?_cons_zero, Option.some.injEq] at *
        cases ‹Befehl.bindeWert 0 written.type true = .definiere name ps res g skip m calls eff›
  | _ =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code] at *
      cases i with
      | zero => cases hi
      | succ i =>
          simp only [List.getElem?_cons_succ, List.getElem?_nil] at *
          cases ‹Option.none = some (.definiere name ps res g skip m calls eff)›

private theorem laderPcBeiDefiniere_mitPrefix :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
        off ≤ pc →
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (.definiere name ps res g skip m calls eff) →
        ∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2 := by
  intro before after tree
  induction tree with
  | done =>
      intro off pre hlen pc name ps res g skip m calls eff hge lookup
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      rw [List.getElem?_append_right hge] at lookup
      have hsome := List.getElem?_eq_some_iff.mp lookup
      simp only [List.length_cons, List.length_nil] at hsome
      interval_cases pc - pre.length <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Option.some.injEq] at lookup <;> cases lookup
  | @step before middle after first rest ih =>
      intro off pre hlen pc name ps res g skip m calls eff hge lookup
      simp only [unitBody, Fragment.anhaengen] at lookup
      by_cases inFirst : pc < off + (decl first).code.length
      · have iEq : pc - off < (decl first).code.length := by omega
        have declLookup : (decl first).code[pc - off]? =
            some (.definiere name ps res g skip m calls eff) := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some (.definiere name ps res g skip m calls eff) := by
            simpa only [List.append_assoc] using lookup
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right hge] at lookup1
          simpa only [hlen, Nat.add_sub_cancel_left] using lookup1
        have zeroIdx : pc - off = 0 := by
          by_contra hne
          have hpos : 0 < pc - off := Nat.pos_of_ne_zero hne
          exact declCode_keinDefiniere_hinterNull first hpos declLookup
        have inside : pc - off < (LaderDeclCode first).length := by omega
        obtain ⟨_, hskip⟩ := LaderDeclCode.definiere_skip first (m := 0) inside declLookup
        have pcEq : pc = off := by omega
        subst pc
        refine ⟨(off, off + (LaderDeclCode first).length), ?_, ?_, ?_⟩
        · simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true]
        · exact Nat.le_refl _
        · have hpos := LaderDeclCode.laenge_pos first
          omega
      · have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
              some (.definiere name ps res g skip m calls eff) := by
          simpa only [List.append_assoc] using lookup
        obtain ⟨sp, mem, lo, hi⟩ := ih (off + (decl first).code.length)
          (pre ++ (decl first).code) preLen pc name ps res g skip m calls eff (by omega) lookup'
        exact ⟨sp, by simp only [LaderSpans, List.mem_append]; exact Or.inr mem, lo, hi⟩

theorem laderPcUnit_beiDefiniere (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (lookup : (programm u).code[pc]? = some (.definiere name ps res g skip m calls eff)) :
    LaderPcUnit u pc := by
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup
  have here := laderPcBeiDefiniere_mitPrefix u.2 0 [] rfl pc name ps res g skip m calls eff
    (Nat.zero_le _) lookup
  simpa only [LaderPcUnit, List.length_nil, Nat.zero_add] using here

end Gabbro.Core.Ast.InternalState
