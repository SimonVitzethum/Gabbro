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

/-- The globals of a loader frame cover every extension in the executed program
    prefix. The rule applies only to an unactivated frame at a loader position. -/
def LaderZaehlung (u : Ast.Unit) (r : Rahmen) : Prop :=
  r.funktion = none → LaderPcUnit u r.pc →
    zaehleVerlaengert ((programm u).code.take r.pc) ≤ r.globale.length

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
          change zaehleVerlaengert [b] = zaehleVerlaengert ([] : List Befehl) +
            (if verlaengertGlobale b then 1 else 0)
          simp only [zaehleVerlaengert, Nat.zero_add, Nat.add_zero]
      | succ pc =>
          simp only [List.getElem?_cons_succ] at lookup
          change (if verlaengertGlobale c then 1 else 0) +
              zaehleVerlaengert (rest.take (pc + 1)) =
            ((if verlaengertGlobale c then 1 else 0) +
              zaehleVerlaengert (rest.take pc)) +
              (if verlaengertGlobale b then 1 else 0)
          rw [ih lookup]
          omega

theorem take_append_prefix (a b : List Befehl) {k : Nat} (hk : k ≤ b.length) :
    (a ++ b).take (a.length + k) = a ++ b.take k := by
  induction a generalizing k with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons c a ih =>
      change (c :: (a ++ b)).take ((a.length + 1) + k) = c :: (a ++ b.take k)
      rw [List.take_cons (by omega)]
      rw [show a.length + 1 + k - 1 = a.length + k by omega]
      rw [ih (by omega)]

theorem zaehleVerlaengert_take_gleich (code : List Befehl) {pc ziel : Nat}
    (hle : pc ≤ ziel)
    (hfree : ∀ i, pc ≤ i → i < ziel → ∀ b, code[i]? = some b → verlaengertGlobale b = false) :
    zaehleVerlaengert (code.take ziel) = zaehleVerlaengert (code.take pc) := by
  induction code generalizing pc ziel with
  | nil =>
      simp only [List.take_nil, zaehleVerlaengert]
  | cons c rest ih =>
      cases pc with
      | zero =>
          cases ziel with
          | zero => rfl
          | succ ziel' =>
              have hc : verlaengertGlobale c = false := by
                apply hfree 0 (Nat.le_refl _) (Nat.succ_pos _) c
                simp only [List.getElem?_cons_zero]
              rw [List.take_cons (by omega : 0 < ziel' + 1)]
              change (if verlaengertGlobale c then 1 else 0) +
                  zaehleVerlaengert (rest.take ziel') =
                zaehleVerlaengert ([] : List Befehl)
              simp only [hc, Bool.false_eq_true, if_false, Nat.zero_add, zaehleVerlaengert]
              apply ih (pc := 0) (ziel := ziel') (Nat.zero_le _)
              intro i hi lo b lookup
              apply hfree (i + 1) (by omega) (by omega) b
              simpa only [List.getElem?_cons_succ] using lookup
      | succ pc' =>
          cases ziel with
          | zero => omega
          | succ ziel' =>
              rw [List.take_cons (by omega : 0 < ziel' + 1)]
              rw [List.take_cons (by omega : 0 < pc' + 1)]
              change (if verlaengertGlobale c then 1 else 0) +
                  zaehleVerlaengert (rest.take ziel') =
                (if verlaengertGlobale c then 1 else 0) +
                  zaehleVerlaengert (rest.take pc')
              congr 1
              apply ih (pc := pc') (ziel := ziel') (by omega)
              intro i hi lo b lookup
              apply hfree (i + 1) (by omega) (by omega) b
              simpa only [List.getElem?_cons_succ] using lookup

theorem kdcAppend {a b : List Befehl}
    (ha : KeinDefiniereCode a) (hb : KeinDefiniereCode b) :
    KeinDefiniereCode (a ++ b) := by
  intro i name ps res g skip m calls eff lookup
  by_cases within : i < a.length
  · rw [List.getElem?_append_left within] at lookup
    exact ha i name ps res g skip m calls eff lookup
  · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup
    exact hb (i - a.length) name ps res g skip m calls eff lookup

theorem kdcVonListe {code : List Befehl}
    (h : ∀ b ∈ code, b.funktionsname = none) : KeinDefiniereCode code := by
  intro i name ps res g skip m calls eff lookup
  have hb := h (Befehl.definiere name ps res g skip m calls eff)
    (List.mem_iff_getElem?.mpr ⟨i, lookup⟩)
  simp only [Befehl.funktionsname] at hb
  cases hb

private theorem kdcAusdruck (slot : Nat) (e : Expr scope type) :
    KeinDefiniereCode (expr slot e).code := by
  intro i name ps res g skip m calls eff lookup
  exact (Ausdruckscode.keinDefiniere (expr_ausdruckscode slot e) i
    (Befehl.definiere name ps res g skip m calls eff) lookup name ps res g skip m calls eff) rfl

private theorem kdcMeasurePrologue (measure : Option (Measure scope)) :
    KeinDefiniereCode (measurePrologue measure).code := by
  cases measure with
  | none =>
      simp only [measurePrologue, Fragment.leer]
      intro i name ps res g skip m calls eff lookup
      cases lookup
  | some m =>
      change KeinDefiniereCode ((expr 0 m.expression).code ++ [Befehl.pruefeMass 0])
      exact kdcAppend (kdcAusdruck 0 m.expression) (kdcVonListe (by
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl))

theorem kdcFunctionCode {result} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    KeinDefiniereCode (functionCode result measure body).code := by
  change KeinDefiniereCode
    (((measurePrologue measure).code ++ (bracedBlock body).code) ++ [Befehl.rueckVoid])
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
    (([Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue name params 0) ++ body.code)
  exact kdcAppend (kdcAppend (kdcVonListe (by
    intro b mem
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl)) (kdcAsyncPollPrologue name params 0)) hbody

private theorem declCode_keinDefiniere_hinterNull {before after : Scope} (d : Decl before after)
    {i : Nat} (hi : 0 < i) (hiLen : i < (decl d).code.length)
    {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle}
    {eff : Option (List CarrierEffect)} :
    (decl d).code[i]? ≠ some (Befehl.definiere name ps res g skip m calls eff) := by
  intro lookup
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects _ =>
      have hb : KeinDefiniereCode (functionCode result measure body).code :=
        kdcFunctionCode measure body
      have declLookup : ([functionInstruction before fn parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects)] ++
        (functionCode result measure body).code)[i]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.singleton_append] using lookup
      rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at declLookup
      exact hb (i - 1) name ps res g skip m calls eff declLookup
  | asyncFunction args =>
      let body := functionCode args.1.result none args.1.body
      let poll := asyncPollBody args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type) body
      let head := asyncFunctionHeader args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects) poll
      have hb : KeinDefiniereCode poll.code := kdcAsyncPollBody _ _ body (kdcFunctionCode none args.1.body)
      have declLookup : ([head] ++ poll.code)[i]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          asyncFunctionFragment, List.singleton_append] using lookup
      rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at declLookup
      exact hb (i - 1) name ps res g skip m calls eff declLookup
  | constant cn ordinary written valid value static fits =>
      have hb := Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value)
      have declLookup : ((expr 0 value).code ++ [Befehl.bindeWert 0 written.type true])[i]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.singleton_append] using lookup
      by_cases within : i < (expr 0 value).code.length
      · rw [List.getElem?_append_left within] at declLookup
        exact (hb i (Befehl.definiere name ps res g skip m calls eff) declLookup
          name ps res g skip m calls eff) rfl
      · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at declLookup
        have hidx : i - (expr 0 value).code.length = 0 := by
          have hs := (List.getElem?_eq_some_iff.mp declLookup).1
          simp only [List.length_cons, List.length_nil] at hs
          omega
        rw [hidx] at declLookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at declLookup
        cases declLookup
  | record exported cn fields valid distinct =>
      have hkd : KeinDefiniereCode (decl (Decl.record exported cn fields valid distinct)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply kdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | tagged exported cn first tail valid distinct =>
      have hkd : KeinDefiniereCode (decl (Decl.tagged exported cn first tail valid distinct)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply kdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | table item =>
      have hkd : KeinDefiniereCode (decl (Decl.table item)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply kdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | effectGroup item =>
      have hkd : KeinDefiniereCode (decl (Decl.effectGroup item)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply kdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | environment cn abi row secret =>
      have hkd : KeinDefiniereCode (decl (Decl.environment cn abi row secret : Decl before before)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply kdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup

private theorem laderPcBeiDefiniere_mitPrefix :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
        off ≤ pc →
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
        ∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2 := by
  intro before after tree
  induction tree with
  | done =>
      intro off pre hlen pc name ps res g skip m calls eff hge lookup
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      rw [List.getElem?_append_right (by simpa only [hlen] using hge)] at lookup
      have hlt : pc - pre.length < 2 := by
        have hs := (List.getElem?_eq_some_iff.mp lookup).1
        omega
      have hzero : pc - pre.length = 0 ∨ pc - pre.length = 1 := by omega
      rcases hzero with h0 | h1
      · rw [h0] at lookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
        cases lookup
      · rw [h1] at lookup
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at lookup
        cases lookup
  | @step before middle after first rest ih =>
      intro off pre hlen pc name ps res g skip m calls eff hge lookup
      simp only [unitBody, Fragment.anhaengen] at lookup
      by_cases inFirst : pc < off + (decl first).code.length
      · have iEq : pc - off < (decl first).code.length := by omega
        have declLookup : (decl first).code[pc - off]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
            simpa only [List.append_assoc] using lookup
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right (by simpa only [hlen] using hge)] at lookup1
          simpa only [hlen, Nat.add_sub_cancel_left] using lookup1
        have zeroIdx : pc - off = 0 := by
          by_contra hne
          have hpos : 0 < pc - off := Nat.pos_of_ne_zero hne
          exact declCode_keinDefiniere_hinterNull first hpos iEq declLookup
        have hpos := LaderDeclCode.laenge_pos first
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
              some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [List.append_assoc] using lookup
        obtain ⟨sp, mem, lo, hi⟩ := ih (off + (decl first).code.length)
          (pre ++ (decl first).code) preLen pc name ps res g skip m calls eff (by omega) lookup'
        exact ⟨sp, by simp only [LaderSpans, List.mem_append]; exact Or.inr mem, lo, hi⟩

theorem laderPcUnit_beiDefiniere (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (lookup : (programm u).code[pc]? = some (Befehl.definiere name ps res g skip m calls eff)) :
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
