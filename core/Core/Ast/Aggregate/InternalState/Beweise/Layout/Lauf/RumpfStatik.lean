/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Lauf/RumpfStatik.lean
  Subject:   Static facts about the body skipped by a definition header in an
             elaborated unit: the body contains no definition header, and a body
             position is never a loader position. These separate an active
             function body from the loader band.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungBasis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderBand
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- A position strictly between a definition header and its body end. -/
def ImRumpf (d skip pc : Nat) : Prop := d < pc ∧ pc < d + skip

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
  | function fn ordinary parameters result valid measure body distinct returns effects =>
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

private theorem keinDefiniereImRumpf_mitPrefix :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (d skip pc : Nat) (hge : off ≤ d) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[d]? =
            some (Befehl.definiere name ps res g skip m calls eff) →
        ImRumpf d skip pc →
        ∀ (name' : Identifier) (ps' : List (Ty .value)) (res' : Option (Ty .value))
          (g' skip' : Nat) (m' : Bool) (calls' : List Rufstelle) (eff' : Option (List CarrierEffect)),
          (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? ≠
            some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
  intro before after tree
  induction tree with
  | done =>
      intro off pre hlen d skip pc hge name ps res g m calls eff head rumpf
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at head
      have hs := (List.getElem?_eq_some_iff.mp head).1
      have len : (pre ++ [Befehl.starte mainName, Befehl.ende]).length = off + 2 := by
        simp only [List.length_append, hlen, List.length_cons, List.length_nil, Nat.add_zero]
      have hdOff : d = off ∨ d = off + 1 := by omega
      rcases hdOff with h0 | h1
      · subst d
        rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at head
        simp only [List.getElem?_cons_zero, Option.some.injEq] at head
        cases head
      · subst d
        rw [← hlen] at head
        rw [List.getElem?_append_right (Nat.le_succ (n := pre.length))] at head
        simp only [Nat.add_sub_cancel_left] at head
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at head
        cases head
  | @step before middle after first rest ih =>
      intro off pre hlen d skip pc hge name ps res g m calls eff head rumpf
      simp only [unitBody, Fragment.anhaengen] at head ⊢
      by_cases inFirst : d < off + (decl first).code.length
      · have iEq : d - off < (decl first).code.length := by omega
        have declLookup : (decl first).code[d - off]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[d]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
            simpa only [List.append_assoc] using head
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right (by simpa only [hlen] using hge)] at lookup1
          simpa only [hlen] using lookup1
        have notPos : ¬ 0 < d - off := by
          intro hpos
          exact (declCode_keinDefiniere_hinterNull first hpos iEq) declLookup
        have dOff : d = off := by omega
        have iZero : d - off = 0 := by omega
        have inside : d - off < (LaderDeclCode first).length := by
          rw [iZero]
          exact LaderDeclCode.laenge_pos first
        obtain ⟨_, hskip⟩ := LaderDeclCode.definiere_skip first inside declLookup
        subst d
        rw [hskip] at rumpf
        have hrum : off < pc ∧ pc < off + (decl first).code.length := by
          simpa only [ImRumpf] using rumpf
        intro name' ps' res' g' skip' m' calls' eff' look
        have pcIdx : pc - off < (decl first).code.length := by omega
        have pcLookup : (decl first).code[pc - off]? =
            some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
            simpa only [List.append_assoc] using look
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          have hOffPc : off ≤ pc := by omega
          rw [List.getElem?_append_right (by simpa only [hlen] using hOffPc)] at lookup1
          simpa only [hlen] using lookup1
        have pos : 0 < pc - off := by omega
        exact (declCode_keinDefiniere_hinterNull first pos pcIdx) pcLookup
      · have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have head' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[d]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [List.append_assoc] using head
        have hge' : off + (decl first).code.length ≤ d := by omega
        have result := ih (off + (decl first).code.length) (pre ++ (decl first).code)
          preLen d skip pc hge' name ps res g m calls eff
          head' rumpf
        intro name' ps' res' g' skip' m' calls' eff' look
        have look' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
            some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
          simpa only [List.append_assoc] using look
        exact result name' ps' res' g' skip' m' calls' eff' look'

/-- Inside an elaborated unit, the body skipped by a definition header contains
    no definition header. -/
theorem keinDefiniereImRumpf (u : Ast.Unit) {d skip pc : Nat}
    {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (head : (programm u).code[d]? = some (Befehl.definiere name ps res g skip m calls eff))
    (rumpf : ImRumpf d skip pc) :
    ∀ name' ps' res' g' skip' m' calls' eff',
      (programm u).code[pc]? ≠
        some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  simpa only [codeEq, List.nil_append] using
    (keinDefiniereImRumpf_mitPrefix u.2 0 [] rfl d skip pc (Nat.zero_le _) name ps res g m calls eff
      (by simpa only [codeEq, List.nil_append] using head) rumpf)

end Gabbro.Core.Ast.InternalState
