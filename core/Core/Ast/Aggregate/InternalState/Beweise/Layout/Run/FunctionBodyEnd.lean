/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/FunctionBodyEnd.lean
  Subject:   The final instruction of every function body is the void return.
              A definition header skips exactly to the end of its declaration,
              so the instruction before the header's jump target is the emitted
              function code's last instruction.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBody
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem fbAppendLast {a : List Befehl} : (a ++ [Befehl.rueckVoid])[a.length]? = some Befehl.rueckVoid := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

private theorem fbFunctionCodeLetzte {result} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    (functionCode result measure body).code[(functionCode result measure body).code.length - 1]? =
      some Befehl.rueckVoid := by
  change (((measurePrologue measure).code ++ (bracedBlock body).code) ++ [Befehl.rueckVoid])[
    (((measurePrologue measure).code ++ (bracedBlock body).code) ++ [Befehl.rueckVoid]).length - 1]? =
      some Befehl.rueckVoid
  have hidx : (((measurePrologue measure).code ++ (bracedBlock body).code) ++
      [Befehl.rueckVoid]).length - 1 =
      ((measurePrologue measure).code ++ (bracedBlock body).code).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel_right]
  rw [hidx]
  exact fbAppendLast

private theorem fbAsyncPollLetzte (name : Identifier) (params : List (Ty .value))
    (body : Fragment) (hbody : body.code[body.code.length - 1]? = some Befehl.rueckVoid) :
    (asyncPollBody name params body).code[(asyncPollBody name params body).code.length - 1]? =
      some Befehl.rueckVoid := by
  let pre := [Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue name params 0
  change (pre ++ body.code)[(pre ++ body.code).length - 1]? = some Befehl.rueckVoid
  have hpos : 0 < body.code.length := by
    have hs := (List.getElem?_eq_some_iff.mp hbody).1
    omega
  rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
  have hidx : (pre ++ body.code).length - 1 - pre.length = body.code.length - 1 := by
    simp only [List.length_append]
    omega
  rw [hidx]
  exact hbody

private theorem fbAsyncPollPrologueNoDefine (name : Identifier) (params : List (Ty .value)) :
    KeinDefiniereCode (asyncPollPrologue name params 0) := by
  apply kdcVonListe
  intro b mem
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fbAsyncPollNoDefine (name : Identifier) (params : List (Ty .value))
    (body : Fragment) (hbody : KeinDefiniereCode body.code) :
    KeinDefiniereCode (asyncPollBody name params body).code := by
  let pre := [Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue name params 0
  change KeinDefiniereCode (pre ++ body.code)
  exact kdcAppend (kdcAppend (kdcVonListe (by
    intro b mem
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl)) (fbAsyncPollPrologueNoDefine name params)) hbody

private theorem fbKdcAusdruck (slot : Nat) (e : Expr scope type) :
    KeinDefiniereCode (expr slot e).code := by
  intro i name ps res g skip m calls eff lookup
  exact (Ausdruckscode.keinDefiniere (expr_ausdruckscode slot e) i
    (Befehl.definiere name ps res g skip m calls eff) lookup name ps res g skip m calls eff) rfl

private theorem fbDeclLetzte (d : Decl before after) :
    (decl d).code[(decl d).code.length - 1]? = some Befehl.rueckVoid ∨
    ¬ ∃ name ps res g skip m calls eff,
      (decl d).code[0]? = some (Befehl.definiere name ps res g skip m calls eff) := by
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects _ =>
      left
      let head := functionInstruction before fn parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects)
      let fc := (functionCode result measure body).code
      change ([head] ++ fc)[([head] ++ fc).length - 1]? = some Befehl.rueckVoid
      have hl : ([head] ++ fc).length = fc.length + 1 := by
        change (head :: fc).length = fc.length + 1
        rfl
      have hlHead : [head].length = 1 := by
        simp only [List.length_cons, List.length_nil, Nat.zero_add]
      have hpos : 0 < fc.length := by
        change 0 < ((measurePrologue measure).code ++ (bracedBlock body).code ++
          [Befehl.rueckVoid]).length
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [List.getElem?_append_right (by omega)]
      have hidx : ([head] ++ fc).length - 1 - [head].length = fc.length - 1 := by omega
      rw [hidx]
      exact fbFunctionCodeLetzte measure body
  | asyncFunction args =>
      left
      let body := functionCode args.1.result none args.1.body
      let poll := asyncPollBody args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type) body
      let head := asyncFunctionHeader args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects) poll
      change ([head] ++ poll.code)[([head] ++ poll.code).length - 1]? = some Befehl.rueckVoid
      have hl : ([head] ++ poll.code).length = poll.code.length + 1 := by
        change (head :: poll.code).length = poll.code.length + 1
        rfl
      have hlHead : [head].length = 1 := by
        simp only [List.length_cons, List.length_nil, Nat.zero_add]
      have hposPoll : 0 < poll.code.length := by
        change 0 < (asyncPollBody args.1.name
          (args.1.parameters.map fun p => (Parameter.written p).type) body).code.length
        simp only [asyncPollBody, asyncPollPrologue, AsyncColdCall.pollCode, Fragment.anhaengen,
          List.length_append, List.length_cons, List.length_nil]
        omega
      rw [List.getElem?_append_right (by omega)]
      have hidx : ([head] ++ poll.code).length - 1 - [head].length = poll.code.length - 1 := by omega
      rw [hidx]
      exact fbAsyncPollLetzte args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type) body
        (fbFunctionCodeLetzte none args.1.body)
  | constant cn ordinary written valid value static fits =>
      right
      intro h
      rcases h with ⟨name, ps, res, g, skip, m, calls, eff, at0⟩
      have within : 0 < (expr 0 value).code.length := by
        cases value <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil] <;> omega
      have lk : (expr 0 value).code[0]? = some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.getElem?_append_left within] using at0
      exact (fbKdcAusdruck 0 value 0 name ps res g skip m calls eff) lk
  | record exported cn fields valid distinct =>
      right
      intro h
      rcases h with ⟨name, ps, res, g, skip, m, calls, eff, at0⟩
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at at0
      cases at0
  | tagged exported cn first tail valid distinct =>
      right
      intro h
      rcases h with ⟨name, ps, res, g, skip, m, calls, eff, at0⟩
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at at0
      cases at0
  | table item =>
      right
      intro h
      rcases h with ⟨name, ps, res, g, skip, m, calls, eff, at0⟩
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0
  | effectGroup item =>
      right
      intro h
      rcases h with ⟨name, ps, res, g, skip, m, calls, eff, at0⟩
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at at0
      cases at0
  | environment cn abi row secret =>
      right
      intro h
      rcases h with ⟨name, ps, res, g, skip, m, calls, eff, at0⟩
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at at0
      cases at0

private theorem fbDeclCodeNoDefineHinterNull {before after : Scope} (d : Decl before after)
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
      have dl : ([functionInstruction before fn parameters result measure.isSome
          (functionCode result measure body) (declaredEffects effects)] ++
          (functionCode result measure body).code)[i]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.singleton_append] using lookup
      rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at dl
      exact hb (i - 1) name ps res g skip m calls eff dl
  | asyncFunction args =>
      let body := functionCode args.1.result none args.1.body
      let poll := asyncPollBody args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type) body
      let head := asyncFunctionHeader args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects) poll
      have hb : KeinDefiniereCode poll.code := fbAsyncPollNoDefine _ _ body (kdcFunctionCode none args.1.body)
      have dl : ([head] ++ poll.code)[i]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          asyncFunctionFragment, List.singleton_append] using lookup
      rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at dl
      exact hb (i - 1) name ps res g skip m calls eff dl
  | constant cn ordinary written valid value static fits =>
      have hb := Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value)
      have dl : ((expr 0 value).code ++ [Befehl.bindeWert 0 written.type true])[i]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.singleton_append] using lookup
      by_cases within : i < (expr 0 value).code.length
      · rw [List.getElem?_append_left within] at dl
        exact (hb i (Befehl.definiere name ps res g skip m calls eff) dl
          name ps res g skip m calls eff) rfl
      · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at dl
        have hidx : i - (expr 0 value).code.length = 0 := by
          have hs := (List.getElem?_eq_some_iff.mp dl).1
          simp only [List.length_cons, List.length_nil] at hs
          omega
        rw [hidx] at dl
        simp only [List.getElem?_cons_zero, Option.some.injEq] at dl
        cases dl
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
        simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction]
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

private theorem fbDeclEndeBeiDefiniere {before after : Scope} (d : Decl before after)
    {i skip : Nat} {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some (Befehl.definiere name ps res g skip m calls eff)) :
    (decl d).code[skip - 1]? = some Befehl.rueckVoid := by
  obtain ⟨i0, hskip⟩ := LaderDeclCode.definiere_skip d (m := 0) inside lookup
  subst i
  have last := fbDeclLetzte d
  rcases last with hletzte | hnot
  · rw [hskip]
    exact hletzte
  · exfalso
    apply hnot
    exact ⟨name, ps, res, g, skip, m, calls, eff, lookup⟩

private theorem fbEndeMitPrefix :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
        off ≤ pc →
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc + skip - 1]? =
          some Befehl.rueckVoid := by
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
          exact fbDeclCodeNoDefineHinterNull first hpos iEq declLookup
        have inside : pc - off < (LaderDeclCode first).length := by
          rw [zeroIdx]
          exact LaderDeclCode.laenge_pos first
        obtain ⟨_, hskipEq⟩ := LaderDeclCode.definiere_skip first (m := 0) inside declLookup
        have declEnde : (decl first).code[skip - 1]? = some Befehl.rueckVoid := by
          exact fbDeclEndeBeiDefiniere first inside declLookup
        have declEnde' : (decl first).code[(decl first).code.length - 1]? = some Befehl.rueckVoid := by
          simpa only [hskipEq] using declEnde
        have pcEq : pc = off := by omega
        rw [pcEq, hskipEq]
        have lookup1 : ((pre ++ (decl first).code) ++
            ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[
              off + (decl first).code.length - 1]? = some Befehl.rueckVoid := by
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)]
          rw [List.getElem?_append_right (by
            simpa only [hlen] using (by omega : off ≤ off + (decl first).code.length - 1))]
          have idxEq : off + (decl first).code.length - 1 - off =
              (decl first).code.length - 1 := by omega
          simpa only [hlen, idxEq] using declEnde'
        simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using lookup1
      · have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [List.append_assoc] using lookup
        simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using
          (ih (off + (decl first).code.length) (pre ++ (decl first).code) preLen
            pc name ps res g skip m calls eff (by omega) lookup')

/-- The instruction immediately before a definition header's jump target is the
    void return emitted at the end of the function body. -/
theorem functionBody_letzte (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (head : (programm u).code[pc]? =
      some (Befehl.definiere name ps res g skip m calls eff)) :
    (programm u).code[pc + skip - 1]? = some Befehl.rueckVoid := by
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at head ⊢
  have hnil : (unitBody (UnitBody.done : UnitBody [] [])).code = [] := rfl
  rw [← hnil] at head
  exact fbEndeMitPrefix u.2 0 [] rfl pc name ps res g skip m calls eff
    (Nat.zero_le _) (by simpa only [hnil, List.nil_append] using head)

end Gabbro.Core.Ast.InternalState
