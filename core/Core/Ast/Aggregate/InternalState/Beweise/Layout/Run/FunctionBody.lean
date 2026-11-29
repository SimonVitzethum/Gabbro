/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/FunctionBody.lean
  Subject:   The body of a definition header, the instructions between the
             header and its jump target, contains no definition header.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungBasis
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem fbKdcAppend {a b : List Befehl}
    (ha : KeinDefiniereCode a) (hb : KeinDefiniereCode b) : KeinDefiniereCode (a ++ b) := by
  intro i name ps res g skip m calls eff lookup
  by_cases within : i < a.length
  · rw [List.getElem?_append_left within] at lookup
    exact ha i name ps res g skip m calls eff lookup
  · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup
    exact hb (i - a.length) name ps res g skip m calls eff lookup

private theorem fbKdcVonListe {code : List Befehl}
    (h : ∀ b ∈ code, b.funktionsname = none) : KeinDefiniereCode code := by
  intro i name ps res g skip m calls eff lookup
  have hb := h (Befehl.definiere name ps res g skip m calls eff)
    (List.mem_iff_getElem?.mpr ⟨i, lookup⟩)
  simp only [Befehl.funktionsname] at hb
  cases hb

private theorem fbKdcAusdruck (slot : Nat) (e : Expr scope type) :
    KeinDefiniereCode (expr slot e).code := by
  intro i name ps res g skip m calls eff lookup
  exact (Ausdruckscode.keinDefiniere (expr_ausdruckscode slot e) i
    (Befehl.definiere name ps res g skip m calls eff) lookup name ps res g skip m calls eff) rfl

private theorem fbKdcMeasurePrologue (measure : Option (Measure scope)) :
    KeinDefiniereCode (measurePrologue measure).code := by
  cases measure with
  | none =>
      simp only [measurePrologue, Fragment.leer]
      intro i name ps res g skip m calls eff lookup
      cases lookup
  | some m =>
      change KeinDefiniereCode ((expr 0 m.expression).code ++ [Befehl.pruefeMass 0])
      exact fbKdcAppend (fbKdcAusdruck 0 m.expression) (fbKdcVonListe (by
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl))

private theorem fbKdcFunctionCode {result} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    KeinDefiniereCode (functionCode result measure body).code := by
  change KeinDefiniereCode
    (((measurePrologue measure).code ++ (bracedBlock body).code) ++ [Befehl.rueckVoid])
  exact fbKdcAppend (fbKdcAppend (fbKdcMeasurePrologue measure) (braced_keinDefiniere body)) (fbKdcVonListe (by
    intro b mem
    simp only [List.mem_singleton] at mem
    subst b
    rfl))

private theorem fbKdcAsyncPollPrologue (name : Identifier) (params : List (Ty .value)) (slot : Nat) :
    KeinDefiniereCode (asyncPollPrologue name params slot) := by
  apply fbKdcVonListe
  intro b mem
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fbKdcAsyncPollBody (name : Identifier) (params : List (Ty .value))
    (body : Fragment) (hbody : KeinDefiniereCode body.code) :
    KeinDefiniereCode (asyncPollBody name params body).code := by
  change KeinDefiniereCode
    (([Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue name params 0) ++ body.code)
  exact fbKdcAppend (fbKdcAppend (fbKdcVonListe (by
    intro b mem
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl)) (fbKdcAsyncPollPrologue name params 0)) hbody

private theorem fbDeclCode_noDefine_hinterNull {before after : Scope} (d : Decl before after)
    {i : Nat} (hi : 0 < i) (hiLen : i < (decl d).code.length)
    {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle}
    {eff : Option (List CarrierEffect)} :
    (decl d).code[i]? ≠ some (Befehl.definiere name ps res g skip m calls eff) := by
  intro lookup
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects =>
      have hb : KeinDefiniereCode (functionCode result measure body).code :=
        fbKdcFunctionCode measure body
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
      have hb : KeinDefiniereCode poll.code := fbKdcAsyncPollBody _ _ body (fbKdcFunctionCode none args.1.body)
      have declLookup : ([head] ++ poll.code)[i]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          asyncFunctionFragment, List.singleton_append] using lookup
      rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at declLookup
      exact hb (i - 1) name ps res g skip m calls eff declLookup
  | constant cn ordinary written valid value static fits =>
      have hb : KeinDefiniereCode ((expr 0 value).code ++
          [Befehl.bindeWert 0 written.type true]) :=
        fbKdcAppend (fbKdcAusdruck 0 value) (fbKdcVonListe (by
          intro b mem
          simp only [List.mem_singleton] at mem
          subst b
          rfl))
      exact hb i name ps res g skip m calls eff (by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.singleton_append] using lookup)
  | record exported cn fields valid distinct =>
      have hkd : KeinDefiniereCode (decl (Decl.record exported cn fields valid distinct)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply fbKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | tagged exported cn first tail valid distinct =>
      have hkd : KeinDefiniereCode (decl (Decl.tagged exported cn first tail valid distinct)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply fbKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | table item =>
      have hkd : KeinDefiniereCode (decl (Decl.table item)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction]
        apply fbKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | effectGroup item =>
      have hkd : KeinDefiniereCode (decl (Decl.effectGroup item)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply fbKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | environment cn abi row secret =>
      have hkd : KeinDefiniereCode (decl (Decl.environment cn abi row secret : Decl before before)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply fbKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup

private theorem fbDefiniereSkipGtEinsMitPrefix :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
        off ≤ pc →
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
        1 < skip := by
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
          exact fbDeclCode_noDefine_hinterNull first hpos iEq declLookup
        rw [zeroIdx] at declLookup
        obtain ⟨_, hskip⟩ := LaderDeclCode.definiere_skip first (m := 0) (by
          rw [zeroIdx]
          exact LaderDeclCode.laenge_pos first) declLookup
        rw [hskip]
        cases first with
        | function fn ordinary parameters result valid measure body distinct returns effects =>
            simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
              List.length_cons, List.length_append, List.length_singleton, List.length_nil,
              Nat.zero_add]
            simp only [functionCode, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
              List.length_append, List.length_cons, List.length_nil]
            omega
        | asyncFunction args =>
            simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
              Fragment.einzel, List.length_cons, List.length_append, List.length_singleton,
              List.length_nil, Nat.zero_add]
            simp only [asyncPollBody, asyncPollPrologue, functionCode, Fragment.anhaengen,
              Fragment.einzel, Fragment.mitScope_code, List.length_append, List.length_cons,
              List.length_nil]
            omega
        | constant cn ordinary written valid value static fits =>
            exfalso
            have within : 0 < (expr 0 value).code.length := by
              cases value <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
                List.length_append, List.length_cons, List.length_nil] <;> omega
            have dl : (expr 0 value).code[0]? =
                some (Befehl.definiere name ps res g skip m calls eff) := by
              simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
                List.getElem?_append_left within] using declLookup
            exact fbKdcAusdruck 0 value 0 name ps res g skip m calls eff dl
        | record exported cn fields valid distinct =>
            exfalso
            simp only [decl, Fragment.einzel, Fragment.mitScope_code,
              List.getElem?_cons_zero, Option.some.injEq] at declLookup
            cases declLookup
        | tagged exported cn first tail valid distinct =>
            exfalso
            simp only [decl, Fragment.einzel, Fragment.mitScope_code,
              List.getElem?_cons_zero, Option.some.injEq] at declLookup
            cases declLookup
        | table item =>
            exfalso
            simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
              List.getElem?_cons_zero, Option.some.injEq] at declLookup
            cases declLookup
        | effectGroup item =>
            exfalso
            simp only [decl, Fragment.einzel, Fragment.mitScope_code,
              List.getElem?_cons_zero, Option.some.injEq] at declLookup
            cases declLookup
        | environment cn abi row secret =>
            exfalso
            simp only [decl, Fragment.einzel, Fragment.mitScope_code,
              List.getElem?_cons_zero, Option.some.injEq] at declLookup
            cases declLookup
      · have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [List.append_assoc] using lookup
        exact ih (off + (decl first).code.length) (pre ++ (decl first).code) preLen
          pc name ps res g skip m calls eff (by omega) lookup'

/-- A definition header always skips at least its body's final instruction. -/
theorem definiere_skip_gt_eins (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (head : (programm u).code[pc]? =
      some (Befehl.definiere name ps res g skip m calls eff)) : 1 < skip := by
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at head
  have hnil : (unitBody (UnitBody.done : UnitBody [] [])).code = [] := rfl
  rw [← hnil] at head
  exact fbDefiniereSkipGtEinsMitPrefix u.2 0 [] rfl pc name ps res g skip m calls eff
    (Nat.zero_le _) (by simpa only [hnil, List.nil_append] using head)

private theorem fbFunctionBody_noDefine_punkt_mitPrefix :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
        off ≤ pc →
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
        ∀ i, pc < i → i < pc + skip →
          ∀ name' ps' res' g' skip' m' calls' eff',
          (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[i]? ≠
            some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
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
      intro off pre hlen pc name ps res g skip m calls eff hge lookup i hpc hi
        name' ps' res' g' skip' m' calls' eff' lookupI
      simp only [unitBody, Fragment.anhaengen] at lookup lookupI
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
          exact fbDeclCode_noDefine_hinterNull first hpos iEq declLookup
        have inside : pc - off < (LaderDeclCode first).length := by
          rw [zeroIdx]
          exact LaderDeclCode.laenge_pos first
        obtain ⟨_, hskip⟩ := LaderDeclCode.definiere_skip first (m := 0) inside declLookup
        have pcEq : pc = off := by omega
        subst pc
        have iInFirst : i < off + (decl first).code.length := by omega
        have declLookupI : (decl first).code[i - off]? =
            some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
          have lookupI1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[i]? =
              some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
            simpa only [List.append_assoc] using lookupI
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookupI1
          rw [List.getElem?_append_right (by simpa only [hlen] using (by omega : off ≤ i))] at lookupI1
          simpa only [hlen, Nat.add_sub_cancel_left] using lookupI1
        have iPos : 0 < i - off := by omega
        have iLen : i - off < (decl first).code.length := by omega
        exact fbDeclCode_noDefine_hinterNull first iPos iLen declLookupI
      · have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [List.append_assoc] using lookup
        have lookupI' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[i]? =
              some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
          simpa only [List.append_assoc] using lookupI
        exact ih (off + (decl first).code.length) (pre ++ (decl first).code) preLen
          pc name ps res g skip m calls eff (by omega) lookup' i hpc hi
          name' ps' res' g' skip' m' calls' eff' lookupI'

/-- No definition header occurs strictly between a definition header and its
    jump target in the elaborated program. -/
theorem functionBody_noDefine_punkt (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (head : (programm u).code[pc]? =
      some (Befehl.definiere name ps res g skip m calls eff)) :
    ∀ i, pc < i → i < pc + skip →
      ∀ name' ps' res' g' skip' m' calls' eff',
      (programm u).code[i]? ≠
        some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at head ⊢
  have hnil : (unitBody (UnitBody.done : UnitBody [] [])).code = [] := rfl
  rw [← hnil] at head
  exact fbFunctionBody_noDefine_punkt_mitPrefix u.2 0 [] rfl pc name ps res g skip m calls eff
    (Nat.zero_le _) (by simpa only [hnil, List.nil_append] using head)

/-- The body slice of a definition header contains no definition header. -/
theorem functionBody_noDefine (u : Ast.Unit) {pc skip : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (head : (programm u).code[pc]? =
      some (Befehl.definiere name ps res g skip m calls eff)) :
    KeinDefiniereCode (((programm u).code.take (pc + skip)).drop (pc + 1)) := by
  intro j name' ps' res' g' skip' m' calls' eff' lookup
  rw [List.getElem?_drop] at lookup
  have hs := (List.getElem?_eq_some_iff.mp lookup).1
  simp only [List.length_take] at hs
  have hlt : pc + 1 + j < pc + skip := by omega
  rw [List.getElem?_take_of_lt hlt] at lookup
  exact functionBody_noDefine_punkt u head (pc + 1 + j) (by omega) hlt
    name' ps' res' g' skip' m' calls' eff' lookup

end Gabbro.Core.Ast.InternalState
