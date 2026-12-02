/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/Lage/FlagKern.lean
  Subject:   The source measure flag of an installed definition header agrees
              with the measure of its kernel. With unique declaration names this
              gives the runtime-to-source connection for the call transport.
              No definition, model or pinned statement changes.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.Lage.MeasuredHeader
public import Core.Beobachtung.SchrankenBeweise.KostenSchaetzer

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem definiere_decl_flag {before after : Scope} (d : Decl before after)
    {i : Nat} {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some (.definiere name ps res g skip m calls eff)) :
    (∃ kern, findeKern (.step d (UnitBody.done : UnitBody after after)) name = some kern ∧
      m = kern.mass.isSome) ∨
      (∃ params : List (Ty .value),
        ps = [(AsyncColdCall.ofParameters name params).layout.type]) := by
  obtain ⟨hi0, _⟩ := LaderDeclCode.definiere_skip d (m := 0) inside lookup
  subst i
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
      left
      have headLookup : (decl (Decl.function fn ordinary parameters result valid measure body
          distinct returns effects vertrag : Decl before before)).code[0]? =
          some (functionInstruction before fn parameters result measure.isSome
            (functionCode result measure body) (declaredEffects effects)) := by
        simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.cons_append, List.getElem?_cons_zero]
      have bEq : functionInstruction before fn parameters result measure.isSome
          (functionCode result measure body) (declaredEffects effects) =
          .definiere name ps res g skip m calls eff :=
        Option.some.inj (headLookup.symm.trans lookup)
      have fnVal : fn.val = name.val := by
        have := congrArg Befehl.funktionsname bEq
        simp only [functionInstruction, Fragment.functionHeader, Befehl.funktionsname] at this
        exact Option.some.inj this
      have fnEq : fn = name := Subtype.ext fnVal
      subst fn
      have flagEq : m = measure.isSome := by
        dsimp only [functionInstruction, Fragment.functionHeader] at bEq
        cases bEq
        rfl
      refine ⟨⟨⟨_, _, body⟩, measure⟩, ?_, flagEq⟩
      simp only [findeKern, beq_self_eq_true, if_true]
  | asyncFunction args =>
      right
      have headLookup : (decl (Decl.asyncFunction args : Decl before before)).code[0]? =
          some (asyncFunctionHeader args.1.name
            (args.1.parameters.map fun p => (Parameter.written p).type)
            (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
            (asyncPollBody args.1.name
              (args.1.parameters.map fun p => (Parameter.written p).type)
              (functionCode args.1.result none args.1.body))) := by
        simp only [decl, Fragment.mitScope_code, asyncFunctionFragment,
          Fragment.anhaengen, Fragment.einzel, List.cons_append, List.getElem?_cons_zero]
      have bEq : asyncFunctionHeader args.1.name
          (args.1.parameters.map fun p => (Parameter.written p).type)
          (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
          (asyncPollBody args.1.name
            (args.1.parameters.map fun p => (Parameter.written p).type)
            (functionCode args.1.result none args.1.body)) =
          .definiere name ps res g skip m calls eff :=
        Option.some.inj (headLookup.symm.trans lookup)
      have nameVal : name.val = args.1.name.val := by
        have := congrArg Befehl.funktionsname bEq
        simp only [asyncFunctionHeader, Fragment.functionHeader, Befehl.funktionsname] at this
        exact (Option.some.inj this).symm
      have nameEq : name = args.1.name := Subtype.ext nameVal
      subst name
      dsimp only [asyncFunctionHeader, Fragment.functionHeader] at bEq
      cases bEq
      exact ⟨args.1.parameters.map fun p => (Parameter.written p).type, rfl⟩
  | constant cn ordinary written valid value static fits =>
      exfalso
      have headLookup : (expr 0 value).code[0]? =
          some (.definiere name ps res g skip m calls eff) := by
        have headDecl : ((expr 0 value).code ++
            [Befehl.bindeWert 0 written.type true])[0]? =
            some (.definiere name ps res g skip m calls eff) := by
          simpa only [decl, Fragment.mitScope_code, Fragment.anhaengen,
            Fragment.einzel] using lookup
        have within : 0 < (expr 0 value).code.length := by
          cases value <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
            List.length_append, List.length_cons, List.length_nil] <;> omega
        rw [List.getElem?_append_left within] at headDecl
        exact headDecl
      exact Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value) 0
        (.definiere name ps res g skip m calls eff) headLookup name ps res g skip m calls eff rfl
  | record exported cn fields valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | tagged exported cn first tail valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | table item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | effectGroup item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | environment cn abi row secret =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup

private theorem findeKernNameMemFlag {before after} (tree : UnitBody before after)
    {name : Identifier} {kern : FunktionsKern} (found : findeKern tree name = some kern) :
    name ∈ alleFunktionen tree := by
  induction tree with
  | done => cases found
  | step first rest ih =>
    cases first with
    | function fn ordinary params result valid measure body distinct returns effects vertrag =>
      simp only [findeKern] at found
      split at found
      · rename_i eqn
        cases found
        have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp eqn)
        subst fn
        simp only [alleFunktionen]
        exact List.mem_cons_self
      · simp only [alleFunktionen]
        exact List.mem_cons_of_mem fn (ih found)
    | _ => simpa only [findeKern, alleFunktionen] using ih found

private theorem definiere_imUnit_flag :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
      (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      ((alleFunktionen tree).map Subtype.val).Nodup →
      (∃ kern, findeKern tree name = some kern ∧ m = kern.mass.isSome) ∨
        (∃ params : List (Ty .value),
          ps = [(AsyncColdCall.ofParameters name params).layout.type]) := by
  intro before after tree
  induction tree with
  | done =>
      intro off pre hlen pc name ps res g skip m calls eff lookup here nodup
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      rcases here with ⟨sp, spMem, lo, hi⟩
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at spMem
      rcases spMem with rfl | rfl
      · have pcEq : pc = off := by omega
        subst pc
        have lk : [Befehl.starte mainName, Befehl.ende][0]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          rw [List.getElem?_append_right (by omega : pre.length ≤ off)] at lookup
          have idx : off - pre.length = 0 := by omega
          rw [idx] at lookup
          exact lookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lk
        cases lk
      · have pcEq : pc = off + 1 := by omega
        subst pc
        rw [List.getElem?_append_right (by omega : pre.length ≤ off + 1)] at lookup
        have idx : off + 1 - pre.length = 1 := by omega
        rw [idx] at lookup
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at lookup
        cases lookup
  | @step before middle after first rest ih =>
      intro off pre hlen pc name ps res g skip m calls eff lookup here nodup
      rcases here with ⟨sp, spMem, lo, hi⟩
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        have bandLe : (LaderDeclCode first).length ≤ (decl first).code.length :=
          LaderDeclCode.laenge_le first
        have iEq : pc - off < (LaderDeclCode first).length := by omega
        have declLookup : (decl first).code[pc - off]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
            simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using lookup
          have hle2 : pc < off + (decl first).code.length := by omega
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right (by omega : pre.length ≤ pc)] at lookup1
          simpa only [hlen, Nat.add_sub_cancel_left] using lookup1
        rcases definiere_decl_flag first iEq declLookup with ⟨kern, found, flag⟩ | cold
        · left
          cases first with
          | function fn ordinary params result valid measure body distinct returns effects vertrag =>
              simp only [findeKern] at found
              split at found
              · rename_i eqn
                cases found
                have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp eqn)
                subst fn
                simp only [findeKern, beq_self_eq_true, if_true]
                exact ⟨⟨⟨_, _, body⟩, measure⟩, rfl, flag⟩
              · cases found
          | _ => cases found
        · right
          exact cold
      · have ihHere : ∃ sp ∈ LaderSpans rest (off + (decl first).code.length),
            sp.1 ≤ pc ∧ pc < sp.2 := ⟨sp, spRest, lo, hi⟩
        have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using lookup
        have nodupAll : (alleFunktionen (.step first rest)).Nodup :=
          (List.nodup_map_iff (fun a b h => Subtype.ext h)).mp nodup
        have nodupRest : (alleFunktionen rest).Nodup := by
          cases first with
          | function fn ordinary params result valid measure body distinct returns effects vertrag =>
              have nd : (fn :: alleFunktionen rest).Nodup := by
                simpa only [alleFunktionen] using nodupAll
              exact nd.of_cons
          | _ => simpa only [alleFunktionen] using nodupAll
        rcases ih (off + (decl first).code.length) (pre ++ (decl first).code) preLen
            pc name ps res g skip m calls eff lookup' ihHere
            ((List.nodup_map_iff (fun a b h => Subtype.ext h)).mpr nodupRest) with
          ⟨kern, found, flag⟩ | cold
        · left
          cases first with
          | function fn ordinary params result valid measure body distinct returns effects vertrag =>
              by_cases same : fn.val == name.val
              · exfalso
                have hmem : name ∈ alleFunktionen rest := findeKernNameMemFlag rest found
                have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp same)
                subst fn
                exact (List.nodup_cons.mp nodupAll).1 hmem
              · simpa only [findeKern, same, if_false] using ⟨kern, found, flag⟩
          | _ => simpa only [findeKern] using ⟨kern, found, flag⟩
        · right
          exact cold

/-- The flag of a definition header in the installed program equals the measure
    flag of its unique source kernel. -/
theorem definiere_imProgramm_flag (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (lookup : (programm u).code[pc]? = some (Befehl.definiere name ps res g skip m calls eff))
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup) :
    (∃ kern, findeKern u.2 name = some kern ∧ m = kern.mass.isSome) ∨
      (∃ params : List (Ty .value),
        ps = [(AsyncColdCall.ofParameters name params).layout.type]) := by
  have here : LaderPcUnit u pc :=
    Gabbro.Core.Ast.InternalState.laderPcUnit_beiDefiniere u lookup
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup
  rcases here with ⟨sp, spMem, lo, hi⟩
  exact definiere_imUnit_flag u.2 0 [] rfl pc name ps res g skip m calls eff lookup
    ⟨sp, spMem, lo, hi⟩ nodup

/-- Runtime descent flag and source measure agree for every installed function
    whose header comes from a synchronous declaration; a cold asynchronous
    header is reported separately. -/
theorem funktionenHerkunft_flag_ausHerkunft {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r)
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup)
    {f : Funktion} (fmem : f ∈ r.funktionen) :
    (∃ kern, findeKern u.2 f.name = some kern ∧
      f.misstAbstieg = kern.mass.isSome) ∨
      (∃ params : List (Ty .value),
        f.parameter = [(AsyncColdCall.ofParameters f.name params).layout.type]) := by
  obtain ⟨d, skip, header, adr⟩ := herkunft f fmem
  rcases definiere_imProgramm_flag u header nodup with ⟨kern, found, flag⟩ | cold
  · exact Or.inl ⟨kern, found, flag⟩
  · obtain ⟨params, psEq⟩ := cold
    exact Or.inr ⟨params, psEq⟩

end Gabbro.Core.Beobachtung
