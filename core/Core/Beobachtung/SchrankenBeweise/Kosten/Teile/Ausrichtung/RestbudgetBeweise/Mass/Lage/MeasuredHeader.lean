/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/Lage/MeasuredHeader.lean
  Subject:   An installed header that measures descent belongs to a source kernel
             with a measure, and a repeated unmeasured callee halts the call.
             These are the two local facts behind the mass-placement clauses.
             No definition, model or pinned statement changes.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.EintrittKern
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunft
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungBasis
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungStatik

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem measuredDeclHeader {before after : Scope} (d : Decl before after)
    {i : Nat} {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some (.definiere name ps res g skip m calls eff))
    (measured : m = true) :
    ∃ kern, findeKern (.step d (UnitBody.done : UnitBody after after)) name = some kern ∧
      kern.mass.isSome := by
  obtain ⟨hi0, _⟩ := LaderDeclCode.definiere_skip d (m := 0) inside lookup
  subst i
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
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
      have measureSome : measure.isSome = true := by
        dsimp only [functionInstruction, Fragment.functionHeader] at bEq
        cases bEq
        exact measured
      refine ⟨⟨⟨_, _, body⟩, measure⟩, ?_, ?_⟩
      · simp only [findeKern, beq_self_eq_true, if_true]
      · exact measureSome
  | asyncFunction args =>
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
      dsimp only [asyncFunctionHeader, Fragment.functionHeader] at bEq
      cases bEq
      cases measured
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

private theorem measuredKernOfRest {before middle after} (first : Decl before middle)
    (rest : UnitBody middle after) {name : Identifier} {kern : FunktionsKern}
    (found : findeKern (.step first (UnitBody.done : UnitBody middle middle)) name = some kern)
    (measured : kern.mass.isSome) :
    ∃ kern', findeKern (.step first rest) name = some kern' ∧ kern'.mass.isSome := by
  cases first with
  | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
      simp only [findeKern] at found
      split at found
      · rename_i eqn
        cases found
        simp only [findeKern, eqn, if_true]
        exact ⟨⟨⟨_, _, body⟩, measure⟩, rfl, measured⟩
      · cases found
  | _ =>
      simp only [findeKern] at found
      cases found

private theorem findeKernNameMem {before after} (tree : UnitBody before after)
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
      | _ =>
          simpa only [findeKern, alleFunktionen] using ih found

private theorem measuredKernInUnit :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
      (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      ((alleFunktionen tree).map Subtype.val).Nodup →
      m = true →
      ∃ kern, findeKern tree name = some kern ∧ kern.mass.isSome := by
  intro before after tree
  induction tree with
  | done =>
      intro off pre hlen pc name ps res g skip m calls eff lookup here nodup measured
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
      intro off pre hlen pc name ps res g skip m calls eff lookup here nodup measured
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
        obtain ⟨kern, found, massSome⟩ :=
          measuredDeclHeader first iEq declLookup measured
        exact measuredKernOfRest first rest found massSome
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
          | constant name ordinary written valid value static fits => simpa only [alleFunktionen] using nodupAll
          | record exported name fields valid distinct => simpa only [alleFunktionen] using nodupAll
          | tagged exported name firstCase tailCases valid distinct => simpa only [alleFunktionen] using nodupAll
          | table item => simpa only [alleFunktionen] using nodupAll
          | effectGroup item => simpa only [alleFunktionen] using nodupAll
          | environment name abi row secret => simpa only [alleFunktionen] using nodupAll
          | asyncFunction args => simpa only [alleFunktionen] using nodupAll
        rcases ih (off + (decl first).code.length) (pre ++ (decl first).code) preLen
            pc name ps res g skip m calls eff lookup' ihHere
            ((List.nodup_map_iff (fun a b h => Subtype.ext h)).mpr nodupRest) measured with ⟨kern, found, massSome⟩
        cases first with
        | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
            by_cases same : fn.val == name.val
            · exfalso
              have hmem : name ∈ alleFunktionen rest := findeKernNameMem rest found
              have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp same)
              subst fn
              exact (List.nodup_cons.mp nodupAll).1 hmem
            · simpa only [findeKern, same, if_false] using ⟨kern, found, massSome⟩
        | _ => simpa only [findeKern] using ⟨kern, found, massSome⟩

/-- A definition header that measures descent belongs to a source kernel whose
    measure is installed. -/
theorem measuredHeaderHasKernel (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (lookup : (programm u).code[pc]? = some (Befehl.definiere name ps res g skip m calls eff))
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup)
    (measured : m = true) :
    ∃ kern, findeKern u.2 name = some kern ∧ kern.mass.isSome := by
  have here : LaderPcUnit u pc :=
    Gabbro.Core.Ast.InternalState.laderPcUnit_beiDefiniere u lookup
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup
  rcases here with ⟨sp, spMem, lo, hi⟩
  exact measuredKernInUnit u.2 0 [] rfl pc name ps res g skip m calls eff lookup
    ⟨sp, spMem, lo, hi⟩ nodup measured

/-- An installed function that measures descent has a source kernel with an
    installed measure. -/
theorem funktionenHerkunft_measuredHatKern {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) {f : Funktion} (fmem : f ∈ r.funktionen)
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup)
    (measured : f.misstAbstieg = true) :
    ∃ kern, findeKern u.2 f.name = some kern ∧ kern.mass.isSome := by
  obtain ⟨d, skip, header, adr⟩ := herkunft f fmem
  exact measuredHeaderHasKernel u header nodup measured

/-- A call to an unmeasured callee whose name is already suspended halts. -/
theorem rufWiederholungUngemessenHalt (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) {callee : Funktion}
    (found : Funktion.finde r.funktionen name = some callee)
    (unmeasured : callee.misstAbstieg = false)
    {k : Fortsetzung} (kmem : k ∈ r.fortsetzungen) (knamed : k.funktion = some name) :
    ∃ reason, r.ruf name args bind = r.halt reason := by
  have hitRest : r.fortsetzungen.any
      (fun k => (k.funktion.map Subtype.val) == some name.val) = true := by
    apply List.any_eq_true.mpr
    exact ⟨k, kmem, by
      change (k.funktion.map (fun f : Identifier => f.val) == some name.val) = true
      rw [knamed]
      simp only [Option.map_some, beq_self_eq_true]⟩
  cases hargs : r.rufArgumente 0 args callee.parameter with
  | none =>
      simp only [Rahmen.ruf, found, hargs]
      exact ⟨.ungueltigerRuf name, rfl⟩
  | some values =>
      cases hbind : bind with
      | none =>
          have hab : ((⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen,
              r.funktion, r.mass, (none : Option (Ty .value))⟩ : Fortsetzung) ::
              r.fortsetzungen).any (fun k => (k.funktion.map Subtype.val) == some name.val) &&
              !callee.misstAbstieg := by
            simp only [List.any_cons, hitRest, Bool.or_true, unmeasured, Bool.not_false, Bool.true_and]
          simp only [Rahmen.ruf, found, hargs, hbind, hab, if_true]
          exact ⟨.abstieg name, rfl⟩
      | some target =>
          cases hres : callee.result with
          | none =>
              simp only [Rahmen.ruf, found, hargs, hbind, hres]
              exact ⟨.ungueltigerRuf name, rfl⟩
          | some source =>
              cases hfits : tyFits source target with
              | false =>
                  simp only [Rahmen.ruf, found, hargs, hbind, hres, hfits]
                  exact ⟨.ungueltigerRuf name, rfl⟩
              | true =>
                  have hab : ((⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen,
                      r.funktion, r.mass, (some target : Option (Ty .value))⟩ : Fortsetzung) ::
                      r.fortsetzungen).any (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                      !callee.misstAbstieg := by
                    simp only [List.any_cons, hitRest, Bool.or_true, unmeasured, Bool.not_false, Bool.true_and]
                  simp only [Rahmen.ruf, found, hargs, hbind, hres, hfits, hab, if_true]
                  exact ⟨.abstieg name, rfl⟩

end Gabbro.Core.Beobachtung
