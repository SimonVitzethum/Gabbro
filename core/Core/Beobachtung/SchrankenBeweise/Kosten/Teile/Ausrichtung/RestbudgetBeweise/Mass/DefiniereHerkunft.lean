/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/DefiniereHerkunft.lean
  Subject:   A measured definition header is the head of a declared function,
             and the following address starts that function's measure prologue.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenEinrichtung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderErhalt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private def KeinGemessenKopf (code : List Befehl) : Prop :=
  ∀ name ps res g skip calls eff,
    Befehl.definiere name ps res g skip true calls eff ∉ code

private theorem KeinGemessenKopf.nil : KeinGemessenKopf [] :=
  fun _ _ h => List.not_mem_nil h

private theorem KeinGemessenKopf.append (a : KeinGemessenKopf left) (b : KeinGemessenKopf right) :
    KeinGemessenKopf (left ++ right) := by
  intro name ps res g skip calls eff member
  exact (List.mem_append.mp member).elim (a name ps res g skip calls eff)
    (b name ps res g skip calls eff)

private theorem KeinGemessenKopf.single
    (h : ∀ name ps res g skip calls eff, Befehl.definiere name ps res g skip true calls eff ≠ b) :
    KeinGemessenKopf [b] := by
  intro name ps res g skip calls eff member
  exact h name ps res g skip calls eff (List.mem_singleton.mp member)

private theorem KeinGemessenKopf.vonBefehl (b : Befehl) (skip : Nat)
    (h : ∀ name ps res g m calls eff, b ≠ Befehl.definiere name ps res g skip m calls eff) :
    KeinGemessenKopf [b] :=
  KeinGemessenKopf.single (fun name ps res g _ calls eff eq => h name ps res g true calls eff eq)

private theorem expr_keinGemessenKopf (slot : Nat) (e : Expr scope type) :
    KeinGemessenKopf (expr slot e).code := by
  intro name ps res g skip calls eff member
  obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp member
  exact Ausdruckscode.keinDefiniere (expr_ausdruckscode slot e) i _ lookup
    name ps res g skip true calls eff rfl

private theorem args_keinGemessenKopf (slot : Nat) (args : List (TypedExpr scope)) :
    KeinGemessenKopf (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => exact .nil
  | cons arg args ih => exact .append (expr_keinGemessenKopf slot arg.2) (ih _)

private theorem option_keinGemessenKopf (slot : Nat) (value : OptionInitializer scope count) :
    KeinGemessenKopf (optionCode slot value).code := by
  apply KeinGemessenKopf.append
  · cases value
    · exact .nil
    · exact expr_keinGemessenKopf _ _
  · exact KeinGemessenKopf.vonBefehl _ 0 (by intro name ps res g m calls eff h; cases h)

private theorem access_keinGemessenKopf (a : Access before after) :
    KeinGemessenKopf (accessCode a).code := by
  cases a <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    apply_rules [KeinGemessenKopf.append, expr_keinGemessenKopf, KeinGemessenKopf.single]
  all_goals
    intro name ps res g skip calls eff h
    cases h

private theorem narrow_keinGemessenKopf (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) : KeinGemessenKopf (narrowCode source lower upper failure).code := by
  change KeinGemessenKopf ((narrowTest source.index lower upper (narrowFailureCode failure).code.length ++
    (narrowFailureCode failure).code) ++ [_])
  apply KeinGemessenKopf.append
    (KeinGemessenKopf.append ?_ ?_) (KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h))
  · intro name ps res g skip calls eff member
    exact narrowTest_all (fun b => ∀ name ps res g skip calls eff,
      b ≠ Befehl.definiere name ps res g skip true calls eff)
      (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ h => by cases h) name ps res g skip calls eff member
  · cases failure with
    | void => exact KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h)
    | value _ payload _ =>
      exact KeinGemessenKopf.append (expr_keinGemessenKopf 0 payload)
        (KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h))

private theorem braced_keinGemessenKopf (tree : BracedBlock result before) :
    KeinGemessenKopf (bracedBlock tree).code := by
  refine @BracedBlock.rec result
    (fun _ _ t => KeinGemessenKopf (stmt t).code)
    (fun _ _ t => KeinGemessenKopf (block t).code)
    (fun _ t => KeinGemessenKopf (bracedBlock t).code)
    (fun _ _ _ _ t => KeinGemessenKopf (variantArms t).body.code)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ before tree
  case narrow => intros; exact narrow_keinGemessenKopf _ _ _ _
  all_goals
    intros
    first
    | assumption
    | apply access_keinGemessenKopf
    | simp only [Fragment.mitScope, Fragment.mitGrenzen, Fragment.mitScope_code, Fragment.mitGrenzen_code,
        stmt, block, bracedBlock, variantArms, callCode, callInstruction, whileInstruction,
        forInstruction, releaseFragment, MatchCode.prepend, Bool.false_eq_true, if_false, if_true, Fragment.anhaengen,
        Fragment.einzel]
      try split
      all_goals
        apply_rules [option_keinGemessenKopf, args_keinGemessenKopf, expr_keinGemessenKopf,
          KeinGemessenKopf.nil, KeinGemessenKopf.append, KeinGemessenKopf.single]
      all_goals
        intro name ps res g skip calls eff h
        cases h

private theorem asyncDeclaration_keinGemessenKopf (args : Surface.AsyncFunctionArgs before) :
    KeinGemessenKopf (decl (.asyncFunction args)).code := by
  simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, asyncPollBody, functionCode,
    measurePrologue, Fragment.anhaengen, Fragment.einzel, Fragment.leer, List.nil_append]
  refine KeinGemessenKopf.append
    (KeinGemessenKopf.single (fun name ps res g skip calls eff h => by
      dsimp only [asyncFunctionHeader, Fragment.functionHeader] at h
      cases h)) ?_
  refine KeinGemessenKopf.append ?_
    (KeinGemessenKopf.append (braced_keinGemessenKopf args.1.body)
      (KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h)))
  intro name ps res g skip calls eff member
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with h | h | h | h | h | h | h | h <;> cases h

private theorem findeKern_mem_imUnitBody {before after} (source : UnitBody before after)
    {name : Identifier} {kern : FunktionsKern} (found : findeKern source name = some kern) :
    name ∈ alleFunktionen source := by
  induction source with
  | done => cases found
  | @step before middle after first rest ih =>
    cases first with
    | function fn ordinary params result valid measure body distinct returns effects =>
      rw [findeKern] at found
      split at found
      · rename_i eqn
        cases found
        have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp eqn)
        simpa only [alleFunktionen, fnEq] using
          (List.mem_cons_self : name ∈ name :: alleFunktionen rest)
      · exact List.mem_cons_of_mem fn (ih found)
    | _ => simpa only [alleFunktionen] using ih found

private theorem unitBody_gemessenDefiniere {before after} (source : UnitBody before after)
    {d : Nat} {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {globals skip : Nat} {calls eff}
    (at : (unitBody source).code[d]? =
      some (.definiere name ps res globals skip true calls eff))
    (nodup : ((alleFunktionen source).map Subtype.val).Nodup) :
    ∃ (kern : FunktionsKern) (m : Measure kern.koerper.1) (pre post : List Befehl),
      findeKern source name = some kern ∧ kern.mass = some m ∧
      (unitBody source).code =
        (pre ++ [.definiere name ps res globals skip true calls eff]) ++
          (measurePrologue (some m)).code ++ post ∧ d = pre.length := by
  induction source with
  | done => cases at
  | @step before middle after first rest ih =>
      by_cases inside : d < (decl first).code.length
      · have localPC : (decl first).code[d]? =
            some (.definiere name ps res globals skip true calls eff) := by
          rw [show (unitBody (UnitBody.step first rest)).code =
            (decl first).code ++ (unitBody rest).code by rfl] at at
          rwa [List.getElem?_append_left inside] at at
        cases first with
        | function fn ordinary params result valid measure body distinct returns effects =>
          cases measure with
          | none =>
              have free : KeinGemessenKopf (decl (Decl.function fn ordinary params result valid
                  none body distinct returns effects)).code := by
                simp only [decl, Fragment.mitScope_code, functionInstruction, Fragment.functionHeader,
                  functionCode, measurePrologue, Fragment.anhaengen, Fragment.einzel,
                  Fragment.leer, List.nil_append]
                refine KeinGemessenKopf.append
                  (KeinGemessenKopf.vonBefehl _ 0 (by intro name ps res g m calls eff h; cases h))
                  (KeinGemessenKopf.append (braced_keinGemessenKopf body)
                    (KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h)))
              exact False.elim (free name ps res globals skip calls eff
                (List.mem_iff_getElem?.mpr ⟨d, localPC⟩))
          | some m =>
              let header := functionInstruction before fn params result (some m).isSome
                (functionCode result (some m) body) (declaredEffects effects)
              have layout : (decl (Decl.function fn ordinary params result valid (some m) body
                  distinct returns effects)).code =
                  [header] ++ (measurePrologue (some m)).code ++
                    ((bracedBlock body).code ++ [.rueckVoid]) := by
                simp only [decl, Fragment.mitScope, Fragment.mitGrenzen, header, functionInstruction,
                  functionCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc]
              rw [layout] at localPC
              have tailFree : KeinGemessenKopf
                  ((measurePrologue (some m)).code ++ ((bracedBlock body).code ++ [.rueckVoid])) := by
                refine KeinGemessenKopf.append ?_
                  (KeinGemessenKopf.append (braced_keinGemessenKopf body)
                    (KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h)))
                exact KeinGemessenKopf.append (expr_keinGemessenKopf 0 m.expression)
                  (KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h))
              have dZero : d = 0 := by
                by_contra nonzero
                have pos : 0 < d := Nat.pos_of_ne_zero nonzero
                have lookupTail : ((measurePrologue (some m)).code ++
                    ((bracedBlock body).code ++ [.rueckVoid]))[d - 1]? =
                    some (.definiere name ps res globals skip true calls eff) := by
                  rw [← List.getElem?_cons_zero (α := Befehl) (a := header)
                    (l := (measurePrologue (some m)).code ++
                      ((bracedBlock body).code ++ [.rueckVoid]))]
                  have hidx : d - 1 + 1 = d := by omega
                  rw [hidx]
                  simpa only [List.cons_append] using localPC
                exact tailFree name ps res globals skip calls eff
                  (List.mem_iff_getElem?.mpr ⟨d - 1, lookupTail⟩)
              subst d
              have headEq : header = .definiere name ps res globals skip true calls eff := by
                simpa only [List.getElem?_cons_zero] using localPC
              have fnEq : fn = name := by
                dsimp only [header, functionInstruction, Fragment.functionHeader] at headEq
                cases headEq
                rfl
              subst fn
              dsimp only [header, functionInstruction, Fragment.functionHeader] at headEq
              cases headEq
              refine ⟨⟨⟨_, _, body⟩, some m⟩, m, [], rfl, ?_, ?_, rfl⟩
              · simp only [findeKern, beq_self_eq_true, ite_true]
              · simp only [unitBody, decl, Fragment.mitScope, Fragment.mitGrenzen, header,
                  functionInstruction, functionCode, Fragment.anhaengen, Fragment.einzel,
                  List.append_assoc]
                rfl
        | constant name' ordinary written valid value staticValue fits =>
            have free : KeinGemessenKopf (decl (Decl.constant name' ordinary written valid value
                staticValue fits)).code := by
              simp only [decl]
              exact KeinGemessenKopf.append (expr_keinGemessenKopf 0 value)
                (KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h))
            exact False.elim (free name ps res globals skip calls eff
              (List.mem_iff_getElem?.mpr ⟨d, localPC⟩))
        | record exported name' fields valid distinct =>
            have free : KeinGemessenKopf (decl (Decl.record exported name' fields valid distinct)).code := by
              simp only [decl]
              exact KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h)
            exact False.elim (free name ps res globals skip calls eff
              (List.mem_iff_getElem?.mpr ⟨d, localPC⟩))
        | tagged exported name' firstCase tailCases valid distinct =>
            have free : KeinGemessenKopf (decl (Decl.tagged exported name' firstCase tailCases
                valid distinct)).code := by
              simp only [decl]
              exact KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h)
            exact False.elim (free name ps res globals skip calls eff
              (List.mem_iff_getElem?.mpr ⟨d, localPC⟩))
        | table item =>
            have free : KeinGemessenKopf (decl (Decl.table item)).code := by
              simp only [decl, tableInstruction]
              exact KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h)
            exact False.elim (free name ps res globals skip calls eff
              (List.mem_iff_getElem?.mpr ⟨d, localPC⟩))
        | effectGroup item =>
            have free : KeinGemessenKopf (decl (Decl.effectGroup item)).code := by
              simp only [decl]
              exact KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h)
            exact False.elim (free name ps res globals skip calls eff
              (List.mem_iff_getElem?.mpr ⟨d, localPC⟩))
        | environment name' abi row secret =>
            have free : KeinGemessenKopf (decl (Decl.environment name' abi row secret)).code := by
              simp only [decl]
              exact KeinGemessenKopf.single (fun _ _ _ _ _ _ _ _ h => by cases h)
            exact False.elim (free name ps res globals skip calls eff
              (List.mem_iff_getElem?.mpr ⟨d, localPC⟩))
        | asyncFunction args =>
            exact False.elim (asyncDeclaration_keinGemessenKopf args name ps res globals skip calls eff
              (List.mem_iff_getElem?.mpr ⟨d, localPC⟩))
      · have outside := Nat.le_of_not_gt inside
        rw [show (unitBody (UnitBody.step first rest)).code =
          (decl first).code ++ (unitBody rest).code by rfl] at at
        rw [List.getElem?_append_right outside] at at
        have nodupList : (alleFunktionen (UnitBody.step first rest)).Nodup :=
          (List.nodup_map_iff (fun a b h => Subtype.ext h)).mp nodup
        have nodupRest : (alleFunktionen rest).Nodup := by
          cases first with
          | function fn ordinary params result valid measure body distinct returns effects =>
              have nd : (fn :: alleFunktionen rest).Nodup := by
                simpa only [alleFunktionen] using nodupList
              exact nd.of_cons
          | _ => simpa only [alleFunktionen] using nodupList
        obtain ⟨kern, m, pre, post, found, declared, layout, position⟩ :=
          ih (pc := d - (decl first).code.length) at nodupRest
        have foundEq : findeKern (UnitBody.step first rest) name = findeKern rest name := by
          cases first with
          | function fn ordinary params result valid measure body distinct returns effects =>
              rw [findeKern]
              split
              · rename_i eqn
                exfalso
                have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp eqn)
                have memRest : name ∈ alleFunktionen rest := findeKern_mem_imUnitBody rest found
                have memList : name.val ∈ ((alleFunktionen (UnitBody.step first rest)).map Subtype.val) := by
                  simp only [alleFunktionen, List.map_cons]
                  exact Or.inr (Or.inl (by simp only [fnEq]; exact memRest))
                exact (List.nodup_cons.mp nodupList).2 memList
              · rfl
          | _ => rfl
        refine ⟨kern, m, (decl first).code ++ pre, post, ?_, declared, ?_, ?_⟩
        · rw [foundEq]
          exact found
        · simp only [unitBody, Fragment.anhaengen, layout, List.append_assoc]
        · have dEq : d = (decl first).code.length + (d - (decl first).code.length) := by omega
          rw [dEq, position]
          simp only [List.length_append]

/-- A measured definition header in the installed program is the head of a
    declared function; the next address starts its measure prologue. -/
theorem programm_definiere_gemessen_herkunft {u : Ast.Unit} {d : Nat}
    {name ps res globals skip calls eff}
    (at : (programm u).code[d]? =
      some (.definiere name ps res globals skip true calls eff))
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup) :
    ∃ (kern : FunktionsKern) (m : Measure kern.koerper.1) (pre post : List Befehl),
      findeKern u.2 name = some kern ∧ kern.mass = some m ∧
      (programm u).code =
        (pre ++ [.definiere name ps res globals skip true calls eff]) ++
          (measurePrologue (some m)).code ++ post ∧ d = pre.length := by
  have progEq : (programm u).code = (unitBody u.2).code ++ [.starte mainName, .ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel]
    rw [List.append_assoc]
    rfl
  rw [progEq] at at
  have within : d < (unitBody u.2).code.length := by
    by_contra notWithin
    have bound := (List.getElem?_eq_some_iff.mp at).1
    simp only [List.length_append, List.length_cons, List.length_nil] at bound
    by_cases hEq : d = (unitBody u.2).code.length
    · subst d
      rw [List.getElem?_append_right (Nat.le_refl _)] at at
      cases at
    · have : d = (unitBody u.2).code.length + 1 := by omega
      subst d
      rw [List.getElem?_append_right (by omega)] at at
      cases at
  rw [List.getElem?_append_left within] at at
  obtain ⟨kern, m, pre, post, found, declared, layout, position⟩ :=
    unitBody_gemessenDefiniere u.2 at nodup
  refine ⟨kern, m, pre, post ++ [.starte mainName, .ende], found, declared, ?_, position⟩
  rw [progEq, layout]
  simp only [List.append_assoc]

end Gabbro.Core.Beobachtung
