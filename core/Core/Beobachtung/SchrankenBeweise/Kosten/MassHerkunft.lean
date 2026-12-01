module

public import Core.Beobachtung.SchrankenBeweise.KostenSchaetzer
public import Core.Ast.Program.Control

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

private def OhneMass (code : List Befehl) : Prop :=
  ∀ slot, Befehl.pruefeMass slot ∉ code

private theorem OhneMass.nil : OhneMass [] :=
  fun _ h => List.not_mem_nil h

private theorem OhneMass.append (a : OhneMass left) (b : OhneMass right) :
    OhneMass (left ++ right) := by
  intro slot h
  exact (List.mem_append.mp h).elim (a slot) (b slot)

private theorem OhneMass.single (h : ∀ slot, Befehl.pruefeMass slot ≠ b) :
    OhneMass [b] := fun slot atHead => h slot (List.mem_singleton.mp atHead)

private theorem expr_ohneMass (slot : Nat) (e : Expr scope type) :
    OhneMass (expr slot e).code := by
  intro src present
  obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp present
  let r : Rahmen := { Rahmen.start [] with funktion := some mainName }
  have effect := ((expr_ausdruckscode slot e) i _ lookup).2 r
  have haltAt : (Befehl.pruefeMass src).auswerten r = r.halt (.abstieg mainName) := rfl
  rw [haltAt] at effect
  rcases effect with ⟨advances, _, _⟩ | stopped
  · exact (Nat.lt_irrefl r.pc) advances
  · have stopEq := congrArg Rahmen.stopp stopped
    cases stopEq

private theorem args_ohneMass (slot : Nat) (args : List (TypedExpr scope)) :
    OhneMass (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => exact .nil
  | cons arg args ih => exact .append (expr_ohneMass slot arg.2) (ih _)

private theorem option_ohneMass (slot : Nat) (value : OptionInitializer scope count) :
    OhneMass (optionCode slot value).code := by
  apply OhneMass.append
  · cases value
    · exact .nil
    · exact expr_ohneMass _ _
  · exact .single (fun _ h => by cases h)

private theorem access_ohneMass (a : Access before after) : OhneMass (accessCode a).code := by
  cases a <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    apply_rules [OhneMass.append, expr_ohneMass, OhneMass.single]
  all_goals
    intro slot same
    cases same

private theorem narrow_ohneMass (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) : OhneMass (narrowCode source lower upper failure).code := by
  change OhneMass ((narrowTest source.index lower upper (narrowFailureCode failure).code.length ++
    (narrowFailureCode failure).code) ++ [_])
  apply OhneMass.append (OhneMass.append ?_ ?_) (OhneMass.single (fun _ same => by cases same))
  · have signedFree (n : Int) (slot : Nat) : signedLiteral 1 n ≠ .pruefeMass slot := by
      cases n <;> intro same <;> cases same
    intro slot member
    exact narrowTest_all (fun b => .pruefeMass slot ≠ b)
      (fun same => by cases same) (fun h => signedFree lower slot h.symm) (fun h => signedFree upper slot h.symm)
      (fun same => by cases same) (fun same => by cases same) (fun same => by cases same)
      (fun same => by cases same) (fun same => by cases same) _ member rfl
  · cases failure with
    | void => exact OhneMass.single (fun _ same => by cases same)
    | value _ payload _ =>
      exact OhneMass.append (expr_ohneMass 0 payload) (OhneMass.single (fun _ same => by cases same))

private theorem braced_ohneMass (tree : BracedBlock result before) :
    OhneMass (bracedBlock tree).code := by
  refine @BracedBlock.rec result
    (fun _ _ t => OhneMass (stmt t).code)
    (fun _ _ t => OhneMass (block t).code)
    (fun _ t => OhneMass (bracedBlock t).code)
    (fun _ _ _ _ t => OhneMass (variantArms t).body.code)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?narrow ?_ ?_ ?_ ?_ ?_ ?_ ?_ before tree
  case narrow =>
    intros
    exact narrow_ohneMass _ _ _ _
  all_goals
    intros
    first
    | assumption
    | apply access_ohneMass
    | (simp only [Fragment.mitScope, Fragment.mitGrenzen, Fragment.mitScope_code, Fragment.mitGrenzen_code,
        stmt, block, bracedBlock, variantArms, callCode, callInstruction, whileInstruction,
        forInstruction, releaseFragment, MatchCode.prepend, Bool.false_eq_true, if_false, if_true, Fragment.anhaengen,
        Fragment.einzel]
       try split
       all_goals
         apply_rules [option_ohneMass, args_ohneMass, expr_ohneMass, OhneMass.nil, OhneMass.append,
           OhneMass.single]
       all_goals
         intro slot same
         cases same)

private theorem OhneMass.not_at {code : List Befehl} {pc slot : Nat} (free : OhneMass code)
    (atPC : code[pc]? = some (Befehl.pruefeMass slot)) :
    False :=
  free slot (List.mem_iff_getElem?.mpr ⟨pc, atPC⟩)

private theorem asyncDeclaration_ohneMass (args : Surface.AsyncFunctionArgs before) :
    OhneMass (decl (.asyncFunction args)).code := by
  simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, asyncPollBody, functionCode,
    measurePrologue, Fragment.anhaengen, Fragment.einzel, Fragment.leer, List.nil_append]
  refine .append (.single (fun _ same => by cases same)) (.append ?_
    (.append (braced_ohneMass args.1.body) (.single (fun _ same => by cases same))))
  intro slot member
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, List.mem_cons, List.not_mem_nil, or_false]
    at member
  rcases member with h | h | h | h | h | h | h | h <;> cases h

private theorem mass_imRumpf (source : UnitBody before after) {pc slot : Nat}
    (atPC : (unitBody source).code[pc]? = some (.pruefeMass slot)) :
    ∃ (name : Identifier) (kern : FunktionsKern) (m : Measure kern.koerper.1)
      (pre post : List Befehl),
      name ∈ alleFunktionen source ∧
      (((alleFunktionen source).map Subtype.val).Nodup → findeKern source name = some kern) ∧
      kern.mass = some m ∧
      (∃ earlier params result globals skip calls effects,
        pre = earlier ++ [.definiere name params result globals skip true calls effects]) ∧
      (∃ later, post = (bracedBlock kern.koerper.2.2).code ++ (.rueckVoid :: later)) ∧
      (unitBody source).code = pre ++ (measurePrologue (some m)).code ++ post ∧
      pc = pre.length + (expr 0 m.expression).code.length ∧ slot = 0 := by
  induction source generalizing pc with
  | done => cases atPC
  | @step before middle after first rest ih =>
    by_cases inside : pc < (decl first).code.length
    · have localPC : (decl first).code[pc]? = some (.pruefeMass slot) :=
        (List.getElem?_append_left inside).symm.trans atPC
      cases first with
      | function name ordinary params result valid measure body distinct returns effects vertrag =>
        let code := functionCode result measure body
        let header := functionInstruction before name params result measure.isSome code (declaredEffects effects)
        have headerFree : OhneMass [header] := by
          apply OhneMass.single
          intro slot same
          dsimp only [header, functionInstruction] at same
          cases same
        have restFree : OhneMass ((bracedBlock body).code ++ [.rueckVoid]) :=
          .append (braced_ohneMass body) (.single (fun _ same => by cases same))
        have layout : (decl (.function name ordinary params result valid measure body distinct returns effects vertrag)).code =
            [header] ++ (measurePrologue measure).code ++ ((bracedBlock body).code ++ [.rueckVoid]) := by
          simp only [Fragment.mitScope, Fragment.mitGrenzen, decl, code, header, functionCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc]
        rw [layout] at localPC
        by_cases prolog : pc < ([header] ++ (measurePrologue measure).code).length
        · rw [List.getElem?_append_left prolog] at localPC
          cases measure with
          | none => exact False.elim (OhneMass.not_at (.append headerFree .nil) localPC)
          | some m =>
            have splitCode : [header] ++ (measurePrologue (some m)).code =
                ([header] ++ (expr 0 m.expression).code) ++ [.pruefeMass 0] := by
              simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel, List.append_assoc]
            rw [splitCode] at localPC
            have free : OhneMass ([header] ++ (expr 0 m.expression).code) :=
              .append headerFree (expr_ohneMass 0 m.expression)
            by_cases earlier : pc < ([header] ++ (expr 0 m.expression).code).length
            · rw [List.getElem?_append_left earlier] at localPC
              exact False.elim (OhneMass.not_at free localPC)
            · have bound := (List.getElem?_eq_some_iff.mp localPC).1
              have position : pc = [header].length + (expr 0 m.expression).code.length := by
                simp only [List.length_append, List.length_singleton] at earlier bound ⊢
                omega
              have zeroSlot : slot = 0 := by
                rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at localPC
                have offset : pc - ([header] ++ (expr 0 m.expression).code).length = 0 := by
                  rw [List.length_append, position, Nat.sub_self]
                rw [offset, List.getElem?_cons_zero] at localPC
                cases localPC
                rfl
              refine ⟨name, ⟨⟨_, _, body⟩, some m⟩, m, [header],
                ((bracedBlock body).code ++ [.rueckVoid]) ++ (unitBody rest).code,
                List.mem_cons_self, ?_, rfl, ?_, ?_, ?_, position, zeroSlot⟩
              · intro _
                simp only [findeKern, beq_self_eq_true, ite_true]
              · exact ⟨[], _, _, _, _, _, _, rfl⟩
              · exact ⟨(unitBody rest).code, List.append_assoc _ _ _⟩
              · simp only [unitBody, Fragment.anhaengen, layout, List.append_assoc]
        · rw [List.getElem?_append_right (Nat.le_of_not_gt prolog)] at localPC
          exact False.elim (OhneMass.not_at restFree localPC)
      | constant _ _ _ _ value _ _ =>
        exact False.elim (OhneMass.not_at (atPC := localPC)
          (.append (expr_ohneMass 0 value) (.single (fun _ same => by cases same))))
      | asyncFunction args => exact False.elim (OhneMass.not_at (asyncDeclaration_ohneMass args) localPC)
      | record | tagged | table | effectGroup | environment =>
        exact False.elim (OhneMass.not_at (atPC := localPC) (.single (fun _ same => by cases same)))
    · have outside := Nat.le_of_not_gt inside
      change ((decl first).code ++ (unitBody rest).code)[pc]? = _ at atPC
      rw [List.getElem?_append_right outside] at atPC
      obtain ⟨name, kern, m, pre, post, mem, found, declared, header, tail, layout, position, zeroSlot⟩ :=
        ih atPC
      refine ⟨name, kern, m, (decl first).code ++ pre, post, ?_, ?_, declared, ?_, tail, ?_, ?_, zeroSlot⟩
      · cases first <;> first | exact List.mem_cons_of_mem _ mem | exact mem
      · intro unique
        cases first with
        | function fn ordinary params result valid measure body distinct returns effects _ =>
          have separated := List.nodup_cons.mp unique
          rw [findeKern]
          split
          · rename_i same
            have equal : fn.val = name.val := by simpa only [beq_iff_eq] using same
            exact False.elim (separated.1 (equal.symm ▸ List.mem_map_of_mem mem))
          · exact found separated.2
        | _ => exact found unique
      · obtain ⟨earlier, params, result, globals, skip, calls, effects, rfl⟩ := header
        exact ⟨(decl first).code ++ earlier, params, result, globals, skip, calls, effects,
          (List.append_assoc _ _ _).symm⟩
      · simp only [unitBody, Fragment.anhaengen, layout, List.append_assoc]
      · simp only [List.length_append]
        omega

/-- A measure head in the installed code occupies the final instruction of an
    actual source declaration's measure prologue. The address singles out the
    occurrence even if different declarations emit the same instruction. -/
theorem programm_pruefeMass_herkunft {u : Ast.Unit} {pc slot : Nat}
    (atPC : (programm u).code[pc]? = some (.pruefeMass slot)) :
    ∃ (name : Identifier) (kern : FunktionsKern) (m : Measure kern.koerper.1)
      (pre post : List Befehl),
      name ∈ alleFunktionen u.2 ∧
      (((alleFunktionen u.2).map Subtype.val).Nodup → findeKern u.2 name = some kern) ∧
      kern.mass = some m ∧
      (∃ earlier params result globals skip calls effects,
        pre = earlier ++ [.definiere name params result globals skip true calls effects]) ∧
      (∃ later, post = (bracedBlock kern.koerper.2.2).code ++ (.rueckVoid :: later)) ∧
      (programm u).code = pre ++ (measurePrologue (some m)).code ++ post ∧
      pc = pre.length + (expr 0 m.expression).code.length ∧ slot = 0 := by
  change (((unitBody u.2).code ++ [.starte mainName]) ++ [.ende])[pc]? = _ at atPC
  rw [List.append_assoc] at atPC
  by_cases within : pc < (unitBody u.2).code.length
  · rw [List.getElem?_append_left within] at atPC
    obtain ⟨name, kern, m, pre, post, mem, found, declared, header, ⟨later, tail⟩, layout, position, zeroSlot⟩ :=
      mass_imRumpf u.2 atPC
    refine ⟨name, kern, m, pre, post ++ [.starte mainName, .ende], mem, found, declared, header, ?_, ?_,
      position, zeroSlot⟩
    · exact ⟨later ++ [.starte mainName, .ende], by rw [tail, List.append_assoc, List.cons_append]⟩
    · simp only [Fragment.mitScope, Fragment.mitGrenzen, programm, Fragment.anhaengen, Fragment.einzel, layout, List.append_assoc,
        List.singleton_append]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at atPC
    have free : OhneMass ([.starte mainName] ++ [.ende]) :=
      .append (.single (fun _ h => by cases h)) (.single (fun _ h => by cases h))
    exact False.elim (OhneMass.not_at free atPC)

/-- A backward edge in the placed function body stays after the measure
    prologue. The relative bound is that of the actual elaborated body. -/
theorem measurePrologue_rueckkante {kern : FunktionsKern} {m : Measure kern.koerper.1}
    (pre suffix : List Befehl) {pc : Nat} {b : Befehl}
    (within : pc < (bracedBlock kern.koerper.2.2).code.length)
    (head : (pre ++ (measurePrologue (some m)).code ++
      ((bracedBlock kern.koerper.2.2).code ++ suffix))[((pre ++ (measurePrologue (some m)).code).length + pc)]? = some b) :
    (pre ++ (measurePrologue (some m)).code).length ≤
      (pre ++ (measurePrologue (some m)).code).length + pc - b.rueckweite := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left within] at head
  have back := braced_rueckkanten kern.koerper.2.2 pc b head
  omega

end Gabbro.Core.Beobachtung
