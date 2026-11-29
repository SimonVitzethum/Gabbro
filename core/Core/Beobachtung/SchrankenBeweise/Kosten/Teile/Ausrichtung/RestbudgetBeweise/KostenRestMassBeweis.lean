module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.MassPc
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Eintritt.MassEinrichtung
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenEinrichtung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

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


private theorem decl_nichtFunktion_ohneMass {before after : Scope} (d : Decl before after)
    (notFn : ¬ ∃ name ordinary params result valid measure body distinct returns effects,
      d = .function name ordinary params result valid measure body distinct returns effects) :
    OhneMass (decl d).code := by
  cases d <;> simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
    Fragment.leer, List.nil_append]
  · apply OhneMass.append
    · exact expr_ohneMass 0 _
    · exact OhneMass.single (fun _ h => by cases h)
  · exact OhneMass.single (fun _ h => by cases h)
  · exact OhneMass.single (fun _ h => by cases h)
  · exact OhneMass.single (fun _ h => by cases h)
  · exact OhneMass.single (fun _ h => by cases h)
  · exact OhneMass.single (fun _ h => by cases h)
  · exact asyncDeclaration_ohneMass _
  · exact False.elim (notFn ⟨_, _, _, _, _, _, _, _, _, rfl⟩)

/-- The profiled prefix before a measure prologue has the same length as the
    emitted code prefix, for the declaration that owns the reached check. -/
theorem massPC_profile
    (inner : Option KostenTabelle) (dispatch : Nat)
    (source : UnitBody before after) {pc slot : Nat}
    (atPC : (unitBody source).code[pc]? = some (.pruefeMass slot))
    (nodup : ((alleFunktionen source).map Subtype.val).Nodup)
    {start : Nat} {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner start dispatch source = some rows) :
    ∃ (name : Identifier) (kern : FunktionsKern) (m : Measure kern.koerper.1)
      (pre post : List Befehl) (preRows postRows : List (Option KostenRestOrt))
      (functionRows : List (Option KostenRestZeile)),
      findeKern source name = some kern ∧ kern.mass = some m ∧
      (unitBody source).code = pre ++ (measurePrologue (some m)).code ++
        (bracedBlock kern.koerper.2.2).code ++ [.rueckVoid] ++ post ∧
      rows = preRows ++ functionRows.map (Option.map (KostenRestOrt.mk (some name))) ++ postRows ∧
      preRows.length = pre.length ∧
      funktionRestProfil inner (start + pre.length) kern.mass kern.koerper.2.2 = some functionRows ∧
      pc = pre.length + (expr 0 m.expression).code.length ∧ slot = 0 := by
  induction source generalizing pc slot start rows with
  | done => cases atPC
  | @step before middle after first rest ih =>
    by_cases inside : pc < (decl first).code.length
    · have localPC : (decl first).code[pc]? = some (.pruefeMass slot) := by
        rw [show (unitBody (.step first rest)).code = (decl first).code ++ (unitBody rest).code by rfl] at atPC
        rwa [List.getElem?_append_left inside] at atPC
      cases first with
      | function name ordinary params result valid measure body distinct returns effects =>
        simp only [unitBodyRestProfil] at profile
        obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
        obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
        cases same
        simp only [declRestProfil] at leftProfile
        obtain ⟨functionRows, functionProfile, same⟩ := Option.bind_eq_some_iff.mp leftProfile
        cases same
        cases measure with
        | none =>
          let header := functionInstruction before name params result none.isSome
            (functionCode result none body) (declaredEffects effects)
          have headFree : OhneMass [header] := OhneMass.single (fun sl h => by
            dsimp only [header, functionInstruction] at h
            cases h)
          have layout : (decl (.function name ordinary params result valid none body distinct returns effects)).code =
              [header] ++ (bracedBlock body).code ++ [.rueckVoid] := by
            simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
              functionCode, measurePrologue, Fragment.leer, List.nil_append, List.append_assoc]
          rw [layout] at localPC
          have free := OhneMass.append headFree (OhneMass.append (braced_ohneMass body)
            (OhneMass.single (fun sl h => by cases h)))
          exact False.elim (OhneMass.not_at free localPC)
        | some m =>
          let header := functionInstruction before name params result (some m).isSome
            (functionCode result (some m) body) (declaredEffects effects)
          let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
          let prolog := (measurePrologue (some m)).code.length
          have layout : (decl (.function name ordinary params result valid (some m) body distinct returns effects)).code =
              [header] ++ (measurePrologue (some m)).code ++
                ((bracedBlock body).code ++ [.rueckVoid]) := by
            simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
              functionCode, List.append_assoc]
          rw [layout] at localPC
          by_cases prologInside : pc < ([header] ++ (measurePrologue (some m)).code).length
          · rw [List.getElem?_append_left prologInside] at localPC
            have splitCode : [header] ++ (measurePrologue (some m)).code =
                ([header] ++ (expr 0 m.expression).code) ++ [.pruefeMass 0] := by
              simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel, List.append_assoc]
            rw [splitCode] at localPC
            have free : OhneMass ([header] ++ (expr 0 m.expression).code) :=
              OhneMass.append (OhneMass.single (fun sl h => by
                dsimp only [header, functionInstruction] at h
                cases h)) (expr_ohneMass 0 m.expression)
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
              subst slot
              have found : findeKern (.step first rest) name =
                  some ⟨⟨_, _, body⟩, some m⟩ := by
                simp only [findeKern, beq_self_eq_true, ite_true]
              refine ⟨name, ⟨⟨_, _, body⟩, some m⟩, m, [header], (unitBody rest).code,
                [some ⟨none, continuation.zahle 1⟩], right, functionRows, found, rfl, ?_, rfl,
                rfl, ?_, position, rfl⟩
              · simp only [unitBody, layout, List.append_assoc]
              · simpa only [prolog, List.length_singleton, Nat.zero_add] using functionProfile
          · rw [List.getElem?_append_right (Nat.le_of_not_gt prologInside)] at localPC
            have restFree : OhneMass ((bracedBlock body).code ++ [.rueckVoid]) :=
              OhneMass.append (braced_ohneMass body) (OhneMass.single (fun sl h => by cases h))
            exact False.elim (OhneMass.not_at restFree localPC)
      | constant _ _ _ _ value _ _ =>
        simp only [unitBodyRestProfil] at profile
        obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
        obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
        cases same
        have free := OhneMass.append (expr_ohneMass 0 value) (OhneMass.single (fun sl h => by cases h))
        exact False.elim (OhneMass.not_at (by simpa only [decl] using free) localPC)
      | record _ _ fields _ _ =>
        have free : OhneMass (decl (Decl.record (before := before) (after := middle) _ _ fields _ _)).code := by
          simp only [decl]; exact OhneMass.single (fun sl h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | tagged _ _ firstCase tailCases _ _ =>
        have free : OhneMass (decl (Decl.tagged (before := before) (after := middle) _ _ firstCase tailCases _ _)).code := by
          simp only [decl]; exact OhneMass.single (fun sl h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | table item =>
        have free : OhneMass (decl (Decl.table item)).code := by
          simp only [decl]; exact OhneMass.single (fun sl h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | effectGroup item =>
        have free : OhneMass (decl (Decl.effectGroup item)).code := by
          simp only [decl]; exact OhneMass.single (fun sl h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | environment name abi row secret =>
        have free : OhneMass (decl (Decl.environment (before := before) (after := middle) name abi row secret)).code := by
          simp only [decl]; exact OhneMass.single (fun sl h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | asyncFunction args =>
        have free := asyncDeclaration_ohneMass args
        exact False.elim (OhneMass.not_at (by simpa only [decl] using free) localPC)
    · have outside := Nat.le_of_not_gt inside
      rw [show (unitBody (.step first rest)).code = (decl first).code ++ (unitBody rest).code by rfl] at atPC
      rw [List.getElem?_append_right outside] at atPC
      have restSlot : slot = 0 := by
        have nodupRest : ((alleFunktionen rest).map Subtype.val).Nodup := by
          simpa only [alleFunktionen, List.map_cons] using (List.Nodup.tail nodup)
        simp only [unitBodyRestProfil] at profile
        obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
        obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
        cases same
        have leftLength := declRestProfil_laenge inner (start + 0) _ first left leftProfile
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, zero⟩ :=
          ih (pc := pc - (decl first).code.length) (slot := slot)
            (start := start + left.length) (rows := right)
            (by simpa only [leftLength] using atPC) nodupRest rightProfile
        exact zero
      subst slot
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have leftLength := declRestProfil_laenge inner (start + 0) _ first left leftProfile
      have nodupRest : ((alleFunktionen rest).map Subtype.val).Nodup := by
        simpa only [alleFunktionen, List.map_cons] using (List.Nodup.tail nodup)
      obtain ⟨name, kern, m, pre, post, preRows, postRows, functionRows, found,
        declared, codeRest, rowsRest, lengthRest, funRest, positionRest, zeroRest⟩ :=
        ih (pc := pc - (decl first).code.length) (slot := 0)
          (start := start + left.length) (rows := right)
          (by simpa only [leftLength] using atPC) nodupRest rightProfile
      refine ⟨name, kern, m, (decl first).code ++ pre, post, left ++ preRows, postRows,
        functionRows, ?_, declared, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simpa only [findeKern] using (show findeKern rest name = some kern from found)
      · simp only [unitBody, Fragment.anhaengen, codeRest, List.append_assoc]
      · simp only [rowsRest, List.append_assoc]
      · simp only [List.length_append, leftLength, lengthRest]
      · simpa only [List.length_append, leftLength, Nat.add_assoc] using funRest
      · have pcEq : pc = (decl first).code.length + (pc - (decl first).code.length) := by omega
        rw [pcEq, positionRest]
        simp only [List.length_append, leftLength, Nat.add_assoc]

end Gabbro.Core.Beobachtung

