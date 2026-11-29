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


private theorem findeKern_mem (source : UnitBody before after) {name : Identifier}
    {kern : FunktionsKern} (found : findeKern source name = some kern) :
    name ∈ alleFunktionen source := by
  induction source with
  | done => cases found
  | step first rest ih =>
    cases first with
    | function fn ordinary params result valid measure body distinct returns effects =>
      rw [findeKern] at found
      split at found
      · rename_i eqn
        have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp eqn)
        simpa only [alleFunktionen, fnEq] using (List.mem_cons_self : fn ∈ fn :: alleFunktionen rest)
      · exact List.mem_cons_of_mem fn (ih found)
    | constant name ordinary written valid value staticValue fits =>
      simpa only [alleFunktionen] using ih found
    | record exported name fields valid distinct =>
      simpa only [alleFunktionen] using ih found
    | tagged exported name firstCase tailCases valid distinct =>
      simpa only [alleFunktionen] using ih found
    | table item => simpa only [alleFunktionen] using ih found
    | effectGroup item => simpa only [alleFunktionen] using ih found
    | environment name abi row secret => simpa only [alleFunktionen] using ih found
    | asyncFunction args => simpa only [alleFunktionen] using ih found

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
      cases hfirst : first with
      | function name ordinary params result valid measure body distinct returns effects =>
        rw [hfirst] at profile
        simp only [unitBodyRestProfil] at profile
        obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
        obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
        cases same
        simp only [declRestProfil] at leftProfile
        obtain ⟨functionRows, functionProfile, same⟩ := Option.bind_eq_some_iff.mp leftProfile
        cases same
        rw [hfirst] at localPC
        cases measure with
        | none =>
          let code := functionCode result (none : Option (Measure (functionScope before params))) body
          let header := functionInstruction before name params result
              ((none : Option (Measure (functionScope before params))).isSome) code (declaredEffects effects)
          have layout : (decl (.function name ordinary params result valid none body distinct returns effects)).code =
              [header] ++ ((bracedBlock body).code ++ [.rueckVoid]) := by
            rfl
          rw [layout] at localPC
          have headFree : OhneMass [header] := OhneMass.single (fun sl h => by
            dsimp only [header, functionInstruction] at h
            cases h)
          have free := OhneMass.append headFree (OhneMass.append (braced_ohneMass body)
            (OhneMass.single (b := .rueckVoid) (fun (sl : Nat) h => by cases h)))
          exact False.elim (OhneMass.not_at free localPC)
        | some m =>
          let code := functionCode result (some m) body
          let header := functionInstruction before name params result (some m).isSome code (declaredEffects effects)
          let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
          have layout : (decl (.function name ordinary params result valid (some m) body distinct returns effects)).code =
              [header] ++ (measurePrologue (some m)).code ++ ((bracedBlock body).code ++ [.rueckVoid]) := by
            simp only [decl, Fragment.mitScope, Fragment.mitGrenzen, code, header, functionCode,
              Fragment.anhaengen, Fragment.einzel, List.append_assoc]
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
                rw [hfirst]
                simp only [findeKern, beq_self_eq_true, ite_true]
              rw [hfirst] at found
              refine ⟨name, ⟨⟨_, _, body⟩, some m⟩, m, [header], (unitBody rest).code,
                [some ⟨none, continuation.zahle 1⟩], right, functionRows, found, rfl, ?_, rfl,
                rfl, ?_, position, rfl⟩
              · simp only [unitBody, decl, Fragment.mitScope, Fragment.mitGrenzen, code, header,
                  functionCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc]
              · simpa only [List.length_singleton, Nat.zero_add] using functionProfile
          · rw [List.getElem?_append_right (Nat.le_of_not_gt prologInside)] at localPC
            have restFree : OhneMass ((bracedBlock body).code ++ [.rueckVoid]) :=
              OhneMass.append (braced_ohneMass body) (OhneMass.single (fun (sl : Nat) h => by cases h))
            exact False.elim (OhneMass.not_at restFree localPC)
      | constant name ordinary written valid value staticValue fits =>
        rw [hfirst] at localPC
        have free : OhneMass (decl (Decl.constant name ordinary written valid value staticValue fits)).code := by
          simp only [decl]
          exact OhneMass.append (expr_ohneMass 0 value) (OhneMass.single (fun _ h => by cases h))
        exact False.elim (OhneMass.not_at free localPC)
      | record exported name fields valid distinct =>
        rw [hfirst] at localPC
        have free : OhneMass (decl (Decl.record exported name fields valid distinct)).code := by
          simp only [decl]
          exact OhneMass.single (fun _ h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | tagged exported name firstCase tailCases valid distinct =>
        rw [hfirst] at localPC
        have free : OhneMass (decl (Decl.tagged exported name firstCase tailCases valid distinct)).code := by
          simp only [decl]
          exact OhneMass.single (fun _ h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | table item =>
        rw [hfirst] at localPC
        have free : OhneMass (decl (Decl.table item)).code := by
          simp only [decl]
          exact OhneMass.single (fun _ h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | effectGroup item =>
        rw [hfirst] at localPC
        have free : OhneMass (decl (Decl.effectGroup item)).code := by
          simp only [decl]
          exact OhneMass.single (fun _ h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | environment name abi row secret =>
        have free : OhneMass (decl first).code := by
          rw [hfirst]; simp only [decl]
          exact OhneMass.single (fun _ h => by cases h)
        exact False.elim (OhneMass.not_at free localPC)
      | asyncFunction args =>
        rw [hfirst] at localPC
        have free := asyncDeclaration_ohneMass args
        exact False.elim (OhneMass.not_at free localPC)
    · have outside := Nat.le_of_not_gt inside
      rw [show (unitBody (.step first rest)).code = (decl first).code ++ (unitBody rest).code by rfl] at atPC
      rw [List.getElem?_append_right outside] at atPC
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have leftLength := declRestProfil_laenge inner (start + 0) _ first left leftProfile
      have nodupList : (alleFunktionen (.step first rest)).Nodup :=
        (List.nodup_map_iff (fun a b h => Subtype.ext h)).mp nodup
      have nodupRest : (alleFunktionen rest).Nodup := by
        cases first with
        | function fn ordinary params result valid measure body distinct returns effects =>
          have nd : (fn :: alleFunktionen rest).Nodup := by
            simpa only [alleFunktionen] using nodupList
          exact nd.of_cons
        | constant name ordinary written valid value staticValue fits =>
          simpa only [alleFunktionen] using nodupList
        | record exported name fields valid distinct =>
          simpa only [alleFunktionen] using nodupList
        | tagged exported name firstCase tailCases valid distinct =>
          simpa only [alleFunktionen] using nodupList
        | table item => simpa only [alleFunktionen] using nodupList
        | effectGroup item => simpa only [alleFunktionen] using nodupList
        | environment name abi row secret => simpa only [alleFunktionen] using nodupList
        | asyncFunction args => simpa only [alleFunktionen] using nodupList
      obtain ⟨name, kern, m, pre, post, preRows, postRows, functionRows, found,
        declared, codeRest, rowsRest, lengthRest, funRest, positionRest, zero⟩ :=
        ih (pc := pc - (decl first).code.length) (slot := slot)
          (start := start + left.length) (rows := right)
          (by simpa only [leftLength] using atPC)
          ((List.nodup_map_iff (fun a b h => Subtype.ext h)).mpr nodupRest) rightProfile
      subst slot
      have fkEq : findeKern (.step first rest) name = findeKern rest name := by
        cases first with
        | function fn ordinary params result valid measure body distinct returns effects =>
          rw [findeKern]
          split
          · rename_i eqn
            have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp eqn)
            have memRest : name ∈ alleFunktionen rest := findeKern_mem rest found
            have memFnRest : fn ∈ alleFunktionen rest := by
              simpa only [fnEq] using memRest
            have nd : (fn :: alleFunktionen rest).Nodup := by
              simpa only [alleFunktionen] using nodupList
            exact False.elim (nd.notMem memFnRest)
          · rfl
        | constant name ordinary written valid value staticValue fits => rfl
        | record exported name fields valid distinct => rfl
        | tagged exported name firstCase tailCases valid distinct => rfl
        | table item => rfl
        | effectGroup item => rfl
        | environment name abi row secret => rfl
        | asyncFunction args => rfl
      refine ⟨name, kern, m, (decl first).code ++ pre, post, left ++ preRows, postRows,
        functionRows, ?_⟩
      refine ⟨?_, declared, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [fkEq]
        exact found
      · simp only [unitBody, Fragment.anhaengen, codeRest, List.append_assoc]
      · simp only [rowsRest, List.append_assoc]
      · simp only [List.length_append, leftLength, lengthRest]
      · simpa only [List.length_append, leftLength, Nat.add_assoc] using funRest
      · have pcEq : pc = (decl first).code.length + (pc - (decl first).code.length) := by omega
        rw [pcEq, positionRest]
        simp only [List.length_append, leftLength, Nat.add_assoc]


/-- At a reached measure check of a positive-depth frame, the current row
    pays for the successor row at the same depth. -/
theorem kostenRestAmOrt_massAbfall {u : Ast.Unit} {depth pc slot : Nat}
    {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) (positive : 0 < depth)
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup)
    (head : (programm u).code[pc]? = some (.pruefeMass slot))
    (counts : Nat → Option Nat) :
    ∃ (name : Identifier) (currentValue nextValue : Nat),
      kostenRestAmOrt u depth pc (some name) counts = some currentValue ∧
      kostenRestAmOrt u depth (pc + 1) (some name) counts = some nextValue ∧
      nextValue + 1 ≤ currentValue := by
  obtain ⟨table, main, inner, declRows, htable, hmain, blank, hdecls, rowsEq⟩ :=
    unitRestProfil_zerlegung profile
  have innerSome : ∃ t, inner = some t := by
    cases inner with
    | none =>
      have depthZero : depth = 0 := blank rfl
      omega
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t, rfl⟩ := innerSome
  have headBody : (unitBody u.2).code[pc]? = some (.pruefeMass slot) := by
    have progEq : (programm u).code = (unitBody u.2).code ++ [.starte mainName, .ende] := by
      simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel]
      rw [List.append_assoc]
      rfl
    rw [progEq] at head
    by_cases within : pc < (unitBody u.2).code.length
    · rwa [List.getElem?_append_left within] at head
    · have pcBound : pc < (unitBody u.2).code.length + 2 := by
        have b := (List.getElem?_eq_some_iff.mp head).1
        simpa only [List.length_append, List.length_cons, List.length_nil] using b
      have pcEq : pc = (unitBody u.2).code.length ∨ pc = (unitBody u.2).code.length + 1 := by omega
      rcases pcEq with rfl | rfl
      · rw [List.getElem?_append_right (Nat.le_refl _)] at head
        simp at head
      · rw [List.getElem?_append_right (by omega)] at head
        simp at head
  obtain ⟨name, kern, m, pre, post, preRows, postRows, functionRows, found,
    declared, code, rowsEqDecl, preRowsLen, funProfile, position, zero⟩ :=
    massPC_profile (some t) (1 + main + 1) u.2 headBody nodup hdecls
  subst slot
  obtain ⟨row, nextRow, lastRow, firstRow, drop⟩ :=
    funktionRestProfil_abfallWert funProfile declared counts
  let prolog := (measurePrologue (some m)).code.length
  have prologEq : prolog = (expr 0 m.expression).code.length + 1 := by
    dsimp only [prolog]
    simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton]
  have positionPC : pc = pre.length + prolog - 1 := by omega
  have nextPC : pc + 1 = pre.length + prolog := by omega
  have declLen : declRows.length = (unitBody u.2).code.length :=
    (unitBodyRestProfil_band (some t) (depth := 0) (by intro h; cases h) 0 (1 + main + 1) u.2 declRows hdecls).laenge
  have pcInDecl : pc < declRows.length := by
    have hb := (List.getElem?_eq_some_iff.mp headBody).1
    omega
  have baseHere : pc = preRows.length + 1 + (prolog - 1) := by
    rw [preRowsLen]
    omega
  have rowsAt : rows[pc]? = some (some ⟨some name, row⟩) := by
    rw [rowsEq, List.getElem?_append_left pcInDecl]
    rw [rowsEqDecl, baseHere]
    have hl := (List.getElem?_eq_some_iff.mp lastRow).1
    have hmap : preRows.length + 1 + (prolog - 1) <
        (preRows ++ functionRows.map (Option.map (KostenRestOrt.mk (some name)))).length := by
      simp only [List.length_append, List.length_map]
      omega
    rw [List.getElem?_append_left hmap]
    have hmap2 : preRows.length + 1 + (prolog - 1) - preRows.length <
        (functionRows.map (Option.map (KostenRestOrt.mk (some name)))).length := by
      simp only [List.length_map]
      omega
    rw [List.getElem?_append_left hmap2]
    have idx : preRows.length + 1 + (prolog - 1) - preRows.length = prolog - 1 := by omega
    rw [idx, List.getElem?_map, lastRow]
    simp only [Option.map_some]
  have rowsAtNext : rows[pc + 1]? = some (some ⟨some name, nextRow⟩) := by
    have pcNextInDecl : pc + 1 < declRows.length := by
      have hb := (List.getElem?_eq_some_iff.mp headBody).1
      have hl := (List.getElem?_eq_some_iff.mp firstRow).1
      have codeEq := code
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] at codeEq
      omega
    rw [rowsEq, List.getElem?_append_left pcNextInDecl]
    rw [rowsEqDecl, nextPC]
    have baseNext : pre.length + prolog = preRows.length + 1 + prolog := by
      rw [preRowsLen]
    rw [baseNext]
    have hl := (List.getElem?_eq_some_iff.mp firstRow).1
    have hmap : preRows.length + 1 + prolog <
        (preRows ++ functionRows.map (Option.map (KostenRestOrt.mk (some name)))).length := by
      simp only [List.length_append, List.length_map]
      omega
    rw [List.getElem?_append_left hmap]
    have hmap2 : preRows.length + 1 + prolog - preRows.length <
        (functionRows.map (Option.map (KostenRestOrt.mk (some name)))).length := by
      simp only [List.length_map]
      omega
    rw [List.getElem?_append_left hmap2]
    have idx : preRows.length + 1 + prolog - preRows.length = prolog := by omega
    rw [idx, List.getElem?_map, firstRow]
    simp only [Option.map_some]
  refine ⟨name, row.wert counts, nextRow.wert counts, ?_, ?_, drop⟩
  · exact kostenRestAmOrt_ausZeile profile rowsAt rfl counts
  · exact kostenRestAmOrt_ausZeile profile rowsAtNext rfl counts

end Gabbro.Core.Beobachtung

