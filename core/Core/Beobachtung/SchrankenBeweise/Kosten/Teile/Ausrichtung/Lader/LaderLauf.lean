module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderOrt
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenLauf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A frame and all its saved continuations obey the loader-position rule. -/
def LaderLage (u : Ast.Unit) (r : Rahmen) : Prop :=
  (r.funktion = none → LaderPcUnit u r.pc) ∧
    ∀ k ∈ r.fortsetzungen, k.funktion = none → LaderPcUnit u k.pc

private theorem halt_nichtAktiv (r : Rahmen) (reason : Abschluss) : ¬ (r.halt reason).Aktiv := by
  rw [Rahmen.Aktiv]
  simp only [Rahmen.halt, Option.some.injEq, reduceCtorEq, false_and]
  intro h
  cases h

private theorem expr_code_nichtleer (slot : Nat) (tree : Expr scope type) :
    0 < (expr slot tree).code.length := by
  cases tree <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
    List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem decl_code_nichtleer (tree : Decl before after) : 0 < (decl tree).code.length := by
  cases tree with
  | constant name ordinary written valid value static fits =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      have := expr_code_nichtleer 0 value
      omega
  | _ => simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      asyncFunctionFragment, List.length_append, List.length_cons, List.length_nil] <;> omega

theorem LaderDeclCode.laenge_pos (tree : Decl before after) : 0 < (LaderDeclCode tree).length := by
  have hpos := decl_code_nichtleer tree
  cases tree with
  | function name ordinary parameters result valid measure body distinct returns effects vertrag =>
      simp only [LaderDeclCode, List.length_take]
      rw [Nat.min_eq_left (by omega : 1 ≤ (decl _).code.length)]
      omega
  | asyncFunction args =>
      simp only [LaderDeclCode, List.length_take]
      rw [Nat.min_eq_left (by omega : 1 ≤ (decl _).code.length)]
      omega
  | _ => simpa only [LaderDeclCode] using hpos

private theorem laderSpans_anfang (tree : UnitBody before after) (off : Nat) :
    ∃ sp ∈ LaderSpans tree off, sp.1 = off ∧ off < sp.2 := by
  cases tree with
  | done =>
      exact ⟨(off, off + 1), by simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false,
      true_or, or_true], rfl,
        by omega⟩
  | step first rest =>
      exact ⟨(off, off + (LaderDeclCode first).length),
        by simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true], rfl,
        by have := LaderDeclCode.laenge_pos first; omega⟩

/-- Whether an instruction is a definition header that skips a body. -/
def IstDefiniereKopf (b : Befehl) : Prop :=
  ∃ name ps res g skip m calls eff, b = .definiere name ps res g skip m calls eff

theorem IstDefiniereKopf.functionHeader (name : Identifier) (ps : List (Ty .value))
    (res : Option (Ty .value)) (g skip : Nat) (m : Bool) (calls : List Rufstelle)
    (eff : Option (List CarrierEffect)) :
    IstDefiniereKopf (.definiere name ps res g skip m calls eff) := by
  exact ⟨name, ps, res, g, skip, m, calls, eff, rfl⟩

/-- A declaration is straight-line, or its only loader instruction is a
    definition header at offset zero. -/
theorem LaderDeclCode.laenge_gleich_oder_kopf (tree : Decl before after) :
    (LaderDeclCode tree).length = (decl tree).code.length ∨
      ((LaderDeclCode tree).length = 1 ∧
        ∃ bkopf, (decl tree).code[0]? = some bkopf ∧ IstDefiniereKopf bkopf) := by
  cases tree with
  | function name ordinary parameters result valid measure body distinct returns effects vertrag =>
      let header := functionInstruction before name parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects)
      have firstHead : (decl (Decl.function name ordinary parameters result valid measure body
          distinct returns effects vertrag : Decl before before)).code[0]? = some header := by
        simp only [header, decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.cons_append, List.getElem?_cons_zero]
      have hnonempty : 0 < (decl (Decl.function name ordinary parameters result valid measure body
          distinct returns effects vertrag : Decl before before)).code.length := by
        cases hcode : (decl (Decl.function name ordinary parameters result valid measure body
          distinct returns effects vertrag : Decl before before)).code with
        | nil => rw [hcode] at firstHead; cases firstHead
        | cons => simp only [List.length_cons, Nat.succ_pos]
      refine Or.inr ⟨?_, header, firstHead, ?_⟩
      · simp only [LaderDeclCode, decl, Fragment.mitScope_code, List.length_take]
        exact Nat.min_eq_left hnonempty
      · dsimp only [header, functionInstruction, Fragment.functionHeader]
        exact IstDefiniereKopf.functionHeader _ _ _ _ _ _ _ _
  | asyncFunction args =>
      let header := asyncFunctionHeader args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
        (asyncPollBody args.1.name (args.1.parameters.map fun p => (Parameter.written p).type)
          (functionCode args.1.result none args.1.body))
      have firstHead : (decl (Decl.asyncFunction args : Decl before before)).code[0]? = some header := by
        simp only [header, decl, Fragment.mitScope_code, asyncFunctionFragment,
          Fragment.anhaengen, Fragment.einzel, List.cons_append,
          List.getElem?_cons_zero]
      have hnonempty : 0 < (decl (Decl.asyncFunction args : Decl before before)).code.length := by
        cases hcode : (decl (Decl.asyncFunction args : Decl before before)).code with
        | nil => rw [hcode] at firstHead; cases firstHead
        | cons => simp only [List.length_cons, Nat.succ_pos]
      refine Or.inr ⟨?_, header, firstHead, ?_⟩
      · simp only [LaderDeclCode, decl, Fragment.mitScope_code, List.length_take]
        exact Nat.min_eq_left hnonempty
      · dsimp only [header, asyncFunctionHeader, Fragment.functionHeader]
        exact IstDefiniereKopf.functionHeader _ _ _ _ _ _ _ _
  | _ => left; simp only [LaderDeclCode]

private theorem anErstemLesen {pre code follow tail : List Befehl} {off : Nat} {b : Befehl}
    (hlen : pre.length = off) (nonempty : 0 < code.length)
    (lookup : (pre ++ code ++ follow ++ tail)[off]? = some b) : code[0]? = some b := by
  have lookup' : (pre ++ (code ++ follow ++ tail))[off]? = some b := by
    simpa only [List.append_assoc] using lookup
  rw [List.getElem?_append_right (by rw [hlen])] at lookup'
  rw [hlen, Nat.sub_self] at lookup'
  have lookup'' : (code ++ (follow ++ tail))[0]? = some b := by
    simpa only [List.append_assoc] using lookup'
  rw [List.getElem?_append_left nonempty] at lookup''
  exact lookup''

private theorem laderPc_succ (tree : UnitBody before after) (off : Nat)
    (pre tail : List Befehl) (hlen : pre.length = off) (hlenTail : tail.length = 2) :
    ∀ (pc : Nat) (b : Befehl), (pre ++ (unitBody tree).code ++ tail)[pc]? = some b →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      (∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff) →
      pc + 1 < (pre ++ (unitBody tree).code ++ tail).length →
      ∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc + 1 ∧ pc + 1 < sp.2 := by
  induction tree generalizing off pre with
  | done =>
      intro pc b lookup here noDef within
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with ⟨sp, spMem, lo, hi⟩
      rcases spMem with rfl | rfl
      · have pcEq : pc = off := by omega
        subst pc
        exact ⟨(off + 1, off + 2),
          by simp only [LaderSpans, List.mem_cons, List.mem_singleton, true_or, or_true],
          by omega, by omega⟩
      · have pcEq : pc = off + 1 := by omega
        subst pc
        have lenEq : (pre ++ tail).length = off + 2 := by
          simp only [List.length_append, hlen, hlenTail]
        simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil, lenEq] at within
        omega
  | @step before middle after first rest ih =>
      intro pc b lookup here noDef within
      simp only [unitBody, Fragment.anhaengen] at lookup
      simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true] at here
      rcases here with ⟨sp, spMem, lo, hi⟩
      rcases spMem with spFirst | spRest
      · subst sp
        have lenEqOder := LaderDeclCode.laenge_gleich_oder_kopf first
        rcases lenEqOder with lenEq | ⟨lenEins, bkopf, firstHead, headIst⟩
        · by_cases same : pc + 1 < off + (LaderDeclCode first).length
          · refine ⟨(off, off + (LaderDeclCode first).length), ?_, ?_, ?_⟩
            · simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true]
            · omega
            · omega
          · obtain ⟨sp', sp'mem, sp'eq, sp'pos⟩ := laderSpans_anfang rest (off + (decl first).code.length)
            have pcSucc : pc + 1 = off + (decl first).code.length := by omega
            refine ⟨sp', ?_, ?_, ?_⟩
            · simpa only [LaderSpans, List.mem_append] using Or.inr sp'mem
            · omega
            · omega
        · have nonempty : 0 < (decl first).code.length :=
            (List.getElem?_eq_some_iff.mp firstHead).1
          have pcEq : pc = off := by omega
          subst pc
          have declLookup : (decl first).code[0]? = some b :=
            anErstemLesen hlen nonempty (by simpa only [List.append_assoc] using lookup)
          have bEq : b = bkopf := (Option.some.inj (firstHead.symm.trans declLookup)).symm
          rcases headIst with ⟨name, ps, res, g, skip, m, calls, eff, bHead⟩
          rw [bEq] at noDef
          exact (noDef name ps res g skip m calls eff bHead).elim
      · have ihHere : ∃ sp ∈ LaderSpans rest (off + (decl first).code.length),
          sp.1 ≤ pc ∧ pc < sp.2 := ⟨sp, spRest, lo, hi⟩
        have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail)[pc]? = some b := by
          simpa only [List.append_assoc] using lookup
        have within' : pc + 1 < ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail).length := by
          have eqLen : ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail).length =
              (pre ++ ((decl first).code ++ (unitBody rest).code) ++ tail).length := by
            simp only [List.length_append]
            omega
          rw [eqLen]
          simpa only [unitBody, Fragment.anhaengen] using within
        obtain ⟨sp', mem', lo', hi'⟩ := ih (off + (decl first).code.length) (pre ++ (decl first).code)
          preLen pc b lookup' ihHere noDef within'
        exact ⟨sp', by simpa only [LaderSpans, List.mem_append] using Or.inr mem', lo', hi'⟩

theorem laderPcUnit_succ (u : Ast.Unit) {pc : Nat} (here : LaderPcUnit u pc)
    {b : Befehl} (lookup : (programm u).code[pc]? = some b)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (within : pc + 1 < (programm u).code.length) : LaderPcUnit u (pc + 1) := by
  have codeEq : (programm u).code = (unitBody u.2).code ++ [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup within
  exact laderPc_succ u.2 0 [] [Befehl.starte mainName, Befehl.ende] rfl rfl
    pc b lookup here noDef within

end Gabbro.Core.Beobachtung
