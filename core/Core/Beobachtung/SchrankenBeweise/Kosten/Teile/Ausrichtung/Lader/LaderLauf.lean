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

private theorem laderSpans_anfang (tree : UnitBody before after) (off : Nat) :
    ∃ sp ∈ LaderSpans tree off, sp.1 = off := by
  cases tree with
  | done =>
      simp only [LaderSpans, List.mem_cons]
      exact ⟨(off, off + 1), Or.inl rfl, rfl⟩
  | step first rest =>
      simp only [LaderSpans, List.mem_append, List.mem_singleton]
      exact ⟨(off, off + (LaderDeclCode first).length), Or.inl rfl, rfl⟩

/-- Whether an instruction is a definition header that skips a body. -/
def IstDefiniereKopf (b : Befehl) : Prop :=
  ∃ name ps res g skip m calls eff, b = .definiere name ps res g skip m calls eff

/-- A declaration is straight-line, or its only loader instruction is a
    definition header at offset zero. -/
theorem LaderDeclCode.laenge_gleich_oder_kopf (tree : Decl before after) :
    (LaderDeclCode tree).length = (decl tree).code.length ∨
      ((LaderDeclCode tree).length = 1 ∧
        ∃ bkopf, (decl tree).code[0]? = some bkopf ∧ IstDefiniereKopf bkopf) := by
  cases tree with
  | function name ordinary parameters result valid measure body distinct returns effects =>
      right
      refine ⟨?_, ?_, ?_⟩
      · simp only [LaderDeclCode, decl, Fragment.mitScope_code, List.length_take]
        omega
      · refine ⟨(decl (Decl.function name ordinary parameters result valid measure body
          distinct returns effects : Decl before before)).code[0]?.getD Befehl.ende, ?_, ?_⟩
        · simp only [decl, Fragment.anhaengen, Fragment.einzel, List.getElem?_cons_zero]
        · simp only [IstDefiniereKopf, functionInstruction, Fragment.functionHeader]
          exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | asyncFunction args =>
      right
      refine ⟨?_, ?_, ?_⟩
      · simp only [LaderDeclCode, decl, Fragment.mitScope_code, List.length_take]
        omega
      · refine ⟨(decl (Decl.asyncFunction args : Decl before before)).code[0]?.getD Befehl.ende, ?_, ?_⟩
        · simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
            Fragment.einzel, List.getElem?_cons_zero]
        · simp only [IstDefiniereKopf, asyncFunctionHeader, Fragment.functionHeader]
          exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | _ => left; simp only [LaderDeclCode]

private theorem anErstemLesen {pre code follow tail : List Befehl} {off : Nat} {b : Befehl}
    (hlen : pre.length = off) (nonempty : 0 < code.length)
    (lookup : (pre ++ code ++ follow ++ tail)[off]? = some b) : code[0]? = some b := by
  have lookup' : (pre ++ (code ++ follow ++ tail))[off]? = some b := by
    simpa only [List.append_assoc] using lookup
  rw [List.getElem?_append_right (by rw [hlen])] at lookup'
  rw [hlen, Nat.sub_self] at lookup'
  rw [List.getElem?_append_left nonempty] at lookup'
  exact lookup'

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
        exact ⟨(off + 1, off + 2), by simp only [LaderSpans, List.mem_cons], by omega, by omega⟩
      · have pcEq : pc = off + 1 := by omega
        subst pc
        have lenEq : (pre ++ tail).length = off + 2 := by
          simp only [List.length_append, hlen, hlenTail]
        omega
  | @step before middle after first rest ih =>
      intro pc b lookup here noDef within
      simp only [unitBody, Fragment.anhaengen] at lookup
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at here
      rcases here with ⟨sp, spMem, lo, hi⟩
      rcases spMem with spFirst | spRest
      · subst sp
        have bandLe := LaderDeclCode.laenge_le first
        have lenEq : (decl first).code.length = (LaderDeclCode first).length ∨
            ((LaderDeclCode first).length = 1 ∧
              ∃ bkopf, (decl first).code[0]? = some bkopf ∧ IstDefiniereKopf bkopf) :=
          LaderDeclCode.laenge_gleich_oder_kopf first
        rcases lenEq with lenEq | ⟨lenEins, bkopf, firstHead, headIst⟩
        · by_cases same : pc + 1 < off + (LaderDeclCode first).length
          · exact ⟨(off, off + (LaderDeclCode first).length), by
              simp only [LaderSpans, List.mem_append, List.mem_singleton], by omega, by omega⟩
          · obtain ⟨sp', sp'mem, sp'eq⟩ := laderSpans_anfang rest (off + (decl first).code.length)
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
          have bEq : b = bkopf := Option.some.inj (firstHead.symm.trans declLookup)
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
          simpa only [List.length_append, preLen] using within
        obtain ⟨sp', mem', lo', hi'⟩ := ih (off + (decl first).code.length) (pre ++ (decl first).code)
          preLen hlenTail pc b lookup' ihHere noDef within'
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
