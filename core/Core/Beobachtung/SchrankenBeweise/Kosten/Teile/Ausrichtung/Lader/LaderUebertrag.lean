module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderBand
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem laderSpans_anfang (tree : UnitBody before after) (off : Nat) :
    ∃ sp ∈ LaderSpans tree off, sp.1 = off ∧ off < sp.2 := by
  cases tree with
  | done =>
      exact ⟨(off, off + 1), by simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false,
        true_or, or_true], rfl, Nat.lt_succ_self off⟩
  | step first rest =>
      exact ⟨(off, off + (LaderDeclCode first).length),
        by simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true], rfl,
        by have := LaderDeclCode.laenge_pos first; omega⟩

private theorem laderSpans_grenze (tree : UnitBody before after) (off : Nat) :
    ∀ sp ∈ LaderSpans tree off, sp.2 ≤ off + (unitBody tree).code.length + 2 := by
  induction tree generalizing off with
  | done =>
      intro sp mem
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp only [unitBody, Fragment.leer, List.length_nil] <;> omega
  | step first rest ih =>
      intro sp mem
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at mem
      simp only [unitBody, Fragment.anhaengen, List.length_append]
      rcases mem with rfl | mem
      · have le := LaderDeclCode.laenge_le first
        omega
      · have h := ih (off + (decl first).code.length) sp mem
        omega

private theorem laderSpans_ende (tree : UnitBody before after) (off : Nat) :
    (∃ sp ∈ LaderSpans tree off, sp.1 = off + (unitBody tree).code.length ∧
      off + (unitBody tree).code.length < sp.2) ∧
    (∃ sp ∈ LaderSpans tree off, sp.1 = off + (unitBody tree).code.length + 1 ∧
      off + (unitBody tree).code.length + 1 < sp.2) := by
  induction tree generalizing off with
  | done =>
      constructor
      · refine ⟨(off, off + 1), ?_, rfl, ?_⟩
        · simp only [unitBody, Fragment.leer, List.length_nil,
            LaderSpans, List.mem_cons, List.not_mem_nil, or_false, true_or]
        · simp only [unitBody, Fragment.leer, List.length_nil]; omega
      · refine ⟨(off + 1, off + 2), ?_, rfl, ?_⟩
        · simp only [unitBody, Fragment.leer, List.length_nil,
            LaderSpans, List.mem_cons, List.not_mem_nil, or_false, or_true]
        · simp only [unitBody, Fragment.leer, List.length_nil]; omega
  | step first rest ih =>
      have h := ih (off + (decl first).code.length)
      constructor
      · rcases h.1 with ⟨sp, mem, lo, hi⟩
        refine ⟨sp, ?_, ?_, ?_⟩
        · simp only [LaderSpans, List.mem_append]; exact Or.inr mem
        · simp only [unitBody, Fragment.anhaengen, List.length_append] at lo ⊢
          omega
        · simp only [unitBody, Fragment.anhaengen, List.length_append] at hi ⊢
          omega
      · rcases h.2 with ⟨sp, mem, lo, hi⟩
        refine ⟨sp, ?_, ?_, ?_⟩
        · simp only [LaderSpans, List.mem_append]; exact Or.inr mem
        · simp only [unitBody, Fragment.anhaengen, List.length_append] at lo ⊢
          omega
        · simp only [unitBody, Fragment.anhaengen, List.length_append] at hi ⊢
          omega

private theorem laderPc_nachKopf (tree : UnitBody before after) (off : Nat)
    (pre : List Befehl) (hlen : pre.length = off) :
    ∀ (pc : Nat) (b : Befehl),
      (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? = some b →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      (∀ name ps res g skip m calls eff, b = .definiere name ps res g skip m calls eff →
        ∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc + skip ∧ pc + skip < sp.2) := by
  induction tree generalizing off pre with
  | done =>
      intro pc b lookup here
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at spMem
      rcases spMem with rfl | rfl
      · have pcEq : pc = off := by omega
        subst pc
        have lk : [Befehl.starte mainName, Befehl.ende][0]? = some b := by
          rw [List.getElem?_append_right
            (by simp only [unitBody, Fragment.leer, List.append_nil, hlen]; omega)] at lookup
          have hlenPre : (pre ++ (unitBody (UnitBody.done : UnitBody before before)).code).length = off := by
            simpa only [unitBody, Fragment.leer, List.append_nil] using hlen
          rw [hlenPre] at lookup
          simpa only [Nat.sub_self] using lookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lk
        intro name ps res g skip m calls eff hEq
        rw [← lk] at hEq
        cases hEq
      · have pcEq : pc = off + 1 := by omega
        subst pc
        have lk : [Befehl.starte mainName, Befehl.ende][1]? = some b := by
          rw [List.getElem?_append_right
            (by simp only [unitBody, Fragment.leer, List.append_nil, hlen]; omega)] at lookup
          have hlenPre : (pre ++ (unitBody (UnitBody.done : UnitBody before before)).code).length = off := by
            simpa only [unitBody, Fragment.leer, List.append_nil] using hlen
          rw [hlenPre] at lookup
          simpa only [Nat.add_sub_cancel_left] using lookup
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at lk
        intro name ps res g skip m calls eff hEq
        rw [← lk] at hEq
        cases hEq
  | @step before middle after first rest ih =>
      intro pc b lookup here
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [unitBody, Fragment.anhaengen] at lookup
      simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        intro name ps res g skip m calls eff hEq
        have iEq : pc - off < (LaderDeclCode first).length := by omega
        have declLookup : (decl first).code[pc - off]? = some b := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? = some b := by
            simpa only [List.append_assoc] using lookup
          have hle2 : pc < pre.length + (decl first).code.length := by
            have le := LaderDeclCode.laenge_le first
            rw [hlen]
            omega
          rw [List.getElem?_append_left (by simpa only [List.length_append] using hle2)] at lookup1
          have hle : pre.length ≤ pc := by rw [hlen]; omega
          rw [List.getElem?_append_right hle] at lookup1
          rw [hlen] at lookup1
          exact lookup1
        rw [hEq] at declLookup
        obtain ⟨i0, hskip⟩ := LaderDeclCode.definiere_skip first (i := pc - off) (skip := skip) iEq declLookup
        have pcEq : pc = off := by omega
        subst pc
        obtain ⟨sp', sp'mem, sp'eq, sp'pos⟩ := laderSpans_anfang rest (off + (decl first).code.length)
        refine ⟨sp', ?_, ?_, ?_⟩
        · simp only [LaderSpans, List.mem_append]; exact Or.inr sp'mem
        · rw [hskip]
          omega
        · rw [hskip]
          exact sp'pos
      · have ihHere : ∃ sp ∈ LaderSpans rest (off + (decl first).code.length),
            sp.1 ≤ pc ∧ pc < sp.2 := ⟨sp, spRest, spLo, spHi⟩
        have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? = some b := by
          simpa only [List.append_assoc] using lookup
        intro name ps res g skip m calls eff hEq
        obtain ⟨sp', mem', lo', hi'⟩ := ih (off + (decl first).code.length) (pre ++ (decl first).code)
          preLen pc b lookup' ihHere name ps res g skip m calls eff hEq
        exact ⟨sp', by simp only [LaderSpans, List.mem_append]; exact Or.inr mem', lo', hi'⟩

end Gabbro.Core.Beobachtung
