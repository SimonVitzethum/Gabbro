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
        true_or, or_true], rfl, by omega⟩
  | step first rest =>
      exact ⟨(off, off + (LaderDeclCode first).length),
        by simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true], rfl,
        by have := LaderDeclCode.laenge_pos first; omega⟩

private theorem laderSpans_grenze (tree : UnitBody before after) (off : Nat) :
    ∀ sp ∈ LaderSpans tree off, sp.2 ≤ off + (unitBody tree).code.length := by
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
        · simpa only [unitBody, Fragment.anhaengen, List.length_append] using lo
        · simpa only [unitBody, Fragment.anhaengen, List.length_append] using hi
      · rcases h.2 with ⟨sp, mem, lo, hi⟩
        refine ⟨sp, ?_, ?_, ?_⟩
        · simp only [LaderSpans, List.mem_append]; exact Or.inr mem
        · simpa only [unitBody, Fragment.anhaengen, List.length_append] using lo
        · simpa only [unitBody, Fragment.anhaengen, List.length_append] using hi

private theorem laderPc_nachKopf (tree : UnitBody before after) (off : Nat)
    (pre tail : List Befehl) (hlen : pre.length = off) (hlenTail : tail.length = 2) :
    ∀ (pc : Nat) (b : Befehl), (pre ++ (unitBody tree).code ++ tail)[pc]? = some b →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      (∀ name ps res g skip m calls eff, b = .definiere name ps res g skip m calls eff →
        ∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc + skip ∧ pc + skip < sp.2) := by
  induction tree generalizing off pre with
  | done =>
      intro pc b lookup here hdef
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at spMem
      rcases spMem with rfl | rfl
      · have pcEq : pc = off := by omega
        subst pc
        simp only [List.getElem?_append_right (by rw [hlen]), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at lookup
        subst b
        intro name ps res g skip m calls eff hEq
        cases hEq
      · have pcEq : pc = off + 1 := by omega
        subst pc
        simp only [List.getElem?_append_right (by rw [hlen]; omega), Nat.add_sub_cancel_left,
          List.getElem?_cons_zero, Option.some.injEq] at lookup
        subst b
        intro name ps res g skip m calls eff hEq
        cases hEq
  | @step before middle after first rest ih =>
      intro pc b lookup here hdef
      simp only [unitBody, Fragment.anhaengen] at lookup
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        intro name ps res g skip m calls eff bEq
        have iEq : pc - off < (LaderDeclCode first).length := by omega
        have declLookup : (decl first).code[pc - off]? = some b := by
          have lookup1 : ((pre ++ (decl first).code) ++ ((unitBody rest).code ++ tail))[pc]? = some b := by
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
        rw [bEq] at declLookup
        obtain ⟨i0, hskip⟩ := LaderDeclCode.definiere_skip first iEq skip declLookup
        have pcEq : pc = off := by omega
        subst pc
        obtain ⟨sp', sp'mem, sp'eq, sp'pos⟩ := laderSpans_anfang rest (off + (decl first).code.length)
        refine ⟨sp', ?_, ?_, ?_⟩
        · simp only [LaderSpans, List.mem_append]; exact Or.inr sp'mem
        · omega
        · omega
      · have ihHere : ∃ sp ∈ LaderSpans rest (off + (decl first).code.length),
            sp.1 ≤ pc ∧ pc < sp.2 := ⟨sp, spRest, spLo, spHi⟩
        have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail)[pc]? = some b := by
          simpa only [List.append_assoc] using lookup
        intro name ps res g skip m calls eff bEq
        obtain ⟨sp', mem', lo', hi'⟩ := ih (off + (decl first).code.length) (pre ++ (decl first).code)
          preLen pc b lookup' ihHere name ps res g skip m calls eff bEq
        exact ⟨sp', by simp only [LaderSpans, List.mem_append]; exact Or.inr mem', lo', hi'⟩

end Gabbro.Core.Beobachtung
