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


end Gabbro.Core.Beobachtung
