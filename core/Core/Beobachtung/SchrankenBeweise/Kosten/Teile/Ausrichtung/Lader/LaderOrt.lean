module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderCode

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The half-open instruction intervals the loader executes, with absolute
    offsets. A function declaration contributes only its header; its body
    belongs to the activation and is not a loader interval. -/
def LaderSpans : UnitBody before after → Nat → List (Nat × Nat)
  | .done, off => [(off, off + 1), (off + 1, off + 2)]
  | .step first rest, off =>
      [(off, off + (LaderDeclCode first).length)] ++
        LaderSpans rest (off + (decl first).code.length)

/-- A program counter lies in the loader band. -/
def LaderPcUnit (u : Ast.Unit) (pc : Nat) : Prop :=
  ∃ sp ∈ LaderSpans u.2 0, sp.1 ≤ pc ∧ pc < sp.2

theorem LaderDeclCode.laenge_le (tree : Decl before after) :
    (LaderDeclCode tree).length ≤ (decl tree).code.length := by
  cases tree <;> simp only [LaderDeclCode, List.length_take] <;> omega

private theorem laderDeclCode_lesen (tree : Decl before after) {i : Nat} {b : Befehl}
    (inside : i < (LaderDeclCode tree).length)
    (lookup : (decl tree).code[i]? = some b) : (LaderDeclCode tree)[i]? = some b := by
  cases tree with
  | function name ordinary parameters result valid measure body distinct returns effects _ =>
      simp only [LaderDeclCode]
      simp only [LaderDeclCode, List.length_take] at inside
      have insideOne : i < 1 := by omega
      rw [List.getElem?_take_of_lt insideOne]
      exact lookup
  | asyncFunction args =>
      simp only [LaderDeclCode]
      simp only [LaderDeclCode, List.length_take] at inside
      have insideOne : i < 1 := by omega
      rw [List.getElem?_take_of_lt insideOne]
      exact lookup
  | _ => simpa only [LaderDeclCode] using lookup

private theorem laderSpans_clean (tree : UnitBody before after) (off : Nat)
    (pre tail : List Befehl) (hlen : pre.length = off)
    (tailClean : KeinRueckenbefehl tail) :
    ∀ (pc : Nat) (b : Befehl), (pre ++ (unitBody tree).code ++ tail)[pc]? = some b →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      ∀ d, ¬ Rueckkantenbefehl d b := by
  induction tree generalizing off pre with
  | done =>
      intro pc b lookup here d edge
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      rcases here with ⟨sp, spMem, lo, hi⟩
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at spMem
      rcases spMem with rfl | rfl
      · have pcEq : pc = off := by omega
        subst pc
        have lookup' := lookup
        rw [← hlen] at lookup'
        have tailLookup : tail[0]? = some b := by
          simpa only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] using lookup'
        exact tailClean 0 b d tailLookup edge
      · have pcEq : pc = off + 1 := by omega
        subst pc
        have lookup' := lookup
        rw [← hlen] at lookup'
        rw [List.getElem?_append_right (by omega)] at lookup'
        have tailLookup : tail[1]? = some b := by
          simpa only [Nat.add_sub_cancel_left] using lookup'
        exact tailClean 1 b d tailLookup edge
  | @step before middle after first rest ih =>
      intro pc b lookup here d edge
      simp only [unitBody, Fragment.anhaengen] at lookup
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at here
      rcases here with ⟨sp, spMem, lo, hi⟩
      rcases spMem with spFirst | spRest
      · subst sp
        have bandLe : (LaderDeclCode first).length ≤ (decl first).code.length :=
          (LaderDeclCode.laenge_le first)
        have inside : pc < off + (decl first).code.length := by omega
        have iEq : pc - off < (LaderDeclCode first).length := by omega
        have declLookup : (decl first).code[pc - off]? = some b := by
          have lookup1 : ((pre ++ (decl first).code) ++ ((unitBody rest).code ++ tail))[pc]? = some b := by
            simpa only [List.append_assoc] using lookup
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          have hle : pre.length ≤ pc := by rw [hlen]; omega
          rw [List.getElem?_append_right hle] at lookup1
          rw [hlen] at lookup1
          exact lookup1
        have codeLookup := laderDeclCode_lesen first iEq declLookup
        exact (LaderDeclCode_keinRuecken first) (pc - off) b d codeLookup edge
      · have ihHere : ∃ sp ∈ LaderSpans rest (off + (decl first).code.length),
          sp.1 ≤ pc ∧ pc < sp.2 := ⟨sp, spRest, lo, hi⟩
        have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail)[pc]? = some b := by
          simpa only [List.append_assoc] using lookup
        exact ih (off + (decl first).code.length) (pre ++ (decl first).code) preLen
          pc b lookup' ihHere d edge

theorem laderPcUnit_keinRuecken (u : Ast.Unit) {pc : Nat} (here : LaderPcUnit u pc)
    {b : Befehl} (lookup : (programm u).code[pc]? = some b) :
    ∀ d, ¬ Rueckkantenbefehl d b := by
  have tailClean : KeinRueckenbefehl [Befehl.starte mainName, Befehl.ende] := by
    intro i instr d found edge
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst instr
        rcases edge with edge | ⟨_, edge⟩ <;> cases edge
    | succ i =>
        cases i with
        | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at found
            subst instr
            rcases edge with edge | ⟨_, edge⟩ <;> cases edge
        | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at found; cases found
  have codeEq : (programm u).code = (unitBody u.2).code ++ [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup
  exact laderSpans_clean u.2 0 [] [Befehl.starte mainName, Befehl.ende] rfl tailClean
    pc b lookup here

end Gabbro.Core.Beobachtung
