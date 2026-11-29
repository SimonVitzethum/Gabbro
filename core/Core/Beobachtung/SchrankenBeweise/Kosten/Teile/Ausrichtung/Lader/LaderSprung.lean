module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLauf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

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

/-- A forward move from a loader position that stays inside the containing band
    (or reaches its end) remains a loader position. -/
private theorem laderPc_bis (tree : UnitBody before after) (off : Nat)
    (pre tail : List Befehl) (hlen : pre.length = off) (hlenTail : tail.length = 2) :
    ∀ (pc ziel : Nat) (b : Befehl), (pre ++ (unitBody tree).code ++ tail)[pc]? = some b →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      (∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff) →
      pc ≤ ziel → ziel < (pre ++ (unitBody tree).code ++ tail).length →
      (∀ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2 → ziel ≤ sp.2) →
      ∃ sp ∈ LaderSpans tree off, sp.1 ≤ ziel ∧ ziel < sp.2 := by
  induction tree generalizing off pre with
  | done =>
      intro pc ziel b lookup here noDef lo hi bound
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup hi
      simp only [List.length_append, hlen, hlenTail] at hi
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at spMem
      rcases spMem with rfl | rfl
      · have pcEq : pc = off := by omega
        subst pc
        have zielLe : ziel ≤ off + 1 := bound (off, off + 1)
          (by simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false, true_or])
          ⟨by omega, by omega⟩
        by_cases atEnd : ziel = off + 1
        · subst ziel
          exact ⟨(off + 1, off + 2),
            by simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false, or_true], by omega, by omega⟩
        · exact ⟨(off, off + 1),
            by simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false, true_or], by omega, by omega⟩
      · have pcEq : pc = off + 1 := by omega
        subst pc
        have zielLe : ziel ≤ off + 2 := bound (off + 1, off + 2)
          (by simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false, or_true])
          ⟨by omega, by omega⟩
        have zielEq : ziel = off + 1 := by omega
        subst ziel
        exact ⟨(off + 1, off + 2),
          by simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false, or_true], by omega, by omega⟩
  | @step before middle after first rest ih =>
      intro pc ziel b lookup here noDef lo hi bound
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [unitBody, Fragment.anhaengen] at lookup
      simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        have lenEqOder := LaderDeclCode.laenge_gleich_oder_kopf first
        rcases lenEqOder with lenEq | ⟨lenEins, bkopf, firstHead, headIst⟩
        · have zielLe : ziel ≤ off + (LaderDeclCode first).length := bound
              (off, off + (LaderDeclCode first).length)
              (by simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true])
              ⟨spLo, spHi⟩
          by_cases same : ziel < off + (LaderDeclCode first).length
          · exact ⟨(off, off + (LaderDeclCode first).length),
              by simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true], by omega, by omega⟩
          · have zielEq : ziel = off + (LaderDeclCode first).length := by omega
            rw [lenEq] at zielEq
            obtain ⟨sp', sp'mem, sp'eq, sp'pos⟩ := laderSpans_anfang rest (off + (decl first).code.length)
            subst ziel
            exact ⟨sp', by simpa only [LaderSpans, List.mem_append] using Or.inr sp'mem, by omega, sp'pos⟩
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
      · have ihHere : ∃ sp ∈ LaderSpans rest (off + (decl first).code.length), sp.1 ≤ pc ∧ pc < sp.2 :=
          ⟨sp, spRest, spLo, spHi⟩
        have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail)[pc]? = some b := by
          simpa only [List.append_assoc] using lookup
        have within' : ziel < ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail).length := by
          have eqLen : ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail).length =
              (pre ++ ((decl first).code ++ (unitBody rest).code) ++ tail).length := by
            simp only [List.length_append]
            omega
          rw [eqLen]
          simpa only [unitBody, Fragment.anhaengen] using hi
        have bound' : ∀ sq ∈ LaderSpans rest (off + (decl first).code.length),
            sq.1 ≤ pc ∧ pc < sq.2 → ziel ≤ sq.2 := by
          intro sq sqMem sqHere
          apply bound sq
          · simp only [LaderSpans, List.mem_append]
            exact Or.inr sqMem
          · exact sqHere
        obtain ⟨sp', mem', lo', hiRest⟩ := ih (off + (decl first).code.length) (pre ++ (decl first).code)
          preLen pc ziel b lookup' ihHere noDef lo within' bound'
        exact ⟨sp', by simpa only [LaderSpans, List.mem_append] using Or.inr mem', lo', hiRest⟩

theorem LaderPcUnit.bis (u : Ast.Unit) {pc ziel : Nat} (here : LaderPcUnit u pc)
    {b : Befehl} (lookup : (programm u).code[pc]? = some b)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (lo : pc ≤ ziel) (hi : ziel < (programm u).code.length)
    (bound : ∀ sp ∈ LaderSpans u.2 0, sp.1 ≤ pc ∧ pc < sp.2 → ziel ≤ sp.2) :
    LaderPcUnit u ziel := by
  have codeEq : (programm u).code = (unitBody u.2).code ++ [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup hi
  exact laderPc_bis u.2 0 [] [Befehl.starte mainName, Befehl.ende] rfl rfl
    pc ziel b lookup here noDef lo hi bound

end Gabbro.Core.Beobachtung
