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

private theorem laderPc_succ (tree : UnitBody before after) (off : Nat)
    (pre tail : List Befehl) (hlen : pre.length = off) (hlenTail : tail.length = 2) :
    ∀ (pc : Nat) (b : Befehl), (pre ++ (unitBody tree).code ++ tail)[pc]? = some b →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      (∀ d, ¬ Rueckkantenbefehl d b) →
      (∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff) →
      pc + 1 < (pre ++ (unitBody tree).code ++ tail).length →
      ∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc + 1 ∧ pc + 1 < sp.2 := by
  induction tree generalizing off pre with
  | done =>
      intro pc b lookup here noBack noDef within
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with ⟨sp, spMem, lo, hi⟩
      rcases spMem with rfl | rfl
      · have pcEq : pc = off := by omega
        subst pc
        have lookup' := lookup
        rw [← hlen] at lookup'
        have bStart : b = .starte mainName := by
          simpa only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            Option.some.injEq] using lookup'
        subst b
        exact ⟨(off + 1, off + 2), by simp only [LaderSpans, List.mem_cons], by omega, by omega⟩
      · have pcEq : pc = off + 1 := by omega
        subst pc
        have lookup' := lookup
        rw [← hlen] at lookup'
        rw [List.getElem?_append_right (by simp only [List.length_nil, Nat.zero_add]; omega)] at lookup'
        have bEnd : b = .ende := by
          simpa only [Nat.add_sub_cancel_left, Option.some.injEq] using lookup'
        subst b
        have lenEq : (pre ++ tail).length = off + 2 := by
          simp only [List.length_append, hlen, hlenTail]
        omega
  | @step before middle after first rest ih =>
      intro pc b lookup here noBack noDef within
      simp only [unitBody, Fragment.anhaengen] at lookup
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at here
      rcases here with ⟨sp, spMem, lo, hi⟩
      rcases spMem with spFirst | spRest
      · subst sp
        have bandLe : (LaderDeclCode first).length ≤ (decl first).code.length :=
          LaderDeclCode.laenge_le first
        cases first with
        | function name ordinary parameters result valid measure body distinct returns effects =>
            have pcEq : pc = off := by omega
            subst pc
            have lookup' : ((pre ++ (decl (Decl.function name ordinary parameters result valid
                measure body distinct returns effects : Decl before before)).code) ++
                ((unitBody rest).code ++ tail))[off]? = some b := by
              simpa only [List.append_assoc] using lookup
            rw [List.getElem?_append_right (by rw [hlen])] at lookup'
            rw [List.getElem?_cons_zero] at lookup'
            have bHead : b = functionInstruction before name parameters result measure.isSome
                (functionCode result measure body) (declaredEffects effects) := by
              simpa only [Nat.sub_self, Option.some.injEq] using lookup'
            subst b
            exact (noDef _ _ _ _ _ _ _ rfl).elim
        | asyncFunction args =>
            have pcEq : pc = off := by omega
            subst pc
            have lookup' : ((pre ++ (decl (Decl.asyncFunction args : Decl before before)).code) ++
                ((unitBody rest).code ++ tail))[off]? = some b := by
              simpa only [List.append_assoc] using lookup
            rw [List.getElem?_append_right (by rw [hlen])] at lookup'
            rw [List.getElem?_cons_zero] at lookup'
            have bHead : b = asyncFunctionHeader args.1.name
                (args.1.parameters.map fun p => (Parameter.written p).type)
                (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
                (asyncPollBody args.1.name (args.1.parameters.map fun p => (Parameter.written p).type)
                  (functionCode args.1.result none args.1.body)) := by
              simpa only [Nat.sub_self, Option.some.injEq] using lookup'
            subst b
            exact (noDef _ _ _ _ _ _ _ rfl).elim
        | _ =>
            by_cases same : pc + 1 < off + (LaderDeclCode first).length
            · exact ⟨(off, off + (LaderDeclCode first).length), by
                simp only [LaderSpans, List.mem_append, List.mem_singleton], by omega, by omega⟩
            · obtain ⟨sp', sp'mem, sp'eq⟩ := laderSpans_anfang rest (off + (decl first).code.length)
              have lenEq : (decl first).code.length = (LaderDeclCode first).length := by
                cases first <;> simp only [LaderDeclCode] <;> rfl
              refine ⟨sp', ?_, ?_, ?_⟩
              · simpa only [LaderSpans, List.mem_append] using Or.inr sp'mem
              · omega
              · omega
      · have ihHere : ∃ sp ∈ LaderSpans rest (off + (decl first).code.length),
          sp.1 ≤ pc ∧ pc < sp.2 := ⟨sp, spRest, lo, hi⟩
        have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail)[pc]? = some b := by
          simpa only [List.append_assoc] using lookup
        have within' : pc + 1 < ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail).length := by
          simpa only [List.length_append, preLen] using within
        obtain ⟨sp', mem', lo', hi'⟩ := ih (off + (decl first).code.length) (pre ++ (decl first).code)
          preLen hlenTail pc b lookup' ihHere noBack noDef within'
        exact ⟨sp', by simpa only [LaderSpans, List.mem_append] using Or.inr mem', lo', hi'⟩

end Gabbro.Core.Beobachtung
