module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderSprung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderErhalt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem laderSpans_anfang_first (tree : UnitBody before after) (off : Nat) :
    ∃ sp ∈ LaderSpans tree off, sp.1 = off ∧ off < sp.2 := by
  cases tree with
  | done =>
      exact ⟨(off, off + 1), by simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false,
        true_or, or_true], rfl, Nat.lt_succ_self off⟩
  | step first rest =>
      exact ⟨(off, off + (LaderDeclCode first).length),
        by simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true], rfl,
        by have := LaderDeclCode.laenge_pos first; omega⟩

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

/-- Every loader position is either an instruction inside one declaration band,
    or the generated `starte` position, or the final `ende` position. -/
theorem LaderPcUnit.zerlegung (tree : UnitBody before after) (off : Nat)
    (pre tail : List Befehl) (hlen : pre.length = off) :
    ∀ (pc : Nat) (b : Befehl), (pre ++ (unitBody tree).code ++ tail)[pc]? = some b →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      (∃ (before' : Scope) (after' : Scope) (d : Decl before' after') (band i : Nat),
        i < (LaderDeclCode d).length ∧ pc = band + i ∧ (decl d).code[i]? = some b ∧
        (∃ sp ∈ LaderSpans tree off, sp.1 = band ∧ sp.2 = band + (LaderDeclCode d).length) ∧
        (∃ sp ∈ LaderSpans tree off, sp.1 = band + (decl d).code.length ∧
          band + (decl d).code.length < sp.2) ∧
        band + (decl d).code.length ≤ (unitBody tree).code.length + off) ∨
      pc = off + (unitBody tree).code.length ∨
      pc = off + (unitBody tree).code.length + 1 := by
  induction tree generalizing off pre with
  | done =>
      intro pc b lookup here
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at spMem
      rcases spMem with rfl | rfl
      · right; left; simp only [unitBody, Fragment.leer, List.length_nil]; omega
      · right; right; simp only [unitBody, Fragment.leer, List.length_nil]; omega
  | @step before middle after first rest ih =>
      intro pc b lookup here
      simp only [unitBody, Fragment.anhaengen] at lookup
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        left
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
        refine ⟨before, middle, first, off, pc - off, iEq,
          (Nat.add_sub_of_le (by omega : off ≤ pc)).symm, declLookup, ?_, ?_⟩
        · exact ⟨(off, off + (LaderDeclCode first).length),
            by simp only [LaderSpans, List.mem_append, List.mem_singleton, true_or, or_true], rfl, rfl⟩
        · refine ⟨?_, ?_⟩
          · obtain ⟨sp', sp'mem, sp'eq, sp'pos⟩ := laderSpans_anfang_first rest (off + (decl first).code.length)
            exact ⟨sp', by simp only [LaderSpans, List.mem_append]; exact Or.inr sp'mem, sp'eq, sp'pos⟩
          · simp only [unitBody, Fragment.anhaengen, List.length_append]
            omega
      · have ihHere : ∃ sp ∈ LaderSpans rest (off + (decl first).code.length),
            sp.1 ≤ pc ∧ pc < sp.2 := ⟨sp, spRest, spLo, spHi⟩
        have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++ tail)[pc]? = some b := by
          simpa only [List.append_assoc] using lookup
        rcases ih (off + (decl first).code.length) (pre ++ (decl first).code) preLen pc b lookup' ihHere with
          inside | starte | ende
        · rcases inside with ⟨bs, as, d, band, i, hi, hpc, hlookup, spInfo, nextInfo⟩
          refine Or.inl ⟨bs, as, d, band, i, hi, hpc, hlookup, ?_, ?_⟩
          · rcases spInfo with ⟨sp, spMem, sp1, sp2⟩
            exact ⟨sp, by simp only [LaderSpans, List.mem_append]; exact Or.inr spMem, sp1, sp2⟩
          · rcases nextInfo with ⟨restInfo, bandBound⟩
            rcases restInfo with ⟨sp, spMem, sp1, sp2⟩
            refine ⟨⟨sp, by simp only [LaderSpans, List.mem_append]; exact Or.inr spMem, sp1, sp2⟩, ?_⟩
            simp only [unitBody, Fragment.anhaengen, List.length_append]
            omega
        · right; left
          simp only [unitBody, Fragment.anhaengen, List.length_append] at starte ⊢
          omega
        · right; right
          simp only [unitBody, Fragment.anhaengen, List.length_append] at ende ⊢
          omega

/-- A definition header that the loader executes is the first instruction of a
    declaration, and its skip reaches the end of that declaration. -/
theorem LaderDeclCode.definiere_skip {before' after' : Scope} (d : Decl before' after')
    {i skip : Nat} {fname : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g m : Nat} {fl : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some (.definiere fname ps res g skip fl calls eff)) :
    i = 0 ∧ skip = (decl d).code.length := by
  let sc0 : Scope := before'
  let sc1 : Scope := after'
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
      have hlen1 : (LaderDeclCode
          (Decl.function fn ordinary parameters result valid measure body distinct returns effects vertrag
            : Decl sc0 sc1)).length = 1 := by
        simp only [LaderDeclCode, List.length_take]
        have hpos : 0 < (decl (Decl.function fn ordinary parameters result valid measure body
            distinct returns effects vertrag : Decl sc0 sc1)).code.length := by
          simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
            List.length_cons, List.length_append, List.length_singleton, List.length_nil, Nat.zero_add]
          omega
        exact Nat.min_eq_left (by omega)
      have li : i < 1 := by simpa only [hlen1] using inside
      have i0 : i = 0 := by omega
      subst i
      have headLookup : (decl (Decl.function fn ordinary parameters result valid measure body
          distinct returns effects vertrag : Decl sc0 sc1)).code[0]? =
          some (functionInstruction sc0 fn parameters result measure.isSome
            (functionCode result measure body) (declaredEffects effects)) := by
        simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.cons_append, List.getElem?_cons_zero]
      have hEq := Option.some.inj (headLookup.symm.trans lookup)
      dsimp only [functionInstruction, Fragment.functionHeader] at hEq
      have hskipEq : skip = (functionCode result measure body).code.length + 1 := by
        have h := congrArg (fun z : Befehl => match z with
          | .definiere _ _ _ _ sk _ _ _ => sk
          | _ => 0) hEq
        simpa only using h.symm
      rw [hskipEq]
      constructor
      · rfl
      · simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.length_cons, List.length_append, List.length_singleton, List.length_nil, Nat.zero_add]
        omega
  | asyncFunction args =>
      have hlen1 : (LaderDeclCode (Decl.asyncFunction args : Decl sc0 sc1)).length = 1 := by
        simp only [LaderDeclCode, List.length_take]
        have hpos : 0 < (decl (Decl.asyncFunction args : Decl sc0 sc1)).code.length := by
          simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
            Fragment.einzel, List.length_cons, List.length_append, List.length_singleton,
            List.length_nil, Nat.zero_add]
          omega
        exact Nat.min_eq_left (by omega)
      have li : i < 1 := by simpa only [hlen1] using inside
      have i0 : i = 0 := by omega
      subst i
      have headLookup : (decl (Decl.asyncFunction args : Decl sc0 sc1)).code[0]? =
          some (asyncFunctionHeader args.1.name
            (args.1.parameters.map fun p => (Parameter.written p).type)
            (writtenResult args.1.result) sc0.length (declaredEffects args.1.effects)
            (asyncPollBody args.1.name
              (args.1.parameters.map fun p => (Parameter.written p).type)
              (functionCode args.1.result none args.1.body))) := by
        simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
          Fragment.einzel, List.cons_append, List.getElem?_cons_zero]
        rfl
      have hEq := Option.some.inj (headLookup.symm.trans lookup)
      dsimp only [asyncFunctionHeader, Fragment.functionHeader] at hEq
      have hskipEq : skip =
          (asyncPollBody args.1.name
            (args.1.parameters.map fun p => (Parameter.written p).type)
            (functionCode args.1.result none args.1.body)).code.length + 1 := by
        have h := congrArg (fun z : Befehl => match z with
          | .definiere _ _ _ _ sk _ _ _ => sk
          | _ => 0) hEq
        simpa only using h.symm
      rw [hskipEq]
      constructor
      · rfl
      · simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
          Fragment.einzel, List.length_cons, List.length_append, List.length_singleton, List.length_nil, Nat.zero_add]
        omega
  | constant cn ordinary written valid value static fits =>
      have hcode := expr_ausdruckscode 0 value
      by_cases within : i < (expr 0 value).code.length
      · have exprLookup : (expr 0 value).code[i]? = some (.definiere fname ps res g skip fl calls eff) := by
          simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
            List.getElem?_append_left within] using lookup
        exfalso
        exact (Ausdruckscode.keinDefiniere hcode i
          (.definiere fname ps res g skip fl calls eff) exprLookup fname ps res g skip fl calls eff) rfl
      · have declLen : (decl (Decl.constant cn ordinary written valid value static fits : Decl sc0 sc1)).code.length =
            (expr 0 value).code.length + 1 := by
          simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
            List.length_append, List.length_singleton]
        have insideL : i < (decl (Decl.constant cn ordinary written valid value static fits : Decl sc0 sc1)).code.length := by
          simpa only [LaderDeclCode] using inside
        have iEq : i = (expr 0 value).code.length := by omega
        subst i
        simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at lookup
        cases lookup
  | record exported cn fields valid distinct =>
      have hlen1 : (LaderDeclCode (Decl.record exported cn fields valid distinct : Decl sc0 sc1)).length = 1 := by
        simp only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
      have i0 : i = 0 := by omega
      subst i
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at lookup
      cases lookup
  | tagged exported cn first tail valid distinct =>
      have hlen1 : (LaderDeclCode (Decl.tagged exported cn first tail valid distinct : Decl sc0 sc1)).length = 1 := by
        simp only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
      have i0 : i = 0 := by omega
      subst i
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at lookup
      cases lookup
  | table item =>
      have hlen1 : (LaderDeclCode (Decl.table item : Decl sc0 sc1)).length = 1 := by
        simp only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction, List.length_singleton]
      have i0 : i = 0 := by omega
      subst i
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | effectGroup item =>
      have hlen1 : (LaderDeclCode (Decl.effectGroup item : Decl sc0 sc1)).length = 1 := by
        simp only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
      have i0 : i = 0 := by omega
      subst i
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at lookup
      cases lookup
  | environment cn abi row secret =>
      have hlen1 : (LaderDeclCode (Decl.environment cn abi row secret : Decl sc0 sc1)).length = 1 := by
        simp only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
      have i0 : i = 0 := by omega
      subst i
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at lookup
      cases lookup

end Gabbro.Core.Beobachtung
