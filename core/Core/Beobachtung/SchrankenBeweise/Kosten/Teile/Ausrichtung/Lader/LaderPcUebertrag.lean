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


private theorem eintrittArgumente_pc (r : Rahmen) {types : List (Ty .value)} {entry : Rahmen}
    (h : r.eintrittArgumente types = some entry) : entry.pc = r.pc := by
  revert entry
  unfold Rahmen.eintrittArgumente
  split
  · intro entry h
    cases h
    rfl
  · split
    · intro entry h
      cases h
      rfl
    · intro entry h
      cases h

private theorem ruf_pc_oder_funktion (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).pc = r.pc ∨ (r.ruf name args bind).funktion = some name := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals repeat' first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | split

private theorem starte_auswerten (name : Identifier) (r : Rahmen) :
    ((Befehl.starte name).auswerten r).pc = r.pc ∨
      ((Befehl.starte name).auswerten r).funktion = some name := by
  simp only [Befehl.auswerten, Id.run, pure, Pure.pure, Monad.toApplicative]
  repeat' first
    | exact Or.inl rfl
    | split
  all_goals
    first
    | exact Or.inl rfl
    | apply Or.elim (ruf_pc_oder_funktion _ name _ _)
      · intro hp
        exact Or.inl (hp.trans (eintrittArgumente_pc r (by assumption)))
      · intro hf
        exact Or.inr hf


private theorem laderEinfach_pc {before after : Scope} (d : Decl before after)
    {i : Nat} {b : Befehl} (inside : i < (LaderDeclCode d).length)
    (len1 : (decl d).code.length = 1) (hlookup : (decl d).code[i]? = some b)
    (r : Rahmen) : (b.auswerten r).pc = r.pc + 1 := by
  have i0 : i = 0 := by
    have le := LaderDeclCode.laenge_le d
    omega
  subst i
  cases d with
  | record exported cn fields valid distinct =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at hlookup
      subst b
      simp only [Befehl.auswerten, Rahmen.installSchema]
  | tagged exported cn first tail valid distinct =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at hlookup
      subst b
      simp only [Befehl.auswerten, Rahmen.installSchema]
  | table item =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.getElem?_cons_zero, Option.some.injEq] at hlookup
      subst b
      simp only [Befehl.auswerten, Rahmen.installSchema]
  | effectGroup item =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at hlookup
      subst b
      simp only [Befehl.auswerten, Rahmen.installSchema]
  | environment cn abi row secret =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at hlookup
      subst b
      simp only [Befehl.auswerten]
  | constant cn ordinary written valid value static fits =>
      exfalso
      have hpos : 0 < (expr 0 value).code.length := by
        cases value <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil] <;> omega
      simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
        List.length_append, List.length_singleton] at len1
      omega
  | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
      exfalso
      have hpos : 0 < (functionCode result measure body).code.length := by
        simp only [functionCode, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.length_append, List.length_cons, List.length_nil]
        omega
      simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
        List.length_cons, List.length_append, List.length_singleton] at len1
      omega
  | asyncFunction args =>
      exfalso
      have hpos : 0 < (asyncPollBody args.1.name
          (args.1.parameters.map fun p => (Parameter.written p).type)
          (functionCode args.1.result none args.1.body)).code.length := by
        simp only [asyncPollBody, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil]
        omega
      simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
        Fragment.einzel, List.length_cons, List.length_append, List.length_singleton] at len1
      omega

/-- An active loader frame that evaluates a command hands back a loader frame
    unless the command names the activation. -/
theorem LaderPcUnit.ziel (u : Ast.Unit) {pc : Nat} (here : LaderPcUnit u pc)
    {b : Befehl} (lookup : (programm u).code[pc]? = some b) {r : Rahmen}
    (rpc : r.pc = pc) {out : Rahmen} (hout : out = b.auswerten r)
    (outfun : out.funktion = none) : LaderPcUnit u out.pc := by
  have codeEq : (programm u).code = (unitBody u.2).code ++ [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup
  have rp : r.pc = pc := rpc
  rcases LaderPcUnit.zerlegung u.2 0 [] [Befehl.starte mainName, Befehl.ende] rfl
      pc b lookup here with inside | startePos | endePos
  · rcases inside with ⟨bs, cs, d, band, i, hi, hpc, hlookup, spInfo, nextInfo, bandBound⟩
    let sc0 : Scope := bs
    let sc1 : Scope := cs
    rcases spInfo with ⟨sp, spMem, sp1, sp2⟩
    by_cases hdef : ∃ name ps res g skip m calls eff, b = .definiere name ps res g skip m calls eff
    · rcases hdef with ⟨name, ps, res, g, skip, m, calls, eff, bEq⟩
      rw [bEq] at hlookup
      obtain ⟨i0, hskip⟩ := LaderDeclCode.definiere_skip d (i := i) (skip := skip) (m := 0) hi hlookup
      have pcBand : pc = band := by omega
      subst pc
      have outEq : out.pc = band + (decl d).code.length := by
        rw [hout, bEq]
        simp only [Befehl.auswerten]
        rw [rp, pcBand, hskip]
      rcases nextInfo with ⟨sp', sp'mem, sp'eq, sp'pos⟩
      exact ⟨sp', sp'mem, by omega, by omega⟩
    · have codeLookup : (programm u).code[pc]? = some b := by
        simpa only [codeEq] using lookup
      have noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff := by
        intro name ps res g skip m calls eff eq
        exact hdef ⟨name, ps, res, g, skip, m, calls, eff, eq⟩
      cases d with
      | constant cn ordinary written valid value static fits =>
          have exprLen : (decl (Decl.constant cn ordinary written valid value static fits : Decl sc0 sc1)).code.length =
              (expr 0 value).code.length + 1 := by
            simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
              List.length_append, List.length_singleton]
          by_cases within : i < (expr 0 value).code.length
          · have exprLookup : (expr 0 value).code[i]? = some b := by
              simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
                List.getElem?_append_left within] using hlookup
            have step := (expr_ausdruckscode 0 value i b exprLookup)
            have noRueck := step.1
            rcases step.2 r with adv | halted
            · rcases adv with ⟨lt, upper, preserves⟩
              have upper' : out.pc ≤ pc + ((expr 0 value).code.length - i) := by
                rw [← hout] at upper
                rw [rp] at upper
                exact upper
              have outPc : out.pc = (b.auswerten r).pc := by rw [hout]
              have bandLe : band ≤ out.pc := by omega
              have bandHi : out.pc < band + (LaderDeclCode (Decl.constant cn ordinary written valid value static fits : Decl sc0 sc1)).length := by
                simp only [LaderDeclCode]
                rw [exprLen]
                omega
              exact ⟨sp, spMem, by rw [sp1]; exact bandLe, by simpa only [sp2] using bandHi⟩
            · have pcEq : out.pc = pc := by
                rw [hout, halted]
                exact rp
              exact ⟨sp, spMem, by omega, by omega⟩
          · have declLen' : (decl (Decl.constant cn ordinary written valid value static fits : Decl sc0 sc1)).code.length =
                (expr 0 value).code.length + 1 := exprLen
            have iEq : i = (expr 0 value).code.length := by
              have hiD : i < (decl (Decl.constant cn ordinary written valid value static fits : Decl sc0 sc1)).code.length := by
                simpa only [LaderDeclCode] using hi
              omega
            have lastLookup : (decl (Decl.constant cn ordinary written valid value static fits : Decl sc0 sc1)).code[
                (expr 0 value).code.length]? = some (.bindeWert 0 written.type true) := by
              simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero]
            have hlookup' : (decl (Decl.constant cn ordinary written valid value static fits : Decl sc0 sc1)).code[
                (expr 0 value).code.length]? = some b := by
              simpa only [iEq] using hlookup
            have bEq : b = .bindeWert 0 written.type true :=
              Option.some.inj (hlookup'.symm.trans lastLookup)
            subst b
            have outEq : out.pc = pc + 1 := by
              rw [hout]
              simp only [Befehl.auswerten, Rahmen.schreibe]
              rw [rp]
            have withinCode : pc + 1 < (programm u).code.length := by
              have hiPc : pc < band + (decl (Decl.constant cn ordinary written valid value static fits : Decl sc0 sc1)).code.length := by omega
              have hiCode : (unitBody u.2).code.length + 2 = (programm u).code.length := by
                simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
                  List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
              omega
            rw [outEq]
            exact laderPcUnit_succ u here codeLookup noDef withinCode
      | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
          have headEq : b = functionInstruction sc0 fn parameters result measure.isSome
              (functionCode result measure body) (declaredEffects effects) := by
            have hlen : (LaderDeclCode (Decl.function fn ordinary parameters result valid measure
                body distinct returns effects vertrag : Decl sc0 sc1)).length = 1 := by
              have hpos : 0 < (decl (Decl.function fn ordinary parameters result valid measure
                  body distinct returns effects vertrag : Decl sc0 sc1)).code.length := by
                simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
                  List.length_cons, List.length_append, List.length_singleton, List.length_nil,
                  Nat.zero_add]
                omega
              simp only [LaderDeclCode, List.length_take]
              exact Nat.min_eq_left (by omega)
            have i0 : i = 0 := by omega
            have firstLookup : (decl (Decl.function fn ordinary parameters result valid measure
                body distinct returns effects vertrag : Decl sc0 sc1)).code[0]? =
                some (functionInstruction sc0 fn parameters result measure.isSome
                  (functionCode result measure body) (declaredEffects effects)) := by
              simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
                List.cons_append, List.getElem?_cons_zero]
            subst i
            exact Option.some.inj (hlookup.symm.trans firstLookup)
          simp only [functionInstruction, Fragment.functionHeader] at headEq
          exfalso
          apply hdef
          rw [headEq]
          exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      | asyncFunction args =>
          have headEq : b = asyncFunctionHeader args.1.name
              (args.1.parameters.map fun p => (Parameter.written p).type)
              (writtenResult args.1.result) sc0.length (declaredEffects args.1.effects)
              (asyncPollBody args.1.name
                (args.1.parameters.map fun p => (Parameter.written p).type)
                (functionCode args.1.result none args.1.body)) := by
            have hlen : (LaderDeclCode (Decl.asyncFunction args : Decl sc0 sc1)).length = 1 := by
              have hpos : 0 < (decl (Decl.asyncFunction args : Decl sc0 sc1)).code.length := by
                simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
                  Fragment.einzel, List.length_cons, List.length_append, List.length_singleton,
                  List.length_nil, Nat.zero_add]
                omega
              simp only [LaderDeclCode, List.length_take]
              exact Nat.min_eq_left (by omega)
            have i0 : i = 0 := by omega
            have firstLookup : (decl (Decl.asyncFunction args : Decl sc0 sc1)).code[0]? =
                some (asyncFunctionHeader args.1.name
                  (args.1.parameters.map fun p => (Parameter.written p).type)
                  (writtenResult args.1.result) sc0.length (declaredEffects args.1.effects)
                  (asyncPollBody args.1.name
                    (args.1.parameters.map fun p => (Parameter.written p).type)
                    (functionCode args.1.result none args.1.body))) := by
              simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
                Fragment.einzel, List.cons_append, List.getElem?_cons_zero]
              rfl
            subst i
            exact Option.some.inj (hlookup.symm.trans firstLookup)
          simp only [asyncFunctionHeader, Fragment.functionHeader] at headEq
          exfalso
          apply hdef
          rw [headEq]
          exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      | record exported cn fields valid distinct =>
          have len1 : (decl (Decl.record exported cn fields valid distinct : Decl sc0 sc1)).code.length = 1 := by
            simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
          have outEq : out.pc = pc + 1 := by
            rw [hout, laderEinfach_pc (Decl.record exported cn fields valid distinct : Decl sc0 sc1) hi len1 hlookup r, rp, hpc]
          have hiOne : i < 1 := by
            simpa only [LaderDeclCode, len1] using hi
          have withinCode : pc + 1 < (programm u).code.length := by
            have hiPc : pc < band + (decl (Decl.record exported cn fields valid distinct : Decl sc0 sc1)).code.length := by omega
            have hiCode : (unitBody u.2).code.length + 2 = (programm u).code.length := by
              simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
                List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega
          have targetHere : LaderPcUnit u (pc + 1) :=
            laderPcUnit_succ u here codeLookup noDef withinCode
          rw [outEq]
          exact targetHere
      | tagged exported cn first tail valid distinct =>
          have len1 : (decl (Decl.tagged exported cn first tail valid distinct : Decl sc0 sc1)).code.length = 1 := by
            simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
          have outEq : out.pc = pc + 1 := by
            rw [hout, laderEinfach_pc (Decl.tagged exported cn first tail valid distinct : Decl sc0 sc1) hi len1 hlookup r, rp, hpc]
          have hiOne : i < 1 := by
            simpa only [LaderDeclCode, len1] using hi
          have withinCode : pc + 1 < (programm u).code.length := by
            have hiPc : pc < band + (decl (Decl.tagged exported cn first tail valid distinct : Decl sc0 sc1)).code.length := by omega
            have hiCode : (unitBody u.2).code.length + 2 = (programm u).code.length := by
              simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
                List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega
          have targetHere : LaderPcUnit u (pc + 1) :=
            laderPcUnit_succ u here codeLookup noDef withinCode
          rw [outEq]
          exact targetHere
      | table item =>
          have len1 : (decl (Decl.table item : Decl sc0 sc1)).code.length = 1 := by
            simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction, List.length_singleton]
          have outEq : out.pc = pc + 1 := by
            rw [hout, laderEinfach_pc (Decl.table item : Decl sc0 sc1) hi len1 hlookup r, rp, hpc]
          have hiOne : i < 1 := by
            simpa only [LaderDeclCode, len1] using hi
          have withinCode : pc + 1 < (programm u).code.length := by
            have hiPc : pc < band + (decl (Decl.table item : Decl sc0 sc1)).code.length := by omega
            have hiCode : (unitBody u.2).code.length + 2 = (programm u).code.length := by
              simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
                List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega
          have targetHere : LaderPcUnit u (pc + 1) :=
            laderPcUnit_succ u here codeLookup noDef withinCode
          rw [outEq]
          exact targetHere
      | effectGroup item =>
          have len1 : (decl (Decl.effectGroup item : Decl sc0 sc1)).code.length = 1 := by
            simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
          have outEq : out.pc = pc + 1 := by
            rw [hout, laderEinfach_pc (Decl.effectGroup item : Decl sc0 sc1) hi len1 hlookup r, rp, hpc]
          have hiOne : i < 1 := by
            simpa only [LaderDeclCode, len1] using hi
          have withinCode : pc + 1 < (programm u).code.length := by
            have hiPc : pc < band + (decl (Decl.effectGroup item : Decl sc0 sc1)).code.length := by omega
            have hiCode : (unitBody u.2).code.length + 2 = (programm u).code.length := by
              simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
                List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega
          have targetHere : LaderPcUnit u (pc + 1) :=
            laderPcUnit_succ u here codeLookup noDef withinCode
          rw [outEq]
          exact targetHere
      | environment cn abi row secret =>
          have len1 : (decl (Decl.environment cn abi row secret : Decl sc0 sc1)).code.length = 1 := by
            simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
          have outEq : out.pc = pc + 1 := by
            rw [hout, laderEinfach_pc (Decl.environment cn abi row secret : Decl sc0 sc1) hi len1 hlookup r, rp, hpc]
          have hiOne : i < 1 := by
            simpa only [LaderDeclCode, len1] using hi
          have withinCode : pc + 1 < (programm u).code.length := by
            have hiPc : pc < band + (decl (Decl.environment cn abi row secret : Decl sc0 sc1)).code.length := by omega
            have hiCode : (unitBody u.2).code.length + 2 = (programm u).code.length := by
              simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
                List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega
          have targetHere : LaderPcUnit u (pc + 1) :=
            laderPcUnit_succ u here codeLookup noDef withinCode
          rw [outEq]
          exact targetHere
  · have pcEq : pc = 0 + (unitBody u.2).code.length := startePos
    have bEq : b = .starte mainName := by
      have hlenCode : (unitBody u.2).code.length = pc := by omega
      have lk : [Befehl.starte mainName, Befehl.ende][0]? = some b := by
        have le : (unitBody u.2).code.length ≤ pc := by omega
        rw [List.getElem?_append_right le] at lookup
        have idx : pc - (unitBody u.2).code.length = 0 := by omega
        simpa only [idx] using lookup
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lk
      exact lk.symm
    subst b
    rcases starte_auswerten mainName r with pcSame | named
    · have outPc : out.pc = pc := by rw [hout, pcSame, rpc]
      rcases (laderSpans_ende u.2 0).1 with ⟨sp, spMem, sp1, sp2⟩
      exact ⟨sp, spMem, by omega, by omega⟩
    · rw [hout] at outfun
      cases named.symm.trans outfun
  · have pcEq : pc = 0 + (unitBody u.2).code.length + 1 := endePos
    have bEq : b = .ende := by
      have hlenCode : (unitBody u.2).code.length + 1 = pc := by omega
      have lk : [Befehl.starte mainName, Befehl.ende][1]? = some b := by
        have le : (unitBody u.2).code.length ≤ pc := by omega
        rw [List.getElem?_append_right le] at lookup
        have idx : pc - (unitBody u.2).code.length = 1 := by omega
        simpa only [idx] using lookup
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at lk
      exact lk.symm
    subst b
    have outPc : out.pc = pc := by
      rw [hout]
      change r.pc = pc
      exact rp
    rcases (laderSpans_ende u.2 0).2 with ⟨sp, spMem, sp1, sp2⟩
    exact ⟨sp, spMem, by omega, by omega⟩

end Gabbro.Core.Beobachtung
