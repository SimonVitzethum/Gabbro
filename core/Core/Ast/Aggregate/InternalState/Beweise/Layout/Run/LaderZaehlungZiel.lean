/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/LaderZaehlungZiel.lean
  Subject:   Static bound for the extension count after one loader command. The
             decomposition of a loader position into a declaration band and a
             suffix is used to lift the single-band count transfer to the whole
             elaborated program.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.LaderZaehlungBand
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem zaehleVerlaengert_ziel_mitPrefix :
    ∀ {before after : Scope} (tree : UnitBody before after) (vor : UnitBody [] before)
      {pc : Nat} {b : Befehl} {r out : Rahmen},
      (unitBody vor).code.length ≤ pc →
      ((unitBody vor).code ++ (unitBody tree).code ++
        [Befehl.starte mainName, Befehl.ende])[pc]? = some b →
      (∃ sp ∈ LaderSpans tree (unitBody vor).code.length,
        sp.1 ≤ pc ∧ pc < sp.2) →
      out = b.auswerten r → r.pc = pc → out.funktion = none →
      zaehleVerlaengert (((unitBody vor).code ++ (unitBody tree).code ++
        [Befehl.starte mainName, Befehl.ende]).take out.pc) ≤
      zaehleVerlaengert (((unitBody vor).code ++ (unitBody tree).code ++
        [Befehl.starte mainName, Befehl.ende]).take pc) +
        (if verlaengertGlobale b then 1 else 0) := by
  intro before after tree
  induction tree with
  | done =>
      intro vor pc b r out hoff lookup here hout rpc outfun
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at spMem
      rcases spMem with rfl | rfl
      · have pcEq : pc = (unitBody vor).code.length := by omega
        rw [pcEq] at lookup
        have lk : [Befehl.starte mainName, Befehl.ende][0]? = some b := by
          simpa only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] using lookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lk
        subst b
        rcases startePcOderName mainName r with hp | hf
        · have outPc : out.pc = pc := by rw [hout, hp, rpc]
          rw [outPc]
          simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
          exact le_rfl
        · rw [hout] at outfun
          cases hf.symm.trans outfun
      · have pcEq : pc = (unitBody vor).code.length + 1 := by omega
        rw [pcEq] at lookup
        have hle : (unitBody vor).code.length ≤ (unitBody vor).code.length + 1 := Nat.le_succ _
        rw [List.getElem?_append_right hle] at lookup
        have idx : (unitBody vor).code.length + 1 - (unitBody vor).code.length = 1 := by omega
        rw [idx] at lookup
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at lookup
        subst b
        have outPc : out.pc = pc := by
          rw [hout]
          simp only [Befehl.auswerten]
          exact rpc
        rw [outPc]
        simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
        exact le_rfl
  | @step before middle after first rest ih =>
      intro vor pc b r out hoff lookup here hout rpc outfun
      simp only [unitBody, Fragment.anhaengen] at lookup ⊢
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        have hiBand : pc < (unitBody vor).code.length + (LaderDeclCode first).length := by
          simpa only using spHi
        have inside : pc - (unitBody vor).code.length < (LaderDeclCode first).length := by omega
        have declLookup : (decl first).code[pc - (unitBody vor).code.length]? = some b := by
          have lookup1 : (((unitBody vor).code ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some b := by simpa only [List.append_assoc] using lookup
          rw [List.getElem?_append_left (by
            simp only [List.length_append]
            have hle := LaderDeclCode.laenge_le first
            omega)] at lookup1
          rw [List.getElem?_append_right (by simpa only using hoff)] at lookup1
          simpa only [Nat.add_sub_cancel_left] using lookup1
        have rpc' : r.pc = (unitBody vor).code.length +
            (pc - (unitBody vor).code.length) := by
          rw [rpc]
          exact (Nat.add_sub_of_le hoff).symm
        have result := bandSchritt first (unitBody vor).code
          ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]) rfl
          inside declLookup hout rpc'
        have hpcEq : (unitBody vor).code.length +
            (pc - (unitBody vor).code.length) = pc := Nat.add_sub_of_le hoff
        simpa only [List.append_assoc, hpcEq] using result
      · have ihHere : ∃ sp ∈ LaderSpans rest
            ((unitBody vor).code.length + (decl first).code.length),
            sp.1 ≤ pc ∧ pc < sp.2 := ⟨sp, spRest, spLo, spHi⟩
        let one : UnitBody before middle := .step first .done
        let vor' : UnitBody [] middle := unitBodyAnhaengen vor one
        have prefCode : (unitBody vor').code =
            (unitBody vor).code ++ (decl first).code := by
          dsimp only [vor', one]
          rw [unitBody_anhaengen_code]
          simp only [unitBody, Fragment.anhaengen, Fragment.leer, List.nil_append,
            List.append_nil]
        have lookup' : ((unitBody vor').code ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? = some b := by
          rw [prefCode]
          simpa only [List.append_assoc] using lookup
        have hoff' : (unitBody vor').code.length ≤ pc := by
          rw [prefCode, List.length_append]
          exact (laderSpansUntergrenze rest _ sp spRest).trans spLo
        have here' : ∃ sp ∈ LaderSpans rest (unitBody vor').code.length,
            sp.1 ≤ pc ∧ pc < sp.2 := by
          simpa only [prefCode, List.length_append] using ihHere
        have result := ih vor' hoff' lookup' here' hout rpc outfun
        rw [prefCode] at result
        simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using result

/-- Evaluating one command at a loader position grows the taken-prefix extension
    count by at most the command's own extension. -/
theorem zaehleVerlaengert_ziel (u : Ast.Unit) {pc : Nat} (here : LaderPcUnit u pc)
    {r out : Rahmen} {b : Befehl} (head : (programm u).code[pc]? = some b)
    (rpc : r.pc = pc) (hout : out = b.auswerten r) (outfun : out.funktion = none) :
    zaehleVerlaengert ((programm u).code.take out.pc) ≤
      zaehleVerlaengert ((programm u).code.take pc) +
        (if verlaengertGlobale b then 1 else 0) := by
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at head ⊢
  have here' : ∃ sp ∈ LaderSpans u.2 0, sp.1 ≤ pc ∧ pc < sp.2 := by
    simpa only [LaderPcUnit] using here
  have hnil : (unitBody (UnitBody.done : UnitBody [] [])).code = [] := rfl
  rw [← hnil] at head
  have result := zaehleVerlaengert_ziel_mitPrefix u.2
    (UnitBody.done : UnitBody [] []) (pc := pc) (b := b) (r := r) (out := out)
    (by rw [hnil]; exact Nat.zero_le pc)
    (by simpa only [hnil, List.nil_append] using head)
    (by simpa only [hnil, List.length_nil] using here') hout rpc outfun
  simpa only [hnil, List.nil_append] using result

end Gabbro.Core.Ast.InternalState
