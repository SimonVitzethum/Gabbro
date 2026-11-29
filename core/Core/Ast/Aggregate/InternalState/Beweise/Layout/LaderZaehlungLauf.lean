/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/LaderZaehlungLauf.lean
  Subject:   The loader counting invariant is a run invariant: at every reached
             state, a loader frame's globals cover the extension count of the
             executed program prefix.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungStatik
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLageLauf
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenLauf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem ausdruckscode_zaehle (code : List Befehl) (hA : Ausdruckscode code)
    (hkv : KeinVerlaengertCode code) {i : Nat} {b : Befehl} (lookup : code[i]? = some b)
    {base : Nat} {r : Rahmen} (rpc : r.pc = base + i) {out : Rahmen}
    (hout : out = b.auswerten r) :
    out.funktion = r.funktion ∧ out.globale.length = r.globale.length ∧
      base ≤ out.pc ∧ out.pc ≤ base + code.length ∧
      zaehleVerlaengert (code.take (out.pc - base)) = zaehleVerlaengert (code.take i) := by
  subst out
  have hs := hA i b lookup
  rcases hs.2 r with adv | stop
  · rcases adv with ⟨hlt, hroom, heq⟩
    have hfun : (b.auswerten r).funktion = r.funktion := by rw [heq]
    have hglob : (b.auswerten r).globale.length = r.globale.length := by rw [heq]
    have hbase : base ≤ (b.auswerten r).pc := by omega
    have hroom' : (b.auswerten r).pc ≤ base + code.length := by omega
    have hle : i ≤ (b.auswerten r).pc - base := by omega
    have hcount : zaehleVerlaengert (code.take ((b.auswerten r).pc - base)) =
        zaehleVerlaengert (code.take i) := by
      apply zaehleVerlaengert_take_gleich code hle
      intro j hjlo hjhi c hc
      exact hkv j c hc
    exact ⟨hfun, hglob, hbase, hroom', hcount⟩
  · rw [stop]
    have hiLen : i < code.length := (List.getElem?_eq_some_iff.mp lookup).1
    have hpc : (r.halt Abschluss.ungueltigerWert).pc = base + i := by
      simp only [Rahmen.halt]
      exact rpc
    have hcount : zaehleVerlaengert (code.take ((r.halt Abschluss.ungueltigerWert).pc - base)) =
        zaehleVerlaengert (code.take i) := by
      rw [hpc]
      rw [show base + i - base = i by omega]
    exact ⟨rfl, rfl, by omega, by omega, hcount⟩

private theorem zaehleVerlaengert_auswerten_beiLader (u : Ast.Unit) {pc : Nat}
    (here : LaderPcUnit u pc) {b : Befehl}
    (lookup : (programm u).code[pc]? = some b) {r : Rahmen} (rpc : r.pc = pc)
    (count : zaehleVerlaengert ((programm u).code.take pc) ≤ r.globale.length) :
    (b.auswerten r (fun _ => false)).funktion = none →
    zaehleVerlaengert ((programm u).code.take (b.auswerten r (fun _ => false)).pc) ≤
      (b.auswerten r (fun _ => false)).globale.length := by
  intro outfun
  let out := b.auswerten r (fun _ => false)
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup ⊢
  rcases LaderPcUnit.zerlegung u.2 0 [] [Befehl.starte mainName, Befehl.ende] rfl
      pc b lookup here with inside | startePos | endePos
  · rcases inside with ⟨sc0, sc1, d, band, i, hi, hband, hlookup, spInfo, nextInfo, bandBound⟩
    cases d with
    | function fn ordinary parameters result valid measure body distinct returns effects =>
        have hlen1 : (LaderDeclCode (Decl.function fn ordinary parameters result valid measure body
            distinct returns effects : Decl sc0 sc0)).length = 1 := by
          simp only [LaderDeclCode, List.length_take]
          have hpos : 0 < (decl (Decl.function fn ordinary parameters result valid measure body
              distinct returns effects : Decl sc0 sc0)).code.length := by
            simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
              List.length_cons, List.length_append, List.length_singleton, List.length_nil,
              Nat.zero_add]
            omega
          exact Nat.min_eq_left (by omega)
        have i0 : i = 0 := by omega
        subst i
        have headLookup : (decl (Decl.function fn ordinary parameters result valid measure body
            distinct returns effects : Decl sc0 sc0)).code[0]? =
            some (functionInstruction sc0 fn parameters result measure.isSome
              (functionCode result measure body) (declaredEffects effects)) := by
          simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
            List.cons_append, List.getElem?_cons_zero]
        have bEq : b = functionInstruction sc0 fn parameters result measure.isSome
            (functionCode result measure body) (declaredEffects effects) := by
          exact (Option.some.inj (headLookup.symm.trans hlookup)).symm
        have bDef : ∃ name ps res g skip m calls eff,
            b = Befehl.definiere name ps res g skip m calls eff := by
          dsimp only [functionInstruction, Fragment.functionHeader] at bEq
          exact ⟨_, _, _, _, _, _, _, _, bEq⟩
        rcases bDef with ⟨name, ps, res, g, skip, m, calls, eff, bEqDef⟩
        have pcEq : pc = band := by omega
        have outEq : out.pc = pc + skip := by
          dsimp only [out]
          rw [bEqDef]
          simp only [Befehl.auswerten]
          rw [rpc, pcEq]
        have lookupProg : (programm u).code[band]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          have l0 : (programm u).code[pc]? = some b := by
            simpa only [codeEq] using lookup
          simpa only [pcEq, bEqDef] using l0
        have gCount := zaehleVerlaengert_nach_definiere u
          (by simpa only [pcEq] using here) lookupProg
        have globEq : out.globale.length = r.globale.length := by
          dsimp only [out]
          rw [bEqDef]
          simp only [Befehl.auswerten]
        rw [← codeEq] at gCount
        rw [outEq]
        rw [← codeEq]
        rw [show pc + skip = band + skip by omega]
        rw [gCount]
        rw [globEq]
        simpa only [pcEq] using count
    | asyncFunction args => sorry
    | constant cn ordinary written valid value static fits => sorry
    | record exported cn fields valid distinct => sorry
    | tagged exported cn hd tl valid distinct => sorry
    | table item => sorry
    | effectGroup item => sorry
    | environment cn abi row secret => sorry
  · sorry
  · sorry

end Gabbro.Core.Ast.InternalState
