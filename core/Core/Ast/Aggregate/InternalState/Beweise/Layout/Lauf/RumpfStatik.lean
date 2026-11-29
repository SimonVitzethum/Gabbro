/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Lauf/RumpfStatik.lean
  Subject:   Static facts about the body skipped by a definition header in an
             elaborated unit: the body contains no definition header, and a body
             position is never a loader position. These are the ingredients that
             separate an active function frame from the loader band.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungBasis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderBand
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- A position strictly between a definition header and its body end. -/
def ImRumpf (d skip pc : Nat) : Prop := d < pc ∧ pc < d + skip

private theorem keinDefiniereImRumpf_mitPrefix :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (d skip pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g m : Nat) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[d]? =
            some (Befehl.definiere name ps res g skip m calls eff) →
        ImRumpf d skip pc →
        ∀ (name' : Identifier) (ps' : List (Ty .value)) (res' : Option (Ty .value))
          (g' skip' : Nat) (m' : Bool) (calls' : List Rufstelle) (eff' : Option (List CarrierEffect)),
          (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? ≠
            some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
  intro before after tree
  induction tree with
  | done =>
      intro off pre hlen d skip pc name ps res g m calls eff head rumpf
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at head
      by_cases hd : d < off + 2
      · have idx : d - off = 0 ∨ d - off = 1 := by
          have hs := (List.getElem?_eq_some_iff.mp head).1
          omega
        rcases idx with h0 | h1
        · rw [h0] at head
          simp only [List.getElem?_cons_zero, Option.some.injEq] at head
          cases head
        · rw [h1] at head
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at head
          cases head
      · omega
  | @step before middle after first rest ih =>
      intro off pre hlen d skip pc name ps res g m calls eff head rumpf
      simp only [unitBody, Fragment.anhaengen] at head
      by_cases inFirst : d < off + (decl first).code.length
      · have iEq : d - off < (decl first).code.length := by omega
        have declLookup : (decl first).code[d - off]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[d]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
            simpa only [List.append_assoc] using head
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right (by rw [hlen]; omega : off ≤ d)] at lookup1
          simpa only [Nat.add_sub_cancel_left] using lookup1
        have notPos : ¬ 0 < d - off := by
          intro hpos
          have hlt : d - off < (decl first).code.length := iEq
          exact declCode_keinDefiniere_hinterNull first hpos hlt
            (Befehl.definiere name ps res g skip m calls eff) declLookup
        have dOff : d = off := by omega
        have iZero : d - off = 0 := by omega
        have inside : d - off < (LaderDeclCode first).length := by
          rw [iZero]
          exact LaderDeclCode.laenge_pos first
        obtain ⟨_, hskip⟩ := LaderDeclCode.definiere_skip first inside declLookup
        subst d
        rw [hskip] at rumpf ⊢
        simp only [ImRumpf] at rumpf
        intro name' ps' res' g' skip' m' calls' eff' look
        have pcIdx : pc - off < (decl first).code.length := by omega
        have pcLookup : (decl first).code[pc - off]? =
            some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
            simpa only [List.append_assoc] using look
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right (by rw [hlen]; omega : off ≤ pc)] at lookup1
          simpa only [Nat.add_sub_cancel_left] using lookup1
        have pos : 0 < pc - off := by omega
        exact declCode_keinDefiniere_hinterNull first pos pcIdx
          (Befehl.definiere name' ps' res' g' skip' m' calls' eff') pcLookup
      · have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have head' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[d]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [List.append_assoc] using head
        have result := ih (off + (decl first).code.length) (pre ++ (decl first).code)
          preLen d skip pc name ps res g m calls eff
          head' rumpf
        intro name' ps' res' g' skip' m' calls' eff' look
        have look' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
            some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
          simpa only [List.append_assoc] using look
        exact result name' ps' res' g' skip' m' calls' eff' look'

/-- Inside an elaborated unit, the body skipped by a definition header contains
    no definition header. -/
theorem keinDefiniereImRumpf (u : Ast.Unit) {d skip pc : Nat}
    {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g m : Nat} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (head : (programm u).code[d]? = some (Befehl.definiere name ps res g skip m calls eff))
    (rumpf : ImRumpf d skip pc) :
    ∀ name' ps' res' g' skip' m' calls' eff',
      (programm u).code[pc]? ≠
        some (Befehl.definiere name' ps' res' g' skip' m' calls' eff') := by
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  simpa only [codeEq] using
    (keinDefiniereImRumpf_mitPrefix u.2 0 [] rfl d skip pc name ps res g m calls eff
      (by simpa only [codeEq] using head) rumpf)

end Gabbro.Core.Ast.InternalState
