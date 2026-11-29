/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/FunctionBodyZiele.lean
  Subject:   Static jump targets of a definition's body stay inside that body.
             Prefix induction over UnitBody locates the declaration whose header
             is executed; the body code is bounded relative to its own start and
             shifted by the header position with szgRelativ.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBodyZieleBasis
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem bzgMitPrefix :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
        off ≤ pc →
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
        ∀ i b, pc < i → i < pc + skip →
          (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[i]? = some b →
          (∀ t ∈ schnittSprungZiele b i, pc < t ∧ t ≤ pc + skip) ∧ schnittRueckDistanz b i := by
  intro before after tree
  induction tree with
  | done =>
      intro off pre hlen pc name ps res g skip m calls eff hge lookup i b hpc hi lookupI
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      rw [List.getElem?_append_right (by simpa only [hlen] using hge)] at lookup
      have hlt : pc - pre.length < 2 := by
        have hs := (List.getElem?_eq_some_iff.mp lookup).1
        omega
      have hzero : pc - pre.length = 0 ∨ pc - pre.length = 1 := by omega
      rcases hzero with h0 | h1
      · rw [h0] at lookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
        cases lookup
      · rw [h1] at lookup
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at lookup
        cases lookup
  | @step before middle after first rest ih =>
      intro off pre hlen pc name ps res g skip m calls eff hge lookup i b hpc hi lookupI
      simp only [unitBody, Fragment.anhaengen] at lookup lookupI
      by_cases inFirst : pc < off + (decl first).code.length
      · have iEq : pc - off < (decl first).code.length := by omega
        have declLookup : (decl first).code[pc - off]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
            simpa only [List.append_assoc] using lookup
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right (by simpa only [hlen] using hge)] at lookup1
          simpa only [hlen, Nat.add_sub_cancel_left] using lookup1
        have zeroIdx : pc - off = 0 := by
          by_contra hne
          have hpos : 0 < pc - off := Nat.pos_of_ne_zero hne
          exact bzgDeclCode_noDefine_hinterNull first hpos iEq declLookup
        have inside : pc - off < (LaderDeclCode first).length := by
          rw [zeroIdx]
          exact LaderDeclCode.laenge_pos first
        obtain ⟨_, hskip⟩ := LaderDeclCode.definiere_skip first (m := 0) inside declLookup
        have pcEq : pc = off := by omega
        subst pc
        have hbody : schnittZieleBeschraenkt ((decl first).code.drop 1) :=
          bzgDeclDrop1 first (by simpa only [zeroIdx] using declLookup)
        have declLookupI : (decl first).code[i - off]? = some b := by
          have lookupI1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[i]? = some b := by
            simpa only [List.append_assoc] using lookupI
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookupI1
          rw [List.getElem?_append_right (by simpa only [hlen] using (by omega : off ≤ i))] at lookupI1
          simpa only [hlen, Nat.add_sub_cancel_left] using lookupI1
        have aMem : ((decl first).code.drop 1)[i - off - 1]? = some b := by
          rw [List.getElem?_drop]
          have idxEq : 1 + (i - off - 1) = i - off := by omega
          rw [idxEq]
          exact declLookupI
        have hlenDrop : ((decl first).code.drop 1).length = (decl first).code.length - 1 := by
          simp only [List.length_drop]
        have hle : (off + 1) + ((decl first).code.drop 1).length ≤
            (pre ++ (decl first).code).length := by
          rw [List.length_append, hlen, hlenDrop]
          omega
        have hrel := szgRelativ (a := (decl first).code.drop 1)
          (full := pre ++ (decl first).code) (off := off + 1) hle hbody
          (i - off - 1) b aMem
        have iEq' : off + 1 + (i - off - 1) = i := by omega
        have fullLenEq : (pre ++ (decl first).code).length = off + skip := by
          rw [List.length_append, hlen, ← hskip]
        constructor
        · intro t ht
          have ht' : t ∈ schnittSprungZiele b (off + 1 + (i - off - 1)) := by
            rwa [iEq']
          have upper : t ≤ off + skip := by
            have bound := hrel.1 t ht'
            rwa [fullLenEq] at bound
          have lower : off < t := by
            have hge' : off + 1 ≤ t := schnittSprungZiele_ge (b := b)
              (i := i - off - 1) (n := off + 1)
              (hbody (i - off - 1) b aMem).2 ht'
            omega
          exact ⟨lower, upper⟩
        · simpa only [iEq'] using hrel.2
      · have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [List.append_assoc] using lookup
        have lookupI' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[i]? = some b := by
          simpa only [List.append_assoc] using lookupI
        exact ih (off + (decl first).code.length) (pre ++ (decl first).code) preLen
          pc name ps res g skip m calls eff (by omega) lookup' i b hpc hi lookupI'

/-- Every static jump target of a command in a definition's body stays strictly
    after the header and at or before the header's jump target; every back edge
    of the body is valid at its absolute position. -/
theorem functionBody_ZieleImRumpf (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (head : (programm u).code[pc]? =
      some (Befehl.definiere name ps res g skip m calls eff)) :
    ∀ i b, pc < i → i < pc + skip → (programm u).code[i]? = some b →
      (∀ t ∈ schnittSprungZiele b i, pc < t ∧ t ≤ pc + skip) ∧ schnittRueckDistanz b i := by
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at head ⊢
  have hnil : (unitBody (UnitBody.done : UnitBody [] [])).code = [] := rfl
  rw [← hnil] at head
  exact bzgMitPrefix u.2 0 [] rfl pc name ps res g skip m calls eff
    (Nat.zero_le _) (by simpa only [hnil, List.nil_append] using head)

end Gabbro.Core.Ast.InternalState
