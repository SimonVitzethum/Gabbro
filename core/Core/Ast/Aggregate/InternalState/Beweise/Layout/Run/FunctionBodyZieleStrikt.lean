/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/FunctionBodyZieleStrikt.lean
  Subject:   Strict body jump-target bound. Applying the statement-code target
              bound to the body code before its final void return makes every
              static target lie strictly before the definition header's jump
              target, so it still belongs to the same body.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBodyZiele
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBodyEnd
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- A bounded code block keeps its targets at or before the block's own end,
    after shifting the source by a fixed offset. -/
private theorem szgRelativEnde {a : List Befehl} {off : Nat}
    (ha : schnittZieleBeschraenkt a) :
    ∀ i cmd, a[i]? = some cmd →
      (∀ t ∈ schnittSprungZiele cmd (off + i), t ≤ off + a.length) ∧
        schnittRueckDistanz cmd (off + i) := by
  intro i cmd lookup
  obtain ⟨bound, back⟩ := ha i cmd lookup
  constructor
  · intro t ht
    have hge : off ≤ t := schnittSprungZiele_ge back ht
    have htShift : off + (t - off) ∈ schnittSprungZiele cmd (off + i) := by
      rwa [Nat.add_sub_of_le hge]
    have ht0 : t - off ∈ schnittSprungZiele cmd i :=
      schnittSprungZiele_verschoben_zurueck back htShift
    have le0 := bound (t - off) ht0
    omega
  · exact schnittRueckDistanz_add back off

/-- The body code of a definition with a header, without its final void return,
    obeys the statement-code target bound relative to its own start. -/
private theorem bzgDeclOhneLetzte {before after : Scope} (d : Decl before after)
    {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (at0 : (decl d).code[0]? = some (Befehl.definiere name ps res g skip m calls eff)) :
    schnittZieleBeschraenkt ((decl d).code.drop 1 |>.dropLast) := by
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects _ =>
      change schnittZieleBeschraenkt
        (List.dropLast (((measurePrologue measure).code ++ (bracedBlock body).code) ++
          [Befehl.rueckVoid]))
      rw [List.dropLast_concat]
      exact szgAppend (bzgZieleMeasurePrologue measure)
        (anweisungsZieleBeschraenkt.2.2.1 _ _ body)
  | asyncFunction args =>
      let params := args.1.parameters.map fun p => (Parameter.written p).type
      have hpre : schnittZieleBeschraenkt
          ([Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue args.1.name params 0) := by
        exact szgAppend (bzgListeOhneZiel [Befehl.lesen 0 0, Befehl.blockEnde 1] (by
          intro b mem
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl <;> simp only [schnittSprungZiele, List.not_mem_nil]))
          (bzgZieleAsyncPrologue args.1.name params)
      change schnittZieleBeschraenkt
        (List.dropLast ((([Befehl.lesen 0 0, Befehl.blockEnde 1] ++
          asyncPollPrologue args.1.name params 0) ++
          (((measurePrologue none).code ++ (bracedBlock args.1.body).code) ++
            [Befehl.rueckVoid]))))
      rw [List.dropLast_append_of_ne_nil (by
        intro hEq
        have hLen := congrArg List.length hEq
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero] at hLen
        omega)]
      rw [List.dropLast_concat]
      exact szgAppend hpre (szgAppend (bzgZieleMeasurePrologue none)
        (anweisungsZieleBeschraenkt.2.2.1 _ _ args.1.body))
  | constant cn ordinary written valid value static fits =>
      exfalso
      have hpos : 0 < (expr 0 value).code.length := by
        cases value <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil] <;> omega
      have lk : (expr 0 value).code[0]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.getElem?_append_left hpos] using at0
      exact (Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value) 0
        (Befehl.definiere name ps res g skip m calls eff) lk
        name ps res g skip m calls eff) rfl
  | record exported cn fields valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0
  | tagged exported cn first tail valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0
  | table item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0
  | effectGroup item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0
  | environment cn abi row secret =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0

/-- Prefix induction for the strict body target bound. The premise `i < pc + skip - 1`
    excludes the final void return, which carries no targets. -/
private theorem bzgMitPrefixStrikt :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
        off ≤ pc →
        (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
        ∀ i b, pc < i → i < pc + skip - 1 →
          (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[i]? = some b →
          (∀ t ∈ schnittSprungZiele b i, pc < t ∧ t < pc + skip) ∧ schnittRueckDistanz b i := by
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
        have hbody : schnittZieleBeschraenkt ((decl first).code.drop 1 |>.dropLast) :=
          bzgDeclOhneLetzte first (by simpa only [zeroIdx] using declLookup)
        have declLookupI : (decl first).code[i - off]? = some b := by
          have lookupI1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[i]? = some b := by
            simpa only [List.append_assoc] using lookupI
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookupI1
          rw [List.getElem?_append_right (by simpa only [hlen] using (by omega : off ≤ i))] at lookupI1
          simpa only [hlen, Nat.add_sub_cancel_left] using lookupI1
        have aMem : ((decl first).code.drop 1 |>.dropLast)[i - off - 1]? = some b := by
          rw [List.getElem?_dropLast]
          have hjlt : i - off - 1 < ((decl first).code.drop 1).length - 1 := by
            rw [List.length_drop, ← hskip]
            omega
          rw [if_pos hjlt]
          rw [List.getElem?_drop]
          have idxEq : 1 + (i - off - 1) = i - off := by omega
          rw [idxEq]
          exact declLookupI
        have hrel := szgRelativEnde (off := off + 1) hbody (i - off - 1) b aMem
        have iEq' : off + 1 + (i - off - 1) = i := by omega
        have lenEq : ((decl first).code.drop 1 |>.dropLast).length = skip - 2 := by
          rw [List.length_dropLast, List.length_drop, ← hskip]
          omega
        constructor
        · intro t ht
          have ht' : t ∈ schnittSprungZiele b (off + 1 + (i - off - 1)) := by
            rwa [iEq']
          have upper : t ≤ off + 1 + (((decl first).code.drop 1 |>.dropLast).length) := hrel.1 t ht'
          rw [lenEq] at upper
          have lower : off < t := by
            have hge' : off + 1 ≤ t := schnittSprungZiele_ge (b := b)
              (i := i - off - 1) (n := off + 1) (hbody (i - off - 1) b aMem).2 ht'
            omega
          exact ⟨lower, by omega⟩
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

/-- Every static jump target of a command strictly before the end of a definition
    body lies strictly between the definition header and its jump target, hence
    strictly inside the body. -/
theorem functionBody_ZieleImRumpfStrikt (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (head : (programm u).code[pc]? =
      some (Befehl.definiere name ps res g skip m calls eff)) :
    ∀ i b, pc < i → i < pc + skip → (programm u).code[i]? = some b →
      (∀ t ∈ schnittSprungZiele b i, pc < t ∧ t < pc + skip) ∧ schnittRueckDistanz b i := by
  intro i b hpc hi lookupI
  by_cases isLast : i = pc + skip - 1
  · subst i
    have last := functionBody_letzte (u := u) head
    have bEq : b = Befehl.rueckVoid := Option.some.inj (lookupI.symm.trans last)
    subst b
    simp only [schnittSprungZiele, schnittRueckDistanz, List.not_mem_nil,
      false_implies, and_true, forall_const]
  · have codeEq : (programm u).code = (unitBody u.2).code ++
        [Befehl.starte mainName, Befehl.ende] := by
      simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
        List.append_assoc, List.singleton_append]
    rw [codeEq] at head lookupI
    have hnil : (unitBody (UnitBody.done : UnitBody [] [])).code = [] := rfl
    rw [← hnil] at head
    have hi' : i < pc + skip - 1 := by omega
    exact bzgMitPrefixStrikt u.2 0 [] rfl pc name ps res g skip m calls eff
      (Nat.zero_le _) (by simpa only [hnil, List.nil_append] using head)
      i b hpc hi' (by simpa only [hnil, List.nil_append] using lookupI)

end Gabbro.Core.Ast.InternalState
