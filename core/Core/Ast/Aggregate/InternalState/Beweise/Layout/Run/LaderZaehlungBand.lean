/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/LaderZaehlungBand.lean
  Subject:   Static count transfer for one instruction inside a loader band.
             An expression step stays inside a non-extending expression code,
             one global declaration instruction adds exactly one extension, and
             a definition header skips a body without extensions.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungBasis
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.KeinVerlaengert
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderBand
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem rufPcOderName (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).pc = r.pc ∨ (r.ruf name args bind).funktion = some name := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals repeat' first | exact Or.inl rfl | exact Or.inr rfl | split

private theorem eintrittArgumentePc (r : Rahmen) {types : List (Ty .value)} {entry : Rahmen}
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

theorem startePcOderName (name : Identifier) (r : Rahmen) :
    ((Befehl.starte name).auswerten r).pc = r.pc ∨
      ((Befehl.starte name).auswerten r).funktion = some name := by
  simp only [Befehl.auswerten, Id.run, pure, Pure.pure, Monad.toApplicative]
  repeat' first | exact Or.inl rfl | split
  all_goals
    first
    | exact Or.inl rfl
    | apply Or.elim (rufPcOderName _ name _ _)
      · intro hp
        exact Or.inl (hp.trans (eintrittArgumentePc r (by assumption)))
      · intro hf
        exact Or.inr hf

private theorem ausdruckKeinVerlaengertPrefix {code : List Befehl}
    (h : KeinVerlaengertCode code) (pc : Nat) : KeinVerlaengertCode (code.take pc) := by
  intro i b lookup
  apply h i b
  exact (List.getElem?_take_of_lt (by
    have hi := (List.getElem?_eq_some_iff.mp lookup).1
    simp only [List.length_take] at hi ⊢
    omega)).symm.trans lookup

private theorem einzelPc {before after : Scope} (d : Decl before after)
    {i : Nat} {b : Befehl} (hlenD : (decl d).code.length = 1)
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some b) (r : Rahmen) :
    (b.auswerten r).pc = r.pc + 1 := by
  have iLe : i < 1 := by
    have := LaderDeclCode.laenge_le d
    omega
  have i0 : i = 0 := by omega
  subst i
  cases d with
  | record exported cn fields valid distinct =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst b
      simp only [Befehl.auswerten, Rahmen.installSchema]
  | tagged exported cn first tail valid distinct =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst b
      simp only [Befehl.auswerten, Rahmen.installSchema]
  | table item =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst b
      simp only [Befehl.auswerten, Rahmen.installSchema]
  | effectGroup item =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst b
      simp only [Befehl.auswerten, Rahmen.installSchema]
  | environment cn abi row secret =>
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst b
      simp only [Befehl.auswerten]
  | constant cn ordinary written valid value static fits =>
      exfalso
      have hpos : 0 < (expr 0 value).code.length := by
        cases value <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil] <;> omega
      simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
        List.length_append, List.length_singleton] at hlenD
      omega
  | function fn ordinary parameters result valid measure body distinct returns effects =>
      exfalso
      have hpos : 0 < (functionCode result measure body).code.length := by
        simp only [functionCode, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.length_append, List.length_cons, List.length_nil]
        omega
      simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
        List.length_cons, List.length_append, List.length_singleton, List.length_nil,
        Nat.zero_add] at hlenD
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
        Fragment.einzel, List.length_cons, List.length_append, List.length_singleton,
        List.length_nil, Nat.zero_add] at hlenD
      omega

private theorem bandSchrittEinzel {before after : Scope} (d : Decl before after)
    (pre tail : List Befehl) {off : Nat} (hlen : pre.length = off)
    {i : Nat} {b : Befehl} {r out : Rahmen}
    (hlenD : (decl d).code.length = 1)
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some b)
    (hout : out = b.auswerten r) (rpc : r.pc = off + i) :
    zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take out.pc) ≤
      zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take (off + i)) +
        (if verlaengertGlobale b then 1 else 0) := by
  have iLe : i < 1 := by
    have := LaderDeclCode.laenge_le d
    omega
  have i0 : i = 0 := by omega
  subst i
  have outPc : out.pc = off + 1 := by
    rw [hout, einzelPc d hlenD inside lookup r, rpc]
  have codeSingle : (decl d).code = [b] := by
    cases hlist : (decl d).code with
    | nil => simp_all
    | cons c cs => simp_all
  have countPc : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take off) =
      zaehleVerlaengert pre := by
    rw [← hlen, List.append_assoc, List.take_left]
  have countOut : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take out.pc) =
      zaehleVerlaengert pre + (if verlaengertGlobale b then 1 else 0) := by
    rw [outPc, ← hlen, codeSingle]
    rw [show (pre ++ [b] ++ tail).take (pre.length + 1) = pre ++ [b] by
      apply List.take_left'
      simp only [List.length_append, List.length_cons, List.length_nil]]
    rw [zaehleVerlaengert_append]
    simp only [zaehleVerlaengert, List.take_nil, Nat.add_zero]
  simp only [Nat.add_zero]
  rw [countPc, countOut]

theorem bandSchritt{before after : Scope} (d : Decl before after)
    (pre tail : List Befehl) {off : Nat} (hlen : pre.length = off)
    {i : Nat} {b : Befehl} {r out : Rahmen}
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some b)
    (hout : out = b.auswerten r) (rpc : r.pc = off + i) :
    zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take out.pc) ≤
      zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take (off + i)) +
        (if verlaengertGlobale b then 1 else 0) := by
  let d0 : Decl before after := d
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects =>
      have hlen1 : (LaderDeclCode d0).length = 1 := by
        dsimp only [d0]
        simp only [LaderDeclCode, List.length_take]
        apply Nat.min_eq_left
        simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.length_cons, List.length_append, List.length_singleton, List.length_nil,
          Nat.zero_add]
        have hpos : 0 < (functionCode result measure body).code.length := by
          simp only [functionCode, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
            List.length_append, List.length_cons, List.length_nil]
          omega
        omega
      have inside' : i < (LaderDeclCode d0).length := by simpa only [d0] using inside
      have i0 : i = 0 := by rw [hlen1] at inside'; omega
      subst i
      let head := functionInstruction before fn parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects)
      have headLookup : (decl d0).code[0]? = some head := by
        dsimp only [d0]
        simp only [head, decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.cons_append, List.getElem?_cons_zero]
      have bEq : b = head := Option.some.inj (lookup.symm.trans headLookup)
      subst b
      have codeLen : (decl d0).code.length =
          (functionCode result measure body).code.length + 1 := by
        dsimp only [d0]
        simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.length_cons, List.length_append, List.length_singleton, List.length_nil,
          Nat.zero_add]
        omega
      have outPc : out.pc = off + (decl d0).code.length := by
        rw [hout]
        simp only [Befehl.auswerten, head, functionInstruction, Fragment.functionHeader, Id.run]
        rw [rpc, codeLen]
        omega
      have countPc : zaehleVerlaengert ((pre ++ (decl d0).code ++ tail).take off) =
          zaehleVerlaengert pre := by rw [← hlen, List.append_assoc, List.take_left]
      have countOut : zaehleVerlaengert ((pre ++ (decl d0).code ++ tail).take out.pc) =
          zaehleVerlaengert pre := by
        rw [outPc]
        rw [show (pre ++ (decl d0).code ++ tail).take (off + (decl d0).code.length) =
            pre ++ (decl d0).code by
          apply List.take_left'
          rw [List.length_append, hlen]]
        rw [zaehleVerlaengert_append]
        have hd : zaehleVerlaengert (decl d0).code = 0 := by
          rw [decl_zaehleVerlaengert d0]
          rfl
        rw [hd, Nat.add_zero]
      dsimp only [head, functionInstruction, Fragment.functionHeader]
      simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
      rw [countPc, countOut]
  | asyncFunction args =>
      have hlen1 : (LaderDeclCode d0).length = 1 := by
        dsimp only [d0]
        simp only [LaderDeclCode, List.length_take]
        apply Nat.min_eq_left
        simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
          Fragment.einzel, List.length_cons, List.length_append, List.length_singleton,
          List.length_nil, Nat.zero_add]
        have hpos : 0 < (asyncPollBody args.1.name
            (args.1.parameters.map fun p => (Parameter.written p).type)
            (functionCode args.1.result none args.1.body)).code.length := by
          simp only [asyncPollBody, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
            List.length_append, List.length_cons, List.length_nil]
          omega
        omega
      have inside' : i < (LaderDeclCode d0).length := by simpa only [d0] using inside
      have i0 : i = 0 := by rw [hlen1] at inside'; omega
      subst i
      let poll := asyncPollBody args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (functionCode args.1.result none args.1.body)
      let head := asyncFunctionHeader args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects) poll
      have headLookup : (decl d0).code[0]? = some head := by
        dsimp only [d0]
        simp only [head, poll, decl, Fragment.mitScope_code, asyncFunctionFragment,
          Fragment.anhaengen, Fragment.einzel, List.cons_append, List.getElem?_cons_zero]
      have bEq : b = head := Option.some.inj (lookup.symm.trans headLookup)
      subst b
      have codeLen : (decl d0).code.length = poll.code.length + 1 := by
        dsimp only [d0, poll]
        simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
          Fragment.einzel, List.length_cons, List.length_append, List.length_singleton,
          List.length_nil, Nat.zero_add]
        omega
      have outPc : out.pc = off + (decl d0).code.length := by
        rw [hout]
        simp only [Befehl.auswerten, head, asyncFunctionHeader, Fragment.functionHeader, Id.run]
        rw [rpc, codeLen]
        dsimp only [poll, d0]
        omega
      have countPc : zaehleVerlaengert ((pre ++ (decl d0).code ++ tail).take off) =
          zaehleVerlaengert pre := by rw [← hlen, List.append_assoc, List.take_left]
      have countOut : zaehleVerlaengert ((pre ++ (decl d0).code ++ tail).take out.pc) =
          zaehleVerlaengert pre := by
        rw [outPc]
        rw [show (pre ++ (decl d0).code ++ tail).take (off + (decl d0).code.length) =
            pre ++ (decl d0).code by
          apply List.take_left'
          rw [List.length_append, hlen]]
        rw [zaehleVerlaengert_append]
        have hd : zaehleVerlaengert (decl d0).code = 0 := by
          rw [decl_zaehleVerlaengert d0]
          rfl
        rw [hd, Nat.add_zero]
      dsimp only [head, asyncFunctionHeader, Fragment.functionHeader]
      simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
      rw [countPc, countOut]
  | constant cn ordinary written valid value static fits =>
      have declLen : (decl d0).code.length = (expr 0 value).code.length + 1 := by
        dsimp only [d0]
        simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.length_append, List.length_singleton]
      by_cases within : i < (expr 0 value).code.length
      · have exprLookup : (expr 0 value).code[i]? = some b := by
          simpa only [d0, decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
            List.getElem?_append_left within] using lookup
        obtain ⟨_, stepAll⟩ := expr_ausdruckscode 0 value i b exprLookup
        have hb : verlaengertGlobale b = false :=
          ausdruck_keinVerlaengert 0 value i b exprLookup
        rcases stepAll r with adv | stopped
        · rcases adv with ⟨lt, upper, same⟩
          have outLe : out.pc ≤ off + (expr 0 value).code.length := by
            rw [hout]
            omega
          have outGe : off + i ≤ out.pc := by
            rw [hout]
            omega
          have hfree : ∀ j, off + i ≤ j → j < out.pc → ∀ b',
              (pre ++ (decl d0).code ++ tail)[j]? = some b' → verlaengertGlobale b' = false := by
            intro j hjlo hjhi b' lk
            have jRel : ((decl d0).code ++ tail)[j - off]? = some b' := by
              have lk' : (pre ++ ((decl d0).code ++ tail))[j]? = some b' := by
                simpa only [List.append_assoc] using lk
              rw [List.getElem?_append_right (by rw [hlen]; omega)] at lk'
              simpa only [hlen, Nat.add_sub_cancel_left] using lk'
            have jDecl : (decl d0).code[j - off]? = some b' := by
              rw [List.getElem?_append_left (by
                have := (List.getElem?_eq_some_iff.mp jRel).1
                simp only [List.length_append] at this
                omega)] at jRel
              exact jRel
            have jExpr : (expr 0 value).code[j - off]? = some b' := by
              have ji : j - off < (expr 0 value).code.length := by omega
              simpa only [d0, decl, Fragment.anhaengen, Fragment.einzel,
                Fragment.mitScope_code, List.getElem?_append_left ji] using jDecl
            exact ausdruck_keinVerlaengert 0 value (j - off) b' jExpr
          have countEq : zaehleVerlaengert ((pre ++ (decl d0).code ++ tail).take out.pc) =
              zaehleVerlaengert ((pre ++ (decl d0).code ++ tail).take (off + i)) :=
            zaehleVerlaengert_take_gleich _ outGe hfree
          rw [countEq]
          dsimp only [d0]
          simp only [hb, Bool.false_eq_true, if_false, Nat.add_zero]
          exact le_rfl
        · have outPc : out.pc = off + i := by
            rw [hout, stopped, Rahmen.halt]
            exact rpc
          rw [outPc]
          simp only [hb, Bool.false_eq_true, if_false, Nat.add_zero]
          exact le_rfl
      · have hiD : i < (decl d0).code.length := by
          simpa only [d0, LaderDeclCode] using inside
        have iEq : i = (expr 0 value).code.length := by omega
        subst i
        have lastLookup : (decl d0).code[(expr 0 value).code.length]? =
            some (.bindeWert 0 written.type true) := by
          dsimp only [d0]
          simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero]
        have bEq : b = .bindeWert 0 written.type true :=
          Option.some.inj (lookup.symm.trans lastLookup)
        subst b
        have outPc : out.pc = off + (decl d0).code.length := by
          rw [hout]
          simp only [Befehl.auswerten, Rahmen.schreibe]
          rw [rpc, declLen]
          rw [Nat.add_assoc]
        have hn : off + (expr 0 value).code.length ≤ off + (decl d0).code.length := by omega
        have hTake : (pre ++ (decl d0).code ++ tail).take
            (off + (expr 0 value).code.length) =
            pre ++ (decl d0).code.take (expr 0 value).code.length := by
          calc
            (pre ++ (decl d0).code ++ tail).take (off + (expr 0 value).code.length) =
                ((pre ++ (decl d0).code ++ tail).take (off + (decl d0).code.length)).take
                  (off + (expr 0 value).code.length) := by
              rw [List.take_take, Nat.min_eq_left hn]
            _ = (pre ++ (decl d0).code).take (off + (expr 0 value).code.length) := by
              rw [show (pre ++ (decl d0).code ++ tail).take (off + (decl d0).code.length) =
                  pre ++ (decl d0).code by
                apply List.take_left'
                rw [List.length_append, hlen]]
            _ = pre ++ (decl d0).code.take (expr 0 value).code.length := by
              rw [← hlen]
              exact take_append_prefix pre (decl d0).code (by rw [declLen]; omega)
        have countPc : zaehleVerlaengert ((pre ++ (decl d0).code ++ tail).take
            (off + (expr 0 value).code.length)) = zaehleVerlaengert pre := by
          rw [hTake, zaehleVerlaengert_append]
          have hnull : zaehleVerlaengert ((decl d0).code.take (expr 0 value).code.length) = 0 := by
            apply zaehleVerlaengert_code_null
            apply ausdruckKeinVerlaengertPrefix
            intro j b' lk
            have hji : j < (expr 0 value).code.length := by
              have := (List.getElem?_eq_some_iff.mp lk).1
              simp only [List.length_take] at this
              omega
            have jDecl : (decl d0).code[j]? = some b' := by
              rw [← List.getElem?_take_of_lt hji]
              exact lk
            have declForm : (decl d0).code =
                (expr 0 value).code ++ [.bindeWert 0 written.type true] := by
              dsimp only [d0]
              rfl
            have jExpr : (expr 0 value).code[j]? = some b' := by
              rw [declForm, List.getElem?_append_left hji] at jDecl
              exact jDecl
            exact ausdruck_keinVerlaengert 0 value j b' jExpr
          rw [hnull, Nat.add_zero]
        have countOut : zaehleVerlaengert ((pre ++ (decl d0).code ++ tail).take out.pc) =
            zaehleVerlaengert pre + 1 := by
          rw [outPc]
          rw [show (pre ++ (decl d0).code ++ tail).take (off + (decl d0).code.length) =
              pre ++ (decl d0).code by
            apply List.take_left'
            rw [List.length_append, hlen]]
          rw [zaehleVerlaengert_append, decl_zaehleVerlaengert d0]
          dsimp only [d0]
          simp only [globaleDeklZahl]
        simp only [verlaengertGlobale, if_true]
        rw [countPc, countOut]
  | record exported cn fields valid distinct =>
      exact bandSchrittEinzel d0 pre tail hlen (by
        dsimp only [d0]
        simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton])
        inside lookup hout rpc
  | tagged exported cn first restMembers valid distinct =>
      exact bandSchrittEinzel d0 pre tail hlen (by
        dsimp only [d0]
        simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton])
        inside lookup hout rpc
  | table item =>
      exact bandSchrittEinzel d0 pre tail hlen (by
        dsimp only [d0]
        simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
          List.length_singleton]) inside lookup hout rpc
  | effectGroup item =>
      exact bandSchrittEinzel d0 pre tail hlen (by
        dsimp only [d0]
        simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton])
        inside lookup hout rpc
  | environment cn abi row secret =>
      exact bandSchrittEinzel d0 pre tail hlen (by
        dsimp only [d0]
        simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton])
        inside lookup hout rpc

theorem laderSpansUntergrenze : ∀ {before after : Scope} (tree : UnitBody before after)
    (off : Nat), ∀ sp ∈ LaderSpans tree off, off ≤ sp.1 := by
  intro before after tree
  induction tree with
  | done =>
      intro off sp mem
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> omega
  | step first rest ih =>
      intro off sp mem
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at mem
      rcases mem with rfl | mem
      · omega
      · have h := ih (off + (decl first).code.length) sp mem
        omega

end Gabbro.Core.Ast.InternalState
