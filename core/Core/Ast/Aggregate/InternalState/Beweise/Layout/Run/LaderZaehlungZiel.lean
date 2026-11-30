/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/LaderZaehlungZiel.lean
  Subject:   Static bound for the extension count after one loader command. A
             loader position either advances within a non-extending expression
             band, executes a single store-extending declaration instruction,
             or skips a function body. In each case the count at the successor
             grows by at most the one extension the command itself performs.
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

private theorem startePcOderName (name : Identifier) (r : Rahmen) :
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
  exact List.getElem?_take_of_lt (by
    have hi := (List.getElem?_eq_some_iff.mp lookup).1
    simp only [List.length_take] at hi ⊢
    omega) |>.symm.trans lookup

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
    | nil => simp only [List.length_nil] at hlenD; omega
    | cons c cs =>
        simp only [List.length_cons, List.length_nil, Nat.succ.injEq] at hlenD
        have hnil : cs = [] := by cases cs <;> simp_all
        subst cs
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
        subst b
        rfl
  have countPc : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take off) =
      zaehleVerlaengert pre := by
    rw [hlen]
    apply List.take_left
  have countOut : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take out.pc) =
      zaehleVerlaengert pre + (if verlaengertGlobale b then 1 else 0) := by
    rw [outPc, hlen, codeSingle]
    rw [show (pre ++ [b] ++ tail).take (pre.length + 1) = pre ++ [b] by
      rw [← List.append_assoc]
      apply List.take_left'
      simp only [List.length_cons, List.length_nil]]
    rw [zaehleVerlaengert_append]
    simp only [zaehleVerlaengert, List.take_nil, Nat.add_zero]
  rw [countPc, countOut]

private theorem bandSchritt {before after : Scope} (d : Decl before after)
    (pre tail : List Befehl) {off : Nat} (hlen : pre.length = off)
    {i : Nat} {b : Befehl} {r out : Rahmen}
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some b)
    (hout : out = b.auswerten r) (rpc : r.pc = off + i) :
    zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take out.pc) ≤
      zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take (off + i)) +
        (if verlaengertGlobale b then 1 else 0) := by
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects =>
      have hlen1 : (LaderDeclCode (Decl.function fn ordinary parameters result valid measure
          body distinct returns effects : Decl before before)).length = 1 := by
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
      have i0 : i = 0 := by omega
      subst i
      let head := functionInstruction before fn parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects)
      have headLookup : (decl (Decl.function fn ordinary parameters result valid measure
          body distinct returns effects : Decl before before)).code[0]? = some head := by
        simp only [head, decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.cons_append, List.getElem?_cons_zero]
      have bEq : b = head := Option.some.inj (lookup.symm.trans headLookup)
      subst b
      have codeLen : (decl (Decl.function fn ordinary parameters result valid measure
          body distinct returns effects : Decl before before)).code.length =
          (functionCode result measure body).code.length + 1 := by
        simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.length_cons, List.length_append, List.length_singleton, List.length_nil,
          Nat.zero_add]
      have outPc : out.pc = off + (functionCode result measure body).code.length + 1 := by
        rw [hout]
        simp only [Befehl.auswerten, head, functionInstruction, Fragment.functionHeader, Id.run]
        rw [rpc]
      have countPc : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take off) =
          zaehleVerlaengert pre := by rw [hlen]; apply List.take_left
      have countOut : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take out.pc) =
          zaehleVerlaengert pre := by
        rw [outPc, codeLen]
        rw [show (pre ++ (decl d).code ++ tail).take (off + (decl d).code.length) =
            pre ++ (decl d).code by
          rw [← List.append_assoc]
          apply List.take_left'
          simp only [List.length_append, hlen]]
        rw [zaehleVerlaengert_append]
        have hd : zaehleVerlaengert (decl d).code = 0 := by
          rw [decl_zaehleVerlaengert d]
          rfl
        rw [hd, Nat.add_zero]
      rw [countPc, countOut]
      simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
  | asyncFunction args =>
      have hlen1 : (LaderDeclCode (Decl.asyncFunction args : Decl before before)).length = 1 := by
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
      have i0 : i = 0 := by omega
      subst i
      let poll := asyncPollBody args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (functionCode args.1.result none args.1.body)
      let head := asyncFunctionHeader args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects) poll
      have headLookup : (decl (Decl.asyncFunction args : Decl before before)).code[0]? =
          some head := by
        simp only [head, poll, decl, Fragment.mitScope_code, asyncFunctionFragment,
          Fragment.anhaengen, Fragment.einzel, List.cons_append, List.getElem?_cons_zero]
      have bEq : b = head := Option.some.inj (lookup.symm.trans headLookup)
      subst b
      have codeLen : (decl (Decl.asyncFunction args : Decl before before)).code.length =
          poll.code.length + 1 := by
        simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, Fragment.anhaengen,
          Fragment.einzel, List.length_cons, List.length_append, List.length_singleton,
          List.length_nil, Nat.zero_add]
      have outPc : out.pc = off + poll.code.length + 1 := by
        rw [hout]
        simp only [Befehl.auswerten, head, asyncFunctionHeader, Fragment.functionHeader, Id.run]
        rw [rpc]
      have countPc : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take off) =
          zaehleVerlaengert pre := by rw [hlen]; apply List.take_left
      have countOut : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take out.pc) =
          zaehleVerlaengert pre := by
        rw [outPc, codeLen]
        rw [show (pre ++ (decl d).code ++ tail).take (off + (decl d).code.length) =
            pre ++ (decl d).code by
          rw [← List.append_assoc]
          apply List.take_left'
          simp only [List.length_append, hlen]]
        rw [zaehleVerlaengert_append]
        have hd : zaehleVerlaengert (decl d).code = 0 := by
          rw [decl_zaehleVerlaengert d]
          rfl
        rw [hd, Nat.add_zero]
      rw [countPc, countOut]
      simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
  | constant cn ordinary written valid value static fits =>
      have declLen : (decl (Decl.constant cn ordinary written valid value static fits
          : Decl before after)).code.length = (expr 0 value).code.length + 1 := by
        simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.length_append, List.length_singleton]
      by_cases within : i < (expr 0 value).code.length
      · have exprLookup : (expr 0 value).code[i]? = some b := by
          simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
            List.getElem?_append_left within] using lookup
        obtain ⟨_, stepAll⟩ := expr_ausdruckscode 0 value i b exprLookup
        have hb : verlaengertGlobale b = false :=
          ausdruck_keinVerlaengert 0 value i b exprLookup
        rcases stepAll r with adv | stopped
        · rcases adv with ⟨lt, upper, same⟩
          have outLe : out.pc ≤ off + (expr 0 value).code.length := by
            rw [hout, rpc]
            omega
          have outGe : off + i ≤ out.pc := by
            rw [hout, rpc]
            omega
          have hfree : ∀ j, off + i ≤ j → j < out.pc → ∀ b',
              (pre ++ (decl d).code ++ tail)[j]? = some b' → verlaengertGlobale b' = false := by
            intro j hjlo hjhi b' lk
            have jDecl : (decl d).code[j - off]? = some b' := by
              have lk' : (pre ++ ((decl d).code ++ tail))[j]? = some b' := by
                simpa only [List.append_assoc] using lk
              rw [List.getElem?_append_right (by rw [hlen]; omega)] at lk'
              simpa only [Nat.add_sub_cancel_left] using lk'
            have jExpr : (expr 0 value).code[j - off]? = some b' := by
              have ji : j - off < (expr 0 value).code.length := by omega
              simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
                List.getElem?_append_left ji] using jDecl
            exact ausdruck_keinVerlaengert 0 value (j - off) b' jExpr
          have countEq : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take out.pc) =
              zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take (off + i)) :=
            zaehleVerlaengert_take_gleich _ outGe hfree
          rw [countEq]
          simp only [hb, Bool.false_eq_true, if_false, Nat.add_zero]
        · have outPc : out.pc = off + i := by
            rw [hout, stopped, rpc]
          rw [outPc]
          simp only [hb, Bool.false_eq_true, if_false, Nat.add_zero]
      · have hiD : i < (decl d).code.length := by
          simpa only [LaderDeclCode] using inside
        have iEq : i = (expr 0 value).code.length := by omega
        subst i
        have lastLookup : (decl (Decl.constant cn ordinary written valid value static fits
            : Decl before after)).code[(expr 0 value).code.length]? =
            some (.bindeWert 0 written.type true) := by
          simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero]
        have bEq : b = .bindeWert 0 written.type true :=
          Option.some.inj (lookup.symm.trans lastLookup)
        subst b
        have outPc : out.pc = off + (expr 0 value).code.length + 1 := by
          rw [hout]
          simp only [Befehl.auswerten, Rahmen.schreibe]
          rw [rpc]
        have countPc : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take
            (off + (expr 0 value).code.length)) = zaehleVerlaengert pre := by
          rw [show (pre ++ (decl d).code ++ tail).take (off + (expr 0 value).code.length) =
              pre ++ (decl d).code.take (expr 0 value).code.length by
            rw [← List.append_assoc]
            apply List.take_left'
            simp only [List.length_append, hlen, declLen]]
          rw [zaehleVerlaengert_append]
          have hnull : zaehleVerlaengert ((decl d).code.take (expr 0 value).code.length) = 0 := by
            apply zaehleVerlaengert_code_null
            apply ausdruckKeinVerlaengertPrefix
            intro j b' lk
            have jExpr : (expr 0 value).code[j]? = some b' := by
              simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
                List.getElem?_append_left ((List.getElem?_eq_some_iff.mp lk).1)] using lk
            exact ausdruck_keinVerlaengert 0 value j b' jExpr
          rw [hnull, Nat.add_zero]
        have countOut : zaehleVerlaengert ((pre ++ (decl d).code ++ tail).take out.pc) =
            zaehleVerlaengert pre + 1 := by
          rw [outPc, declLen]
          rw [show (pre ++ (decl d).code ++ tail).take (off + (decl d).code.length) =
              pre ++ (decl d).code by
            rw [← List.append_assoc]
            apply List.take_left'
            simp only [List.length_append, hlen]]
          rw [zaehleVerlaengert_append, decl_zaehleVerlaengert d]
          simp only [globaleDeklZahl]
        rw [countPc, countOut]
        simp only [verlaengertGlobale, if_true]
  | record exported cn fields valid distinct =>
      apply bandSchrittEinzel d pre tail hlen inside lookup hout rpc
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
  | tagged exported cn first tail valid distinct =>
      apply bandSchrittEinzel d pre tail hlen inside lookup hout rpc
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
  | table item =>
      apply bandSchrittEinzel d pre tail hlen inside lookup hout rpc
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.length_singleton]
  | effectGroup item =>
      apply bandSchrittEinzel d pre tail hlen inside lookup hout rpc
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]
  | environment cn abi row secret =>
      apply bandSchrittEinzel d pre tail hlen inside lookup hout rpc
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_singleton]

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
        subst pc
        have lk : [Befehl.starte mainName, Befehl.ende][0]? = some b := by
          simpa only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] using lookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lk
        subst b
        rcases startePcOderName mainName r with hp | hf
        · have outPc : out.pc = (unitBody vor).code.length := by rw [hout, hp, rpc]
          rw [outPc]
          simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
        · rw [hout] at outfun
          exact (hf.symm.trans outfun).elim
      · have pcEq : pc = (unitBody vor).code.length + 1 := by omega
        subst pc
        have hle : (unitBody vor).code.length ≤ (unitBody vor).code.length + 1 := Nat.le_succ _
        rw [List.getElem?_append_right hle] at lookup
        have idx : (unitBody vor).code.length + 1 - (unitBody vor).code.length = 1 := by omega
        rw [idx] at lookup
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at lookup
        subst b
        have outPc : out.pc = (unitBody vor).code.length + 1 := by
          rw [hout]
          simp only [Befehl.auswerten]
          rw [rpc]
        rw [outPc]
        simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
  | @step before middle after first rest ih =>
      intro vor pc b r out hoff lookup here hout rpc outfun
      simp only [unitBody, Fragment.anhaengen] at lookup ⊢
      rcases here with ⟨sp, spMem, spLo, spHi⟩
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        have inside : pc - (unitBody vor).code.length < (LaderDeclCode first).length := by omega
        have declLookup : (decl first).code[pc - (unitBody vor).code.length]? = some b := by
          have lookup1 : (((unitBody vor).code ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some b := by simpa only [List.append_assoc] using lookup
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right (by simpa only using hoff)] at lookup1
          simpa only [Nat.add_sub_cancel_left] using lookup1
        have result := bandSchritt first (unitBody vor).code
          ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]) rfl
          inside declLookup hout (by omega : r.pc = (unitBody vor).code.length +
            (pc - (unitBody vor).code.length))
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
          omega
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
    (by simp only [List.length_nil]; exact Nat.zero_le pc)
    (by simpa only [hnil, List.nil_append] using head)
    (by simpa only [hnil, List.length_nil] using here') hout rpc outfun
  simpa only [hnil, List.nil_append] using result

end Gabbro.Core.Ast.InternalState
