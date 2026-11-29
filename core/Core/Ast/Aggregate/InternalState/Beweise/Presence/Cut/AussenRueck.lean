/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/AussenRueck.lean
  Subject:   Back-edge validity of fragments built by the span recursion. Every
             back edge of a completed fragment points at or after the start of
             the fragment that emits it. No definition, model or pinned statement
             changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.AussenElaborierung
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem keineRueck.leer : CutFragment.leer.keinRueckAus := CutFragment.keinRueckAus.leer

private theorem keineRueck.einzel (b : Befehl) (hr : schnittRueckDistanz b 0) :
    (CutFragment.einzel b).keinRueckAus := CutFragment.keinRueckAus.einzel b hr

private theorem keineRueck.ausdruck (slot : Nat) {scope : Scope} {ty : Ty .value}
    (tree : Expr scope ty) : (CutFragment.ausdruck slot tree).keinRueckAus :=
  CutFragment.keinRueckAus.ausdruck slot tree

private theorem keineRueck.anhaengen {a b : CutFragment}
    (ha : a.keinRueckAus) (hb : b.keinRueckAus) : (a.anhaengen b).keinRueckAus :=
  CutFragment.keinRueckAus.anhaengen ha hb

private theorem keineRueck.anhaengenEnde {a : CutFragment} {b : Befehl}
    (ha : a.keinRueckAus) (hd : schnittRueckDistanz b a.code.length) :
    (a.anhaengen (CutFragment.einzel b)).keinRueckAus := by
  intro i cmd lookup
  simp only [CutFragment.code_anhaengen] at lookup
  by_cases hleft : i < a.code.length
  · exact ha i cmd ((List.getElem?_append_left hleft).symm.trans lookup)
  · have ile : a.code.length ≤ i := Nat.le_of_not_gt hleft
    have hi : i < a.code.length + 1 := (List.getElem?_eq_some_iff.mp lookup).1
    have ieq : i = a.code.length := by omega
    subst i
    have eqcmd : b = cmd := Option.some.inj (by
      simpa only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] using lookup)
    subst cmd
    exact hd

private theorem keineRueck.vonFragment (f : Fragment)
    (h : ∀ i cmd, f.code[i]? = some cmd → schnittRueckDistanz cmd i) :
    (CutFragment.vonFragment f).keinRueckAus :=
  CutFragment.keinRueckAus.vonFragment f h

private theorem keineRueck.ausdruckOhneZiel (slot : Nat) {scope : Scope} {ty : Ty .value}
    (tree : Expr scope ty) : True := True.intro

private theorem spanArgsCode_keinRueck (slot : Nat) (args : List (TypedExpr scope)) :
    (spanArgsCode slot args).keinRueckAus := by
  induction args generalizing slot with
  | nil => exact keineRueck.leer
  | cons arg args ih => exact keineRueck.anhaengen (keineRueck.ausdruck slot arg.2) (ih (slot + 1))

private theorem spanOptionCode_keinRueck (slot : Nat) (value : OptionInitializer scope count) :
    (spanOptionCode slot value).keinRueckAus := by
  cases value with
  | absent =>
      exact keineRueck.anhaengen keineRueck.leer
        (keineRueck.einzel _ (by unfold optionInstruction; simp only [schnittRueckDistanz]))
  | present value fits =>
      exact keineRueck.anhaengen (keineRueck.ausdruck slot value)
        (keineRueck.einzel _ (by unfold optionInstruction; simp only [schnittRueckDistanz]))

private theorem spanCallCode_keinRueck (call : DirectCall scope) (bind : Option (Ty .value)) :
    (spanCallCode call bind).keinRueckAus := by
  unfold spanCallCode
  exact keineRueck.anhaengen (spanArgsCode_keinRueck 0 call.args)
    (keineRueck.einzel _ (by simp only [callInstruction, schnittRueckDistanz]))

private theorem spanNarrowFailure_keinRueck (failure : NarrowFailure result scope) :
    (spanNarrowFailure failure).keinRueckAus := by
  cases failure with
  | void _ => exact keineRueck.einzel _ (by simp only [schnittRueckDistanz])
  | value declared value fits =>
      exact keineRueck.anhaengen (keineRueck.ausdruck 0 value)
        (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))

private theorem spanMeasurePrologue_keinRueck (m : Option (Measure scope)) :
    (spanMeasurePrologue m).keinRueckAus := by
  cases m with
  | none => exact keineRueck.leer
  | some m => exact keineRueck.anhaengen (keineRueck.ausdruck 0 m.expression)
      (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))

private theorem spanAccessCode_keinRueck (form : Access before after) :
    (spanAccessCode form).keinRueckAus := by
  cases form <;> simp only [spanAccessCode] <;>
    repeat' first
      | exact keineRueck.anhaengen (keineRueck.ausdruck _ _) (keineRueck.ausdruck _ _)
      | exact keineRueck.anhaengen (keineRueck.anhaengen (keineRueck.ausdruck _ _) (keineRueck.ausdruck _ _))
          (keineRueck.vonFragment _ (by
            intro i cmd lookup; cases i <;> simp only [List.getElem?_cons_zero,
              List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup ⊢;
            simp only [schnittRueckDistanz]))
      | exact keineRueck.anhaengen (keineRueck.anhaengen (keineRueck.anhaengen
          (keineRueck.ausdruck _ _) (keineRueck.ausdruck _ _))
          (keineRueck.vonFragment _ (by
            intro i cmd lookup; cases i <;> simp only [List.getElem?_cons_zero,
              List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup ⊢;
            simp only [schnittRueckDistanz])))
          (keineRueck.vonFragment _ (by
            intro i cmd lookup; cases i <;> simp only [List.getElem?_cons_zero,
              List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup ⊢;
            simp only [schnittRueckDistanz]))
      | exact keineRueck.anhaengen (keineRueck.ausdruck _ _)
          (keineRueck.vonFragment _ (by
            intro i cmd lookup; cases i <;> simp only [List.getElem?_cons_zero,
              List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup ⊢;
            simp only [schnittRueckDistanz]))
      | exact keineRueck.anhaengen (keineRueck.ausdruck _ _)
          (keineRueck.vonFragment _ (by
            intro i cmd lookup; cases i <;> simp only [List.getElem?_cons_zero,
              List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup ⊢;
            simp only [schnittRueckDistanz]))

theorem spanStmt_keinRueck {result before after} (tree : Stmt result before after) :
    (spanStmt tree).keinRueckAus := by
  refine Stmt.rec
    (motive_1 := fun before after tree => (spanStmt tree).keinRueckAus)
    (motive_2 := fun before after tree => (spanBlock tree).keinRueckAus)
    (motive_3 := fun before tree => (spanBracedBlock tree).keinRueckAus)
    (motive_4 := fun scope allowed labels payloads arms =>
      (spanVariantArms arms).body.keinRueckAus)
    ?letValue ?assignVar ?ret ?ite ?retVoid ?letMutable ?directCall ?bindDirect
    ?whileBounded ?forRange ?tupleBind ?assignField ?letMutableValue ?variantMatch
    ?letOption ?retOption ?letRegion ?forever ?access ?emit ?release ?narrowElse
    ?done ?step ?braced ?armsDone ?armsNullary ?armsPayload ?armsWildcard tree
  case letValue => intros; exact keineRueck.anhaengen (keineRueck.ausdruck 0 _) (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case assignVar => intros; exact keineRueck.anhaengen (keineRueck.ausdruck 0 _) (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case ret => intros; exact keineRueck.anhaengen (keineRueck.ausdruck 0 _) (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case ite =>
    intros
    rename_i condition yes no ihYes ihNo
    exact keineRueck.anhaengen
      (keineRueck.anhaengen
        (keineRueck.anhaengen (keineRueck.ausdruck 0 condition)
          (keineRueck.einzel _ (by simp only [schnittRueckDistanz])))
        ihYes)
      (keineRueck.anhaengen
        (keineRueck.einzel _ (by simp only [schnittRueckDistanz])) ihNo)
  case retVoid => intros; exact keineRueck.einzel _ (by simp only [schnittRueckDistanz])
  case letMutable => intros; exact keineRueck.anhaengen (keineRueck.ausdruck 0 _) (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case directCall => intros; exact spanCallCode_keinRueck _ _
  case bindDirect =>
    intros
    exact keineRueck.anhaengen (spanCallCode_keinRueck _ _)
      (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case whileBounded =>
    intros
    rename_i condition bound staticBound nonnegative overflow handler body ih
    let left := ((((CutFragment.ausdruck 0 bound).anhaengen
      (CutFragment.einzel (.setzePasszahl 0 ((expr 0 condition).code.length + 1)))).anhaengen
      (CutFragment.ausdruck 0 condition)).anhaengen
      (CutFragment.einzel (whileInstruction condition (bracedBlock body) handler))).anhaengen
      (spanBracedBlock body)
    have hleft : left.keinRueckAus := by
      dsimp only [left]
      exact keineRueck.anhaengen
        (keineRueck.anhaengen
          (keineRueck.anhaengen
            (keineRueck.anhaengen (keineRueck.ausdruck 0 bound)
              (keineRueck.einzel _ (by simp only [schnittRueckDistanz])))
            (keineRueck.ausdruck 0 condition))
          (keineRueck.einzel _ (by simp only [schnittRueckDistanz])))
        ih
    have hd : schnittRueckDistanz
        (Befehl.zurueckSprung ((expr 0 condition).code.length +
          (spanBracedBlock body).code.length + 1)) left.code.length := by
      simp only [schnittRueckDistanz]
      dsimp only [left]
      simp only [CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      omega
    change (left.anhaengen (CutFragment.einzel (.zurueckSprung
      ((expr 0 condition).code.length + (spanBracedBlock body).code.length + 1)))).keinRueckAus
    exact keineRueck.anhaengenEnde hleft hd
  case forRange =>
    intros
    rename_i name ordinary lower upper static overflow body ih
    let endpoints := (CutFragment.ausdruck 0 lower).anhaengen (CutFragment.ausdruck 1 upper)
    let setup := CutFragment.einzel (Befehl.forAnfang 0 1 (rangeBinding name lower upper).type
      ((bracedBlock body).code.length + 4) (BracedBlock.rangeUses name body).1
      ((BracedBlock.rangeUses name body).2 && overflow.isNone))
    let branch := CutFragment.einzel (forInstruction (bracedBlock body) overflow)
    let left := ((endpoints.anhaengen setup).anhaengen branch).anhaengen (spanBracedBlock body)
    have hleft : left.keinRueckAus := by
      dsimp only [left, endpoints, setup, branch]
      exact keineRueck.anhaengen
        (keineRueck.anhaengen
          (keineRueck.anhaengen (keineRueck.ausdruck 0 _) (keineRueck.ausdruck 1 _))
          (keineRueck.einzel _ (by simp only [schnittRueckDistanz])))
        (keineRueck.anhaengen (keineRueck.einzel _ (by simp only [schnittRueckDistanz])) ih)
    have hd : schnittRueckDistanz
        (Befehl.forNaechster ((bracedBlock body).code.length + 1)
          (rangeBinding name lower upper).type) left.code.length := by
      simp only [schnittRueckDistanz]
      dsimp only [left, endpoints, setup, branch]
      rw [← spanBracedBlock_code body]
      simp only [CutFragment.code_anhaengen, CutFragment.ausdruck, CutFragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      omega
    have hmid := keineRueck.anhaengenEnde hleft hd
    change ((left.anhaengen (CutFragment.einzel (.forNaechster
      ((bracedBlock body).code.length + 1) (rangeBinding name lower upper).type))).anhaengen
      (CutFragment.einzel (.blockEnde 1))).keinRueckAus
    exact keineRueck.anhaengen hmid (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case tupleBind => intros; exact keineRueck.anhaengen (keineRueck.ausdruck 0 _) (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case assignField => intros; exact keineRueck.anhaengen (keineRueck.ausdruck 0 _) (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case letMutableValue => intros; exact keineRueck.anhaengen (keineRueck.ausdruck 0 _) (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case variantMatch =>
    intros
    rename_i value arms ih
    exact keineRueck.anhaengen
      (keineRueck.anhaengen (keineRueck.ausdruck 0 value)
        (keineRueck.einzel _ (by simp only [schnittRueckDistanz])))
      ih
  case letOption => intros; exact keineRueck.anhaengen (spanOptionCode_keinRueck 0 _) (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case retOption => intros; exact keineRueck.anhaengen (spanOptionCode_keinRueck 0 _) (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case letRegion => intros; exact keineRueck.einzel _ (by simp only [schnittRueckDistanz])
  case forever =>
    intros
    rename_i label body ih
    let pass := spanBracedBlock body
    have hd : schnittRueckDistanz (Befehl.zurueckSprung pass.code.length) pass.code.length := by
      simp only [schnittRueckDistanz]
    change (pass.anhaengen (CutFragment.einzel (.zurueckSprung pass.code.length))).keinRueckAus
    exact keineRueck.anhaengenEnde ih hd
  case access => intros; exact spanAccessCode_keinRueck _
  case emit => intros; exact keineRueck.einzel _ (by simp only [schnittRueckDistanz])
  case release => intros; exact keineRueck.vonFragment _ (by intro i cmd lookup; cases i <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup ⊢; simp only [schnittRueckDistanz])
  case narrowElse =>
    intros
    rename_i source visible lower upper nonnegative failure
    let test := CutFragment.vonFragment
      ({ Fragment.leer with code := narrowTest source.index lower upper
          (narrowFailureCode failure).code.length } : Fragment)
    have htest : test.keinRueckAus := by
      dsimp only [test]
      apply keineRueck.vonFragment
      intro i cmd lookup
      simp only [CutFragment.code_vonFragment] at lookup
      cases i with
      | zero =>
          have hz : schnittSprungZiele (narrowTest source.index lower upper
              (narrowFailureCode failure).code.length) 0 = [] := by rfl
          have := schnittRueckDistanz.vonKeinZiel0 hz
          simpa using this
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
          reduceCtorEq] at lookup
    exact keineRueck.anhaengen
      (keineRueck.anhaengen htest (spanNarrowFailure_keinRueck failure))
      (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case done => intros; exact keineRueck.leer
  case step => intros; rename_i first next ihFirst ihNext; exact keineRueck.anhaengen ihFirst ihNext
  case braced => intros; rename_i body ihBody; exact keineRueck.anhaengen ihBody (keineRueck.einzel _ (by simp only [schnittRueckDistanz]))
  case armsDone => intros; exact keineRueck.leer
  case armsNullary =>
    intros
    rename_i label caseName body tail bodyIH tailIH
    exact keineRueck.anhaengen bodyIH tailIH
  case armsPayload =>
    intros
    rename_i label binder ordinary body tail bodyIH tailIH
    exact keineRueck.anhaengen bodyIH tailIH
  case armsWildcard => intros; rename_i body nonempty shape bodyIH; exact bodyIH

end Gabbro.Core.Ast.InternalState
