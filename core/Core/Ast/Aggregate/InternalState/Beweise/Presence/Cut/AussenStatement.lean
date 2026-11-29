/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/AussenStatement.lean
  Subject:   Outer safety for the straight-line statement constructors: every
             jump of a command outside the expression spans emitted by such a
             statement stays outside every emitted span. No definition, model
             or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.AussenElaborierung
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem hkR.einzelOhneZiel (b : Befehl) (hz : schnittSprungZiele b 0 = [])
    {a : CutFragment} : a.hkR (CutFragment.einzel b) := by
  apply CutFragment.hkR.vonKeinZiel
  intro i cmd lookup
  cases i with
  | zero =>
      have : b = cmd := Option.some.inj
        (by simpa only [CutFragment.einzel, List.getElem?_cons_zero] using lookup)
      subst cmd
      exact hz
  | succ i => simp only [CutFragment.einzel, List.getElem?_cons_succ,
      List.getElem?_nil, reduceCtorEq] at lookup

private theorem gut.ausdruckDann (slot : Nat) {scope : Scope} {ty : Ty .value}
    (value : Expr scope ty) (b : Befehl) (hr : schnittRueckDistanz b 0) :
    ((CutFragment.ausdruck slot value).anhaengen (CutFragment.einzel b)).spanGut := by
  exact CutFragment.spanGut.anhaengen
    (CutFragment.spanGut.ausdruck slot value) (CutFragment.spanGut.einzel b)
    (CutFragment.hkL.vonLeerSpannen rfl)
    (CutFragment.hkR.vonKeinRueckAus (CutFragment.keinRueckAus.einzel b hr))

private theorem spanStmt_aussen (tree : Stmt result before after) :
    (spanStmt tree).spanGut := by
  refine Stmt.rec
    (motive_1 := fun before after tree => (spanStmt tree).spanGut)
    (motive_2 := fun before after tree => (spanBlock tree).spanGut)
    (motive_3 := fun before tree => (spanBracedBlock tree).spanGut)
    (motive_4 := fun scope allowed labels payloads arms =>
      (spanVariantArms arms).body.spanGut)
    ?letValue ?assignVar ?ret ?ite ?retVoid ?letMutable ?directCall ?bindDirect
    ?whileBounded ?forRange ?tupleBind ?assignField ?letMutableValue ?variantMatch
    ?letOption ?retOption ?letRegion ?forever ?access ?emit ?release ?narrowElse
    ?done ?step ?braced ?armsDone ?armsNullary ?armsPayload ?armsWildcard tree
  case letValue => intros; exact gut.ausdruckDann 0 _ _ (by simp only [schnittRueckDistanz])
  case assignVar => intros; exact gut.ausdruckDann 0 _ _ (by simp only [schnittRueckDistanz])
  case ret => intros; exact gut.ausdruckDann 0 _ _ (by simp only [schnittRueckDistanz])
  case ite => intros; exact CutFragment.spanGut.einzel _
  case retVoid => intros; exact CutFragment.spanGut.einzel _
  case letMutable => intros; exact gut.ausdruckDann 0 _ _ (by simp only [schnittRueckDistanz])
  case directCall => intros; exact spanCallCode_spanGut _ _
  case bindDirect =>
    intros
    exact CutFragment.spanGut.anhaengen (spanCallCode_spanGut _ _)
      (CutFragment.spanGut.einzel _)
      (CutFragment.hkL.vonLeerSpannen rfl)
      (hkR.einzelOhneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case whileBounded => intros; exact CutFragment.spanGut.einzel _
  case forRange => intros; exact CutFragment.spanGut.einzel _
  case tupleBind => intros; exact gut.ausdruckDann 0 _ _ (by simp only [schnittRueckDistanz])
  case assignField => intros; exact gut.ausdruckDann 0 _ _ (by simp only [schnittRueckDistanz])
  case letMutableValue => intros; exact gut.ausdruckDann 0 _ _ (by simp only [schnittRueckDistanz])
  case variantMatch => intros; exact CutFragment.spanGut.einzel _
  case letOption =>
    intros
    exact CutFragment.spanGut.anhaengen (spanOptionCode_spanGut 0 _)
      (CutFragment.spanGut.einzel _)
      (CutFragment.hkL.vonLeerSpannen rfl)
      (hkR.einzelOhneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case retOption =>
    intros
    exact CutFragment.spanGut.anhaengen (spanOptionCode_spanGut 0 _)
      (CutFragment.spanGut.einzel _)
      (CutFragment.hkL.vonLeerSpannen rfl)
      (hkR.einzelOhneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case letRegion => intros; exact CutFragment.spanGut.einzel _
  case forever => intros; exact CutFragment.spanGut.einzel _
  case access => intros; exact CutFragment.spanGut.einzel _
  case emit => intros; exact CutFragment.spanGut.einzel _
  case release => intros; exact CutFragment.spanGut.vonFragment _
  case narrowElse => intros; exact CutFragment.spanGut.einzel _
  case done => intros; exact CutFragment.spanGut.leer
  case step => intros; rename_i first next ihFirst ihNext
    exact CutFragment.spanGut.anhaengen ihFirst ihNext
      (CutFragment.hkL.vonLeerSpannen (by rfl))
      (by exact CutFragment.hkR.vonGanzInSpannen (by
        intro i cmd lookup
        simp only [spanBlock, CutFragment.leer, List.getElem?_nil,
          reduceCtorEq] at lookup))
  case braced => intros; rename_i body ihBody
    exact CutFragment.spanGut.anhaengen ihBody (CutFragment.spanGut.einzel _)
      (CutFragment.hkL.vonLeerSpannen rfl)
      (CutFragment.hkR.vonKeinRueckAus (CutFragment.keinRueckAus.einzel _
        (by simp only [schnittRueckDistanz])))
  case armsDone => intros; exact CutFragment.spanGut.leer
  case armsNullary => intros; exact CutFragment.spanGut.einzel _
  case armsPayload => intros; exact CutFragment.spanGut.einzel _
  case armsWildcard => intros; exact CutFragment.spanGut.einzel _

end Gabbro.Core.Ast.InternalState
