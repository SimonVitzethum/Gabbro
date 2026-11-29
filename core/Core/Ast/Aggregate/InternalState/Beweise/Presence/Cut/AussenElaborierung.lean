/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/AussenElaborierung.lean
  Subject:   The outer case of the expression cut carried through elaboration:
             every fragment built by the span recursion is outer-safe and has
             valid back edges. No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.AussenEigenschaft
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem schnittRueckDistanz.vonKeinZiel0 {b : Befehl}
    (h : schnittSprungZiele b 0 = []) : schnittRueckDistanz b 0 := by
  cases b <;> simp only [schnittSprungZiele, schnittRueckDistanz, List.cons_ne_nil] at h ⊢

private theorem spanGut.einzelOhneZiel (b : Befehl) (hz : schnittSprungZiele b 0 = []) :
    (CutFragment.einzel b).spanGut :=
  ⟨CutFragment.aussen.einzel b,
    CutFragment.keinRueckAus.einzel b (schnittRueckDistanz.vonKeinZiel0 hz)⟩

private theorem hkL.einzelOhneZiel (b : Befehl) (hz : schnittSprungZiele b 0 = [])
    {c : CutFragment} : (CutFragment.einzel b).hkL c := by
  apply CutFragment.hkL.vonKeinZiel
  intro i cmd lookup
  cases i with
  | zero =>
      have : b = cmd := Option.some.inj
        (by simpa only [CutFragment.einzel, List.getElem?_cons_zero] using lookup)
      subst cmd
      exact hz
  | succ i => simp only [CutFragment.einzel, List.getElem?_cons_succ,
      List.getElem?_nil, reduceCtorEq] at lookup

private theorem spanArgsCode_spanGut (slot : Nat) (args : List (TypedExpr scope)) :
    (spanArgsCode slot args).spanGut := by
  induction args generalizing slot with
  | nil => exact CutFragment.spanGut.leer
  | cons arg args ih =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck slot arg.2) (ih (slot + 1))
        (CutFragment.hkL.vonGanzInSpannen (CutFragment.ganzInSpannen.ausdruck slot arg.2))


private theorem optionInstruction_keinZiel (slot : Nat) (value : OptionInitializer scope count) :
    schnittSprungZiele (optionInstruction slot value) 0 = [] := by
  cases value <;> rfl

private theorem callInstruction_rueck (call : DirectCall scope) (bind : Option (Ty .value)) :
    schnittRueckDistanz (callInstruction call bind) 0 := by
  simp only [callInstruction, schnittRueckDistanz]

private theorem spanOptionCode_spanGut (slot : Nat) (value : OptionInitializer scope count) :
    (spanOptionCode slot value).spanGut := by
  cases value with
  | absent =>
      exact CutFragment.spanGut.anhaengen CutFragment.spanGut.leer
        (spanGut.einzelOhneZiel _ (optionInstruction_keinZiel slot .absent))
        (CutFragment.hkL.vonLeerCode rfl)
  | present value fits =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck slot value)
        (spanGut.einzelOhneZiel _ (optionInstruction_keinZiel slot (.present value fits)))
        (CutFragment.hkL.vonLeerSpannen rfl)


private theorem spanCallCode_spanGut (call : DirectCall scope) (bind : Option (Ty .value)) :
    (spanCallCode call bind).spanGut := by
  unfold spanCallCode
  exact CutFragment.spanGut.anhaengen
    (spanArgsCode_spanGut 0 call.args)
    (CutFragment.spanGut.einzel _ (callInstruction_rueck call bind))
    (CutFragment.hkL.vonLeerSpannen rfl)


private theorem spanNarrowFailure_spanGut (failure : NarrowFailure result scope) :
    (spanNarrowFailure failure).spanGut := by
  cases failure with
  | void _ =>
      exact spanGut.einzelOhneZiel _ (by rfl)
  | value declared value fits =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck 0 value)
        (spanGut.einzelOhneZiel _ (by rfl))
        (CutFragment.hkL.vonLeerSpannen rfl)


private theorem spanMeasurePrologue_spanGut (m : Option (Measure scope)) :
    (spanMeasurePrologue m).spanGut := by
  cases m with
  | none => exact CutFragment.spanGut.leer
  | some m =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck 0 m.expression)
        (spanGut.einzelOhneZiel _ (by rfl))
        (CutFragment.hkL.vonLeerSpannen rfl)


end Gabbro.Core.Ast.InternalState
