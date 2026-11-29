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

private theorem spanGut.vonFragmentOhneZiel (f : Fragment)
    (hz : ∀ i cmd, f.code[i]? = some cmd → schnittSprungZiele cmd i = []) :
    (CutFragment.vonFragment f).spanGut := by
  refine ⟨CutFragment.aussen.vonFragment f, CutFragment.keinRueckAus.vonFragment f ?_⟩
  intro i cmd lookup
  have h := hz i cmd lookup
  cases cmd <;> simp only [schnittSprungZiele, List.cons_ne_nil, schnittRueckDistanz] at h ⊢
  case waehleVariante source name labels cases branches =>
    cases branches <;> simp only [List.map_nil, List.map_cons, List.cons_ne_nil] at h ⊢

private theorem spanGut.einzelOhneZiel (b : Befehl)
    (hz : schnittSprungZiele b 0 = []) : (CutFragment.einzel b).spanGut := by
  apply spanGut.vonFragmentOhneZiel ({ Fragment.leer with code := [b] } : Fragment)
  intro i cmd lookup
  cases i with
  | zero =>
      have : b = cmd := Option.some.inj (by simpa only [List.getElem?_cons_zero] using lookup)
      subst cmd
      exact hz
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
      reduceCtorEq] at lookup

private theorem spanArgsCode_spanGut (slot : Nat) (args : List (TypedExpr scope)) :
    (spanArgsCode slot args).spanGut := by
  induction args generalizing slot with
  | nil => exact CutFragment.spanGut.leer
  | cons arg args ih =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck slot arg.2) ih
        (CutFragment.hkL.vonGanzInSpannen (CutFragment.ganzInSpannen.ausdruck slot arg.2))

private theorem spanArgsCode_hkL (slot : Nat) (args : List (TypedExpr scope))
    {c : CutFragment} : (spanArgsCode slot args).hkL c := by
  induction args generalizing slot with
  | nil => exact CutFragment.hkL.vonLeerCode rfl
  | cons arg args ih =>
      exact CutFragment.hkL.anhaengen ih
        (CutFragment.hkL.vonGanzInSpannen (CutFragment.ganzInSpannen.ausdruck slot arg.2))

private theorem spanOptionCode_spanGut (slot : Nat) (value : OptionInitializer scope count) :
    (spanOptionCode slot value).spanGut := by
  cases value with
  | absent =>
      exact CutFragment.spanGut.anhaengen CutFragment.spanGut.leer
        (spanGut.einzelOhneZiel _ (by simp only [optionInstruction, schnittSprungZiele, List.not_mem_nil]))
        (CutFragment.hkL.vonLeerCode rfl)
  | present value _ =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck slot value)
        (spanGut.einzelOhneZiel _ (by simp only [optionInstruction, schnittSprungZiele, List.not_mem_nil]))
        (CutFragment.hkL.vonLeerSpannen rfl)

private theorem spanOptionCode_hkL (slot : Nat) (value : OptionInitializer scope count)
    {c : CutFragment} : (spanOptionCode slot value).hkL c := by
  cases value with
  | absent =>
      apply CutFragment.hkL.anhaengen
      · exact CutFragment.hkL.vonLeerCode rfl
      · exact CutFragment.hkL.vonKeinZiel (by
          intro i cmd lookup
          cases i with
          | zero =>
              have : optionInstruction slot (none : OptionInitializer scope count) = cmd := Option.some.inj
                (by simpa only [List.getElem?_cons_zero] using lookup)
              subst cmd
              simp only [optionInstruction, schnittSprungZiele, List.not_mem_nil]
          | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
              reduceCtorEq] at lookup)
  | present value _ =>
      exact CutFragment.hkL.anhaengen
        (CutFragment.hkL.vonGanzInSpannen (CutFragment.ganzInSpannen.ausdruck slot value))
        (CutFragment.hkL.vonKeinZiel (by
          intro i cmd lookup
          cases i with
          | zero =>
              have : optionInstruction slot (some value) = cmd := Option.some.inj
                (by simpa only [List.getElem?_cons_zero] using lookup)
              subst cmd
              simp only [optionInstruction, schnittSprungZiele, List.not_mem_nil]
          | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
              reduceCtorEq] at lookup))

private theorem spanCallCode_spanGut (call : DirectCall scope) (bind : Option (Ty .value)) :
    (spanCallCode call bind).spanGut := by
  unfold spanCallCode
  apply CutFragment.spanGut.anhaengen
  · exact spanArgsCode_spanGut 0 call.args
  · exact CutFragment.spanGut.einzel _ (by simp only [schnittRueckDistanz])
  · exact CutFragment.hkL.vonLeerSpannen rfl

private theorem spanCallCode_hkL (call : DirectCall scope) (bind : Option (Ty .value))
    {c : CutFragment} : (spanCallCode call bind).hkL c := by
  unfold spanCallCode
  apply CutFragment.hkL.anhaengen
  · exact spanArgsCode_hkL 0 call.args
  · exact CutFragment.hkL.vonKeinZiel (by
      intro i cmd lookup
      cases i with
      | zero =>
          have : callInstruction call bind = cmd := Option.some.inj
            (by simpa only [List.getElem?_cons_zero] using lookup)
          subst cmd
          simp only [schnittSprungZiele, List.not_mem_nil]
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
          reduceCtorEq] at lookup)

private theorem spanNarrowFailure_spanGut (failure : NarrowFailure result scope) :
    (spanNarrowFailure failure).spanGut := by
  cases failure with
  | void _ => exact spanGut.einzelOhneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil])
  | value expected _ payload _ =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck 0 payload)
        (spanGut.einzelOhneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
        (CutFragment.hkL.vonLeerSpannen rfl)

private theorem spanNarrowFailure_hkL (failure : NarrowFailure result scope)
    {c : CutFragment} : (spanNarrowFailure failure).hkL c := by
  cases failure with
  | void _ =>
      apply CutFragment.hkL.vonKeinZiel
      intro i cmd lookup
      cases i with
      | zero =>
          have : Befehl.rueckVoid = cmd := Option.some.inj
            (by simpa only [List.getElem?_cons_zero] using lookup)
          subst cmd
          simp only [schnittSprungZiele, List.not_mem_nil]
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
          reduceCtorEq] at lookup
  | value expected _ payload _ =>
      apply CutFragment.hkL.anhaengen
      · exact CutFragment.hkL.vonGanzInSpannen (CutFragment.ganzInSpannen.ausdruck 0 payload)
      · apply CutFragment.hkL.vonKeinZiel
        intro i cmd lookup
        cases i with
        | zero =>
            have : Befehl.zurueck 0 expected = cmd := Option.some.inj
              (by simpa only [List.getElem?_cons_zero] using lookup)
            subst cmd
            simp only [schnittSprungZiele, List.not_mem_nil]
        | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
            reduceCtorEq] at lookup

private theorem spanMeasurePrologue_spanGut (m : Option (Measure scope)) :
    (spanMeasurePrologue m).spanGut := by
  cases m with
  | none => exact CutFragment.spanGut.leer
  | some m =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck 0 m.expression)
        (spanGut.einzelOhneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
        (CutFragment.hkL.vonLeerSpannen rfl)

private theorem spanMeasurePrologue_hkL (m : Option (Measure scope))
    {c : CutFragment} : (spanMeasurePrologue m).hkL c := by
  cases m with
  | none => exact CutFragment.hkL.vonLeerCode rfl
  | some m =>
      apply CutFragment.hkL.anhaengen
      · exact CutFragment.hkL.vonGanzInSpannen (CutFragment.ganzInSpannen.ausdruck 0 m.expression)
      · apply CutFragment.hkL.vonKeinZiel
        intro i cmd lookup
        cases i with
        | zero =>
            have : Befehl.pruefeMass 0 = cmd := Option.some.inj
              (by simpa only [List.getElem?_cons_zero] using lookup)
            subst cmd
            simp only [schnittSprungZiele, List.not_mem_nil]
        | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
            reduceCtorEq] at lookup

end Gabbro.Core.Ast.InternalState
