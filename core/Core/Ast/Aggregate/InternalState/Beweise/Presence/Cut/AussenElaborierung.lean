/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/AussenElaborierung.lean
  Subject:   Outer-case helpers of the expression cut under elaboration: argument,
             option, call, narrow-failure and measure-prologue fragments are
             outer-safe with valid back edges. Statements, blocks and whole
             units are not covered here. No definition, model or pinned
             statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.AussenEigenschaft
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem spanGut.einzelOhneZiel (b : Befehl) :
    (CutFragment.einzel b).spanGut := CutFragment.spanGut.einzel b

private theorem hkR.einzel (b : Befehl) (hr : schnittRueckDistanz b 0) {a : CutFragment} :
    a.hkR (CutFragment.einzel b) :=
  CutFragment.hkR.vonKeinRueckAus (CutFragment.keinRueckAus.einzel b hr)

private theorem spanArgsCode_ganzInSpannen (slot : Nat) (args : List (TypedExpr scope)) :
    (spanArgsCode slot args).ganzInSpannen := by
  induction args generalizing slot with
  | nil => intro i cmd lookup; simp only [spanArgsCode, CutFragment.leer,
      List.getElem?_nil, reduceCtorEq] at lookup
  | cons arg args ih =>
      intro i cmd lookup
      simp only [spanArgsCode, CutFragment.code_anhaengen] at lookup
      by_cases hleft : i < (CutFragment.ausdruck slot arg.2).code.length
      · have inA : (CutFragment.ausdruck slot arg.2).code[i]? = some cmd :=
          (List.getElem?_append_left hleft).symm.trans lookup
        obtain ⟨s, hs, hstart, hstop⟩ := CutFragment.ganzInSpannen.ausdruck slot arg.2 i cmd inA
        exact ⟨s, by
          simp only [spanArgsCode, CutFragment.spans_anhaengen, List.mem_append]
          exact Or.inl hs, hstart, hstop⟩
      · let j := i - (CutFragment.ausdruck slot arg.2).code.length
        have ile : (CutFragment.ausdruck slot arg.2).code.length ≤ i := Nat.le_of_not_gt hleft
        have inB : (spanArgsCode (slot + 1) args).code[j]? = some cmd := by
          rw [List.getElem?_append_right ile] at lookup
          exact lookup
        obtain ⟨s', hs', hs, ht⟩ := ih (slot + 1) j cmd inB
        refine ⟨SpanEntry.verschiebe (CutFragment.ausdruck slot arg.2).code.length s', ?_, ?_, ?_⟩
        · simp only [spanArgsCode, CutFragment.spans_anhaengen, List.mem_append]
          exact Or.inr (List.mem_map.mpr ⟨s', hs', rfl⟩)
        · simp only [SpanEntry.verschiebe]; omega
        · simp only [SpanEntry.verschiebe]; omega

private theorem spanArgsCode_spanGut (slot : Nat) (args : List (TypedExpr scope)) :
    (spanArgsCode slot args).spanGut := by
  induction args generalizing slot with
  | nil => exact CutFragment.spanGut.leer
  | cons arg args ih =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck slot arg.2) (ih (slot + 1))
        (CutFragment.hkL.vonGanzInSpannen (CutFragment.ganzInSpannen.ausdruck slot arg.2))
        (CutFragment.hkR.vonGanzInSpannen (spanArgsCode_ganzInSpannen (slot + 1) args))


private theorem spanOptionCode_spanGut (slot : Nat) (value : OptionInitializer scope count) :
    (spanOptionCode slot value).spanGut := by
  cases value with
  | absent =>
      exact CutFragment.spanGut.anhaengen CutFragment.spanGut.leer
        (spanGut.einzelOhneZiel _)
        (CutFragment.hkL.vonLeerCode rfl)
        (hkR.einzel _ (by unfold optionInstruction; simp only [schnittRueckDistanz]))
  | present value fits =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck slot value)
        (spanGut.einzelOhneZiel _)
        (CutFragment.hkL.vonLeerSpannen rfl)
        (hkR.einzel _ (by unfold optionInstruction; simp only [schnittRueckDistanz]))


private theorem spanCallCode_spanGut (call : DirectCall scope) (bind : Option (Ty .value)) :
    (spanCallCode call bind).spanGut := by
  unfold spanCallCode
  exact CutFragment.spanGut.anhaengen
    (spanArgsCode_spanGut 0 call.args)
    (CutFragment.spanGut.einzel _)
    (CutFragment.hkL.vonLeerSpannen rfl)
    (hkR.einzel _ (by simp only [callInstruction, schnittRueckDistanz]))


private theorem spanNarrowFailure_spanGut (failure : NarrowFailure result scope) :
    (spanNarrowFailure failure).spanGut := by
  cases failure with
  | void _ =>
      exact spanGut.einzelOhneZiel _
  | value declared value fits =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck 0 value)
        (spanGut.einzelOhneZiel _)
        (CutFragment.hkL.vonLeerSpannen rfl)
        (hkR.einzel _ (by simp only [schnittRueckDistanz]))


private theorem spanMeasurePrologue_spanGut (m : Option (Measure scope)) :
    (spanMeasurePrologue m).spanGut := by
  cases m with
  | none => exact CutFragment.spanGut.leer
  | some m =>
      exact CutFragment.spanGut.anhaengen
        (CutFragment.spanGut.ausdruck 0 m.expression)
        (spanGut.einzelOhneZiel _)
        (CutFragment.hkL.vonLeerSpannen rfl)
        (hkR.einzel _ (by simp only [schnittRueckDistanz]))


end Gabbro.Core.Ast.InternalState
