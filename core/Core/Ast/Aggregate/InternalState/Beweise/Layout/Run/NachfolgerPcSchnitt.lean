/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/NachfolgerPcSchnitt.lean
  Subject:   The successor position of a non-call command that actually advances
             lies in the command's static target list or at its fall-through.
             The for-range setup skips an empty range and the definition header
             skips its body; both skips are static targets.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBodyZiele
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A duty: whenever a non-call/return command advances the program counter,
    its successor lies in the static target list or at the fall-through. The
    "advances" premise excludes a waiting access observation, which leaves the
    counter where it was and is trivial for the body invariant. -/
def NachfolgerPcSchnittAussage : Prop :=
  ∀ (b : Befehl) (r : Rahmen) (live : Nat → Bool),
    IstRufOderRueckkehr b = false →
    (b.auswerten r live).stopp = none →
    (b.auswerten r live).pc ≠ r.pc →
    (b.auswerten r live).pc ∈ schnittSprungZiele b r.pc ∪ {r.pc + 1}

theorem nachfolgerPcSchnitt : NachfolgerPcSchnittAussage := by
  intro b r live hcall hstop hmove
  cases b <;> simp only [IstRufOderRueckkehr, Bool.false_eq_true,
    Bool.true_eq_false] at hcall
  case zugriff form =>
      cases form
      case erwarte ziel region index erwartet typ modus =>
          by_cases hmatch : (0 : Int) = erwartet
          · simp only [Befehl.auswerten, Zugriffsform.uebertrag, hmatch, if_true,
              Rahmen.bindeGelesen, Rahmen.schreibe, Rahmen.halt, schnittSprungZiele,
              List.mem_union_iff, List.mem_singleton, reduceCtorEq] at hstop ⊢
            repeat' split at *
            all_goals first
              | exact Or.inr (List.mem_singleton_self _)
              | contradiction
          · simp only [Befehl.auswerten, Zugriffsform.uebertrag, hmatch, if_false] at hmove
            exact (hmove rfl).elim
      all_goals
        simp only [Befehl.auswerten, Zugriffsform.uebertrag, Rahmen.bindeGelesen,
          Rahmen.weiter, Rahmen.schreibe, Rahmen.halt, schnittSprungZiele,
          List.mem_union_iff, List.mem_singleton, reduceCtorEq] at hstop ⊢
        repeat' split at *
        all_goals first
          | exact Or.inr (List.mem_singleton_self _)
          | contradiction
  case faden form =>
      cases form <;> simp only [Befehl.auswerten, Fadenform.uebertrag,
        Rahmen.bindeGelesen, Rahmen.weiter, Rahmen.schreibe, Rahmen.halt,
        schnittSprungZiele, List.mem_union_iff, List.mem_singleton,
        reduceCtorEq] at hstop ⊢
      repeat' split at *
      all_goals first
        | exact Or.inr (List.mem_singleton_self _)
        | contradiction
  case waehleVariante source name labels cases branches =>
      rcases hval : (r.temp source).bind (wertAls (variantValueType name labels cases)) with _ | value
      · simp only [Befehl.auswerten, Id.run, hval, Rahmen.halt, reduceCtorEq] at hstop
      · rcases hbr : branches[(variantCase cases value).1]? with _ | entry
        · simp only [Befehl.auswerten, Id.run, hval, hbr, Rahmen.halt, reduceCtorEq] at hstop
        · obtain ⟨offset, bind⟩ := entry
          simp only [Befehl.auswerten, Id.run, hval, hbr, schnittSprungZiele,
            List.mem_union_iff, List.mem_map]
          exact Or.inl ⟨(offset, bind), List.mem_of_getElem? hbr, rfl⟩
  all_goals
    simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.weiter,
      Rahmen.installSchema, Rahmen.bindeRegion, Zugriffsform.uebertrag,
      Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.pass, Rahmen.setzeMass,
      schnittSprungZiele, Id.run, pure, Rahmen.halt, List.mem_union_iff, List.mem_singleton,
      List.mem_cons, List.not_mem_nil, or_false, false_or, true_or, or_true] at hstop hmove ⊢
    repeat' split at *
  all_goals
    (try simp only [List.mem_union_iff, Rahmen.halt, List.mem_cons, List.not_mem_nil, or_false, false_or, true_or, or_true, reduceCtorEq,
      eq_self_iff_true, id_eq] at hstop hmove ⊢) <;> first
      | exact List.mem_singleton_self _
      | exact Or.inr (List.mem_singleton_self _)
      | exact Or.inl (List.mem_singleton_self _)
      | exact List.mem_union_left _ (List.mem_singleton_self _)
      | exact List.mem_union_right _ (List.mem_singleton_self _)
      | omega
      | contradiction

end Gabbro.Core.Ast.InternalState
