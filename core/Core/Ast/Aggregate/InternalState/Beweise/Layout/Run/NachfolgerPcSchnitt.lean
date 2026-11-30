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

private theorem mem_union_singleton_probe (l : List Nat) (x : Nat) : x ∈ l ∪ {x} := by
  simp only [List.mem_union_iff, List.mem_singleton, or_true]

set_option maxHeartbeats 800000 in
theorem nachfolgerPcSchnitt : NachfolgerPcSchnittAussage := by
  intro b r live hcall hstop hmove
  cases b <;> simp only [IstRufOderRueckkehr, Bool.false_eq_true,
    Bool.true_eq_false] at hcall
  all_goals
    simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.weiter,
      Rahmen.installSchema, Rahmen.bindeRegion, Zugriffsform.uebertrag,
      Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.pass, Rahmen.setzeMass,
      schnittSprungZiele, Id.run, List.mem_union_iff, List.mem_singleton,
      List.mem_cons, List.not_mem_nil, or_false, false_or, true_or, or_true] at hstop hmove ⊢
    repeat' first
      | split at hstop
      | split at hmove
      | split at ⊢
  all_goals
    try simp only [List.mem_union_iff, List.mem_singleton, List.mem_cons,
      List.not_mem_nil, Multiset.mem_union, Multiset.mem_singleton, Multiset.mem_coe,
      Set.mem_singleton_iff, Finset.mem_singleton, Finset.mem_union,
      or_false, false_or, true_or, or_true,
      eq_self_iff_true, id_eq] at hstop hmove ⊢

end Gabbro.Core.Ast.InternalState
