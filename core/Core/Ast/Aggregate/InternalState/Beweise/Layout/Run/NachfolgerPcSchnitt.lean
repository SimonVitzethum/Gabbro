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

private theorem springeWenn_pc (r : Rahmen) (src : Nat) (when : Bool) (distance : Nat) :
    r.pc + (if (r.temp src).bind alsBoolean = some when then distance else 1) ∈
      schnittSprungZiele (Befehl.springeWenn src when distance) r.pc ∪ {r.pc + 1} := by
  by_cases h : (r.temp src).bind alsBoolean = some when
  · simp only [h, if_true, schnittSprungZiele, List.mem_union, List.mem_singleton,
      List.mem_cons]
  · simp only [h, if_false, schnittSprungZiele, List.mem_union, List.mem_singleton,
      List.mem_cons]

theorem nachfolgerPcSchnitt : NachfolgerPcSchnittAussage := by
  intro b r live hcall hstop hmove
  cases b with
  | rufe .. | rueckVoid | zurueck .. | starte .. =>
      simp only [IstRufOderRueckkehr, Bool.true_eq_false] at hcall
  | springeWenn src when distance =>
      exact springeWenn_pc r src when distance
  | whileTest src exit handler =>
      simp only [Befehl.auswerten]
      split
      next test =>
        unfold Rahmen.pass
        split
        next hnot =>
          simp only [schnittSprungZiele, List.mem_union, List.mem_singleton, List.mem_cons]
        next htake =>
          split
          next n =>
            simp only [schnittSprungZiele, List.mem_union, List.mem_singleton, List.mem_cons]
            exact Or.inr rfl
          next => simp only [Rahmen.halt, reduceCtorEq] at hstop
      next => simp only [Rahmen.halt, reduceCtorEq] at hstop
  | forAnfang lower upper index skipEmpty shadowed missingHandler =>
      simp only [Befehl.auswerten, Id.run]
      split
      next a =>
        split
        next b =>
          by_cases hbad : (shadowed || (missingHandler && decide (a.zahl.wert < b.zahl.wert))) = true
          · simp only [hbad, if_true, Rahmen.halt, reduceCtorEq] at hstop
          · simp only [hbad, if_false]
            by_cases hle : b.zahl.wert ≤ a.zahl.wert
            · simp only [hle, if_true, schnittSprungZiele, List.mem_union,
                List.mem_singleton, List.mem_cons]
            · simp only [hle, if_false]
              split
              next initial =>
                simp only [schnittSprungZiele, List.mem_union, List.mem_singleton, List.mem_cons]
                exact Or.inr rfl
              next => simp only [Rahmen.halt, reduceCtorEq] at hstop
        next => simp only [Rahmen.halt, reduceCtorEq] at hstop
      next => simp only [Rahmen.halt, reduceCtorEq] at hstop
  | forTest exit handler =>
      simp only [Befehl.auswerten, Id.run]
      split
      next current =>
        split
        next upper =>
          unfold Rahmen.pass
          split
          next hnot =>
            simp only [schnittSprungZiele, List.mem_union, List.mem_singleton, List.mem_cons]
          next htake =>
            split
            next n =>
              simp only [schnittSprungZiele, List.mem_union, List.mem_singleton, List.mem_cons]
              exact Or.inr rfl
            next => simp only [Rahmen.halt, reduceCtorEq] at hstop
        next => simp only [Rahmen.halt, reduceCtorEq] at hstop
      next => simp only [Rahmen.halt, reduceCtorEq] at hstop
  | waehleVariante source name labels cases branches =>
      simp only [Befehl.auswerten, Id.run]
      split
      next value =>
        split
        next pair =>
          split
          next entry =>
            simp only [schnittSprungZiele, List.mem_union]
            exact List.mem_union.mpr (Or.inl (List.mem_map.mpr ⟨entry.1, entry.2, rfl⟩))
          next => simp only [Rahmen.halt, reduceCtorEq] at hstop
        next => simp only [Rahmen.halt, reduceCtorEq] at hstop
      next => simp only [Rahmen.halt, reduceCtorEq] at hstop
  | zugriff form =>
      cases form <;> simp only [Befehl.auswerten, Zugriffsform.uebertrag,
        Rahmen.bindeGelesen, Rahmen.weiter, Rahmen.schreibe,
        schnittSprungZiele, List.mem_union, List.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false, false_or] at hstop hmove ⊢
      split at hmove
      next hmatch => simp only [hmatch, if_true, Rahmen.bindeGelesen,
          Rahmen.schreibe, schnittSprungZiele, List.mem_union,
          List.mem_singleton, List.mem_cons] at hstop ⊢
        exact Or.inr rfl
      next hmatch => simp only [hmatch, if_false] at hmove
  | faden form =>
      cases form <;> simp only [Befehl.auswerten, Fadenform.uebertrag,
        Rahmen.bindeGelesen, Rahmen.weiter, Rahmen.schreibe, schnittSprungZiele,
        List.mem_union, List.mem_singleton, List.mem_cons, List.not_mem_nil,
        or_false, false_or] at hstop hmove ⊢
  | setzePasszahl src stelle =>
      simp only [Befehl.auswerten]
      split
      next value =>
        simp only [schnittSprungZiele, List.mem_union, List.mem_singleton, List.mem_cons]
        exact Or.inr rfl
      next => simp only [Rahmen.halt, reduceCtorEq] at hstop
  | pruefeMass src =>
      simp only [Befehl.auswerten, Id.run]
      split
      next name =>
        split
        next value =>
          by_cases hneg : value.zahl.wert < 0
          · simp only [hneg, if_true, Rahmen.halt, reduceCtorEq] at hstop
          · simp only [hneg, if_false]
            split
            next k =>
              split
              next old =>
                by_cases hge : value.zahl.wert.toNat ≥ old
                · simp only [hge, if_true, Rahmen.halt, reduceCtorEq] at hstop
                · simp only [hge, if_false, schnittSprungZiele, List.mem_union,
                    List.mem_singleton, List.mem_cons]
                  exact Or.inr rfl
              next => simp only [schnittSprungZiele, List.mem_union,
                  List.mem_singleton, List.mem_cons]
                exact Or.inr rfl
            next => simp only [schnittSprungZiele, List.mem_union,
                List.mem_singleton, List.mem_cons]
              exact Or.inr rfl
        next => simp only [Rahmen.halt, reduceCtorEq] at hstop
      next => simp only [Rahmen.halt, reduceCtorEq] at hstop
  | _ =>
      simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.weiter,
        Rahmen.installSchema, Rahmen.bindeRegion, Zugriffsform.uebertrag,
        Fadenform.uebertrag, Rahmen.bindeGelesen, schnittSprungZiele,
        List.mem_union, List.mem_singleton, List.mem_cons, List.not_mem_nil,
        or_false, false_or] at hstop hmove ⊢

end Gabbro.Core.Ast.InternalState
