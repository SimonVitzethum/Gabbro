/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/ActivationInBodyAuswerten.lean
  Subject:   Step-level transport of the frame body invariant across command
              evaluation, calls, returns and access/lifecycle transfers.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.ActivationInBodyTransport
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionHasContinuation
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.NachfolgerPcSchnitt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunftLauf
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.Lage.ImRumpfWeiter
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- The function named by a successful lookup equals the requested name. -/
private theorem finde_name {funktionen : List Funktion} {name : Identifier} {f : Funktion}
    (h : Funktion.finde funktionen name = some f) : f.name = name := by
  unfold Funktion.finde at h
  exact Subtype.ext (beq_iff_eq.mp (List.find?_some
    (p := fun (g : Funktion) => g.name.val == name.val) h))

private theorem finde_mem {funktionen : List Funktion} {name : Identifier} {f : Funktion}
    (h : Funktion.finde funktionen name = some f) : f ∈ funktionen := by
  unfold Funktion.finde at h
  exact List.mem_of_find?_eq_some h

/-- A successful call activates the callee at its entry and saves the caller's
    successor; a refusal keeps the acting frame's body invariant. -/
private theorem ActivationInBodyRuf (u : Ast.Unit) {r : Rahmen} {b : Befehl}
    (head : (programm u).code[r.pc]? = some b)
    (bNotReturn : b ≠ Befehl.rueckVoid)
    (herkunft : FunktionenHerkunft u r) (ok : ActivationInBody u r)
    (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value)) :
    ActivationInBody u (r.ruf name args bind) := by
  have hpure (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
  unfold Rahmen.ruf
  cases hc : Funktion.finde r.funktionen name with
  | none =>
      simp only [hc, Id.run, Rahmen.halt]
      exact ActivationInBody.halt u ok _
  | some callee =>
      simp only [hc, Id.run]
      cases ha : r.rufArgumente 0 args callee.parameter with
      | none =>
          simp only [ha, Rahmen.halt]
          exact ActivationInBody.halt u ok _
      | some values =>
          simp only [ha]
          cases hbind : bind with
          | none =>
              simp only [hbind, Id.run]
              split
              · simp only [Rahmen.halt]
                exact ActivationInBody.halt u ok _
              · rename_i hcond
                have hcalleeName : callee.name = name := finde_name hc
                have hcalleeMem : callee ∈ r.funktionen := finde_mem hc
                have entry := ImRumpfVon_eintritt u herkunft hcalleeMem hcalleeName
                constructor
                · intro fname hfun
                  have hfnameEq : name = fname := Option.some.inj (by
                    simpa only [hpure] using hfun)
                  simpa only [hpure, hfnameEq] using entry
                · intro k mem fname hfun
                  simp only [hpure, List.mem_cons] at mem
                  rcases mem with rfl | mem
                  · have hnamed : r.funktion = some fname := by
                      simpa only [KontVonRuf] using hfun
                    exact ImRumpfVon.weiter (ok.1 fname hnamed) head bNotReturn
                  · exact ok.2 k mem fname hfun
          | some target =>
              simp only [hbind, Id.run]
              cases hres : callee.result with
              | none =>
                  simp only [hres, Rahmen.halt]
                  exact ActivationInBody.halt u ok _
              | some source =>
                  simp only [hres]
                  split
                  · simp only [Rahmen.halt]
                    exact ActivationInBody.halt u ok _
                  · split
                    · simp only [Rahmen.halt]
                      exact ActivationInBody.halt u ok _
                    · rename_i hcond1 hcond2
                      have hcalleeName : callee.name = name := finde_name hc
                      have hcalleeMem : callee ∈ r.funktionen := finde_mem hc
                      have entry := ImRumpfVon_eintritt u herkunft hcalleeMem hcalleeName
                      constructor
                      · intro fname hfun
                        have hfnameEq : name = fname := Option.some.inj (by
                          simpa only [hpure] using hfun)
                        simpa only [hpure, hfnameEq] using entry
                      · intro k mem fname hfun
                        simp only [hpure, List.mem_cons] at mem
                        rcases mem with rfl | mem
                        · have hnamed : r.funktion = some fname := by
                            simpa only [KontVonRuf] using hfun
                          exact ImRumpfVon.weiter (ok.1 fname hnamed) head bNotReturn
                        · exact ok.2 k mem fname hfun

/-- A return restores one saved continuation; the body invariant was already
    carried by the saved stack. An active caller without a continuation is
    excluded by the continuation discipline. -/
private theorem ActivationInBodyRueckkehr (u : Ast.Unit) {r : Rahmen}
    (ok : ActivationInBody u r) (fhc : FunctionHasContinuation r)
    (value : Option Dynamisch) : ActivationInBody u (r.rueckkehr value) := by
  unfold Rahmen.rueckkehr
  cases hstack : r.fortsetzungen with
  | nil =>
      constructor
      · intro name hnamed
        exact (fhc.1 name hnamed hstack).elim
      · intro k mem name hnamed
        simp only [hstack] at mem
        cases mem
  | cons k stack =>
      simp only [hstack]
      have khmem : k ∈ r.fortsetzungen := by
        rw [hstack]
        exact List.mem_cons_self
      constructor
      · intro name hnamed
        simpa only [hstack] using ok.2 k khmem name hnamed
      · intro k' mem name hnamed
        exact ok.2 k' (by
          rw [hstack]
          exact List.mem_cons_of_mem k mem) name hnamed

/-- The body invariant transports across every command evaluation. -/
theorem ActivationInBodyAuswerten (u : Ast.Unit) {r : Rahmen} {b : Befehl}
    {live : Nat → Bool} (head : (programm u).code[r.pc]? = some b)
    (rStopp : r.stopp = none)
    (herkunft : FunktionenHerkunft u r) (fhc : FunctionHasContinuation r)
    (ok : ActivationInBody u r) : ActivationInBody u (b.auswerten r live) := by
  by_cases hcall : IstRufOderRueckkehr b = true
  · cases b with
    | rufe name args bind =>
        simpa only [Befehl.auswerten, Id.run] using
          ActivationInBodyRuf u head (by intro h; cases h) herkunft ok name args bind
    | starte name =>
        unfold Befehl.auswerten
        dsimp only
        have hpure (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
        simp only [Id.run, hpure, Rahmen.halt]
        repeat' first | exact ActivationInBody.halt u ok _ | split
        all_goals
          rename_i entry hEntry
          have hfEq := eintrittArgumente_funktion r _ entry hEntry
          have hsEq := eintrittArgumente_fortsetzungen r _ entry hEntry
          have hfsEq : entry.funktionen = r.funktionen := by
            unfold Rahmen.eintrittArgumente at hEntry
            split at hEntry
            · cases hEntry
              rfl
            · split at hEntry
              · cases hEntry
                rfl
              · cases hEntry
          have hpcEq : entry.pc = r.pc := by
            unfold Rahmen.eintrittArgumente at hEntry
            split at hEntry
            · cases hEntry
              rfl
            · split at hEntry
              · cases hEntry
                rfl
              · cases hEntry
          have headEntry : (programm u).code[entry.pc]? = some (Befehl.starte name) := by
            rw [hpcEq]
            exact head
          have okEntry : ActivationInBody u entry := by
            constructor
            · intro fname hnamed
              rw [hfEq] at hnamed
              rw [hpcEq]
              exact ImRumpfVonMitFunktionen (ok.1 fname hnamed) (by
                intro f mem
                rw [hfsEq]
                exact mem)
            · intro k mem fname hnamed
              rw [hsEq] at mem
              exact ImRumpfVonMitFunktionen (ok.2 k mem fname hnamed) (by
                intro f mem'
                rw [hfsEq]
                exact mem')
          have herkunftEntry : FunktionenHerkunft u entry := by
            intro f mem
            apply herkunft f
            rw [hfsEq] at mem
            exact mem
          exact ActivationInBodyRuf u headEntry (by intro h; cases h)
            herkunftEntry okEntry name _ _
    | zurueck src target =>
        simpa only [Befehl.auswerten, Id.run] using
          ActivationInBodyRueckkehr u ok fhc ((r.temp src).bind (wertIn target))
    | rueckVoid =>
        simpa only [Befehl.auswerten, Id.run] using ActivationInBodyRueckkehr u ok fhc none
    | _ => simp only [IstRufOderRueckkehr, reduceCtorEq] at hcall
  · have hcallFalse : IstRufOderRueckkehr b = false := by
      cases hval : IstRufOderRueckkehr b
      · rfl
      · exact (hcall hval).elim
    have hf := funktion_auswerten b r live hcallFalse
    have hs := fortsetzungen_auswerten b r live hcallFalse
    have hfsSub : ∀ f ∈ r.funktionen, f ∈ (b.auswerten r live).funktionen := by
      intro f mem
      rw [funktionen_auswerten]
      cases b with
      | definiere name ps res g skip m calls eff =>
          simp only [List.mem_cons]
          exact Or.inr mem
      | _ => simpa only using mem
    constructor
    · intro name hnamed
      rw [hf] at hnamed
      have inBody := ok.1 name hnamed
      by_cases hEqPc : (b.auswerten r live).pc = r.pc
      · rw [hEqPc]
        exact ImRumpfVonMitFunktionen inBody hfsSub
      · by_cases hstop : (b.auswerten r live).stopp = none
        · have nxt := nachfolgerPcSchnitt b r live hcallFalse hstop hEqPc
          simp only [List.mem_union_iff, List.mem_singleton] at nxt
          rcases nxt with ht | hplus
          · have jumped := ImRumpfVonSprung u inBody head ht
            exact ImRumpfVonMitFunktionen jumped hfsSub
          · have hplusEq : (b.auswerten r live).pc = r.pc + 1 :=
              List.mem_singleton.mp hplus
            have notReturn : b ≠ Befehl.rueckVoid := by
              intro heq
              subst b
              simp only [IstRufOderRueckkehr] at hcallFalse
              cases hcallFalse
            have weiter := ImRumpfVon.weiter inBody head notReturn
            rw [hplusEq]
            exact ImRumpfVonMitFunktionen weiter hfsSub
        · have pcEq := auswerten_stopp_pc b r live hcallFalse rStopp hstop
          exact (hEqPc pcEq).elim
    · intro k mem name hnamed
      rw [hs] at mem
      exact ImRumpfVonMitFunktionen (ok.2 k mem name hnamed) hfsSub

/-- A value-binding transfer keeps the named pointer in the body: it either
    advances by one or halts without moving. -/
private theorem ImRumpfVonNachBinden (u : Ast.Unit) {r : Rahmen} {name : Identifier}
    {b : Befehl} (ok : ImRumpfVon u r.funktionen name r.pc)
    (head : (programm u).code[r.pc]? = some b) (notReturn : b ≠ Befehl.rueckVoid)
    (ziel : Nat) (typ : Ty .value) (v : Int) :
    ImRumpfVon u (r.bindeGelesen ziel typ v).funktionen name
      (r.bindeGelesen ziel typ v).pc := by
  unfold Rahmen.bindeGelesen
  split
  · simp only [Rahmen.schreibe]
    exact ImRumpfVonMitFunktionen (ImRumpfVon.weiter ok head notReturn) (by
      intro f mem
      exact mem)
  · simp only [Rahmen.halt]
    exact ok

/-- The body invariant transports across the frame transfer of an instruction. -/
theorem ActivationInBodyUebertrag (u : Ast.Unit) {r : Rahmen} {b : Befehl}
    {live : Nat → Bool} {v : Int} (head : (programm u).code[r.pc]? = some b)
    (rStopp : r.stopp = none)
    (herkunft : FunktionenHerkunft u r) (fhc : FunctionHasContinuation r)
    (ok : ActivationInBody u r) : ActivationInBody u (b.uebertrag r live v) := by
  cases b with
  | zugriff z =>
      simp only [Befehl.uebertrag] at *
      have hf := funktion_zugriff z r v
      have hs := (Zugriffsform.uebertrag_lokal z r v).1
      have hfs : (z.uebertrag r v).funktionen = r.funktionen := by
        cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
          repeat' first | rfl | split
      constructor
      · intro name hnamed
        rw [hf] at hnamed
        have inBody := ok.1 name hnamed
        cases z with
        | erwarte ziel region index erwartet typ modus =>
            simp only [Zugriffsform.uebertrag]
            split
            · exact ImRumpfVonNachBinden u inBody head (by intro h; cases h) ziel typ v
            · exact inBody
        | lade ziel region index typ modus =>
            exact ImRumpfVonNachBinden u inBody head (by intro h; cases h) ziel typ v
        | tausche ziel region index quelle typ modus =>
            exact ImRumpfVonNachBinden u inBody head (by intro h; cases h) ziel typ v
        | vergleicheTausche ziel region index erwartet neu typ modus =>
            exact ImRumpfVonNachBinden u inBody head (by intro h; cases h) ziel typ v
        | holeUndAddiere ziel region index betrag typ modus =>
            exact ImRumpfVonNachBinden u inBody head (by intro h; cases h) ziel typ v
        | speichere region index quelle modus =>
            simp only [Zugriffsform.uebertrag, Rahmen.weiter]
            exact ImRumpfVonMitFunktionen (ImRumpfVon.weiter inBody head (by intro h; cases h)) (by
              intro f mem
              exact mem)
        | veroeffentliche region index quelle modus =>
            simp only [Zugriffsform.uebertrag, Rahmen.weiter]
            exact ImRumpfVonMitFunktionen (ImRumpfVon.weiter inBody head (by intro h; cases h)) (by
              intro f mem
              exact mem)
        | zaun modus =>
            simp only [Zugriffsform.uebertrag, Rahmen.weiter]
            exact ImRumpfVonMitFunktionen (ImRumpfVon.weiter inBody head (by intro h; cases h)) (by
              intro f mem
              exact mem)
      · intro k mem name hnamed
        rw [hs] at mem
        exact ImRumpfVonMitFunktionen (ok.2 k mem name hnamed) (by
          intro f mem'
          rw [hfs]
          exact mem')
  | faden z =>
      simp only [Befehl.uebertrag] at *
      have hf := funktion_faden z r v
      have hs := (Fadenform.uebertrag_lokal z r v).1
      have hfs : (z.uebertrag r v).funktionen = r.funktionen := by
        cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
          repeat' first | rfl | split
      constructor
      · intro name hnamed
        rw [hf] at hnamed
        have inBody := ok.1 name hnamed
        cases z with
        | beende quelle =>
            simpa only [Fadenform.uebertrag] using inBody
        | starte ziel eintritt typ uebergabe =>
            exact ImRumpfVonNachBinden u inBody head (by intro h; cases h) ziel typ v
        | verbinde ziel kind typ =>
            exact ImRumpfVonNachBinden u inBody head (by intro h; cases h) ziel typ v
        | wechsle kern kind =>
            simp only [Fadenform.uebertrag, Rahmen.weiter]
            exact ImRumpfVonMitFunktionen (ImRumpfVon.weiter inBody head (by intro h; cases h)) (by
              intro f mem
              exact mem)
        | kernStart kern kind =>
            simp only [Fadenform.uebertrag, Rahmen.weiter]
            exact ImRumpfVonMitFunktionen (ImRumpfVon.weiter inBody head (by intro h; cases h)) (by
              intro f mem
              exact mem)
      · intro k mem name hnamed
        rw [hs] at mem
        exact ImRumpfVonMitFunktionen (ok.2 k mem name hnamed) (by
          intro f mem'
          rw [hfs]
          exact mem')
  | _ =>
      simpa only [Befehl.uebertrag] using ActivationInBodyAuswerten u head rStopp herkunft fhc ok

end Gabbro.Core.Ast.InternalState
