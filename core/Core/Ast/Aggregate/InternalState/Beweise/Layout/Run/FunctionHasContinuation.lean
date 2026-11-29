/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/FunctionHasContinuation.lean
  Subject:   A frame whose function is active always owns a saved continuation.
              Only call and start set the active function, and both push a
              continuation; return consumes exactly one and restores its caller.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RahmenInvariantEltern
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- A continuation stack is disciplined: a saved frame that is itself active has
    another continuation beneath it, which is the frame it will return to. -/
def FortsetzungenDiszipliniert : List Fortsetzung → Prop
  | [] => True
  | k :: rest => (∀ name, k.funktion = some name → rest ≠ []) ∧
      FortsetzungenDiszipliniert rest

/-- An active frame owns a saved continuation, and every saved active frame owns
    another one beneath it. -/
def FunctionHasContinuation (r : Rahmen) : Prop :=
  (∀ name, r.funktion = some name → r.fortsetzungen ≠ []) ∧
    FortsetzungenDiszipliniert r.fortsetzungen

private theorem fhdLeer : FortsetzungenDiszipliniert [] := trivial

private theorem fhdKons (k : Fortsetzung) (stack : List Fortsetzung)
    (hhead : ∀ name, k.funktion = some name → stack ≠ [])
    (htail : FortsetzungenDiszipliniert stack) :
    FortsetzungenDiszipliniert (k :: stack) := ⟨hhead, htail⟩

private theorem fhdHalt (r : Rahmen) (reason) (ok : FunctionHasContinuation r) :
    FunctionHasContinuation (r.halt reason) := by
  constructor
  · intro name h
    exact ok.1 name (by simpa only [Rahmen.halt] using h)
  · simpa only [Rahmen.halt] using ok.2

private theorem fhdWeiter (r : Rahmen) (ok : FunctionHasContinuation r) :
    FunctionHasContinuation r.weiter := by
  constructor
  · intro name h; exact ok.1 name (by simpa only [Rahmen.weiter] using h)
  · simpa only [Rahmen.weiter] using ok.2

private theorem fhdKind (r : Rahmen) (pc : Nat) (_ : FunctionHasContinuation r) :
    FunctionHasContinuation (r.kindRahmen pc) := by
  constructor
  · intro name h
    simp only [Rahmen.kindRahmen] at h
    cases h
  · simp only [Rahmen.kindRahmen, FortsetzungenDiszipliniert]

private theorem fhdStart (scope : Scope) (pc : Nat) (platform : Plattform)
    (regions : List Strecke) (kanaele : Endpunkt → Nat → Option Handle) :
    FunctionHasContinuation
      ({ Rahmen.start scope with pc := pc, platform := platform, arrivalRegions := regions, kanaele := kanaele } : Rahmen) := by
  constructor
  · intro name h
    simp only [Rahmen.start] at h
    cases h
  · simp only [Rahmen.start, FortsetzungenDiszipliniert]

private theorem fhdVerbrauche (r : Rahmen) (ok : FunctionHasContinuation r)
    (dst q a) : FunctionHasContinuation (verbraucheSchreibe dst q r a) := by
  unfold verbraucheSchreibe
  split
  · simpa only [FunctionHasContinuation, Rahmen.schreibe] using ok
  · exact fhdHalt r _ ok

/-- A command other than call, start and return leaves the active function and
    the continuation stack untouched. -/
private theorem fhdIdentisch (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h1 : ∀ n a bd, b ≠ Befehl.rufe n a bd)
    (h2 : ∀ n, b ≠ Befehl.starte n)
    (h3 : ∀ s t, b ≠ Befehl.zurueck s t)
    (h4 : b ≠ Befehl.rueckVoid) :
    (b.auswerten r live).funktion = r.funktion ∧
      (b.auswerten r live).fortsetzungen = r.fortsetzungen := by
  have hpure (frame : Rahmen) : (pure frame : Id Rahmen).run = frame := rfl
  cases b <;>
    simp [Befehl.auswerten, hpure, Rahmen.schreibe, Rahmen.weiter, Rahmen.bindeGelesen,
      Rahmen.halt, Rahmen.pass, Rahmen.setzeMass, Rahmen.bindeRegion,
      Rahmen.installSchema] <;>
    try (exact (h1 _ _ _ rfl).elim) <;>
    try (exact (h2 _ rfl).elim) <;>
    try (exact (h3 _ _ rfl).elim) <;>
    try (exact (h4 rfl).elim)
  all_goals
    repeat' first | rfl | (split <;> simp_all)

/-- A successful call pushes a continuation whose function is the caller's and
    activates the callee; a refused call halts the acting frame. -/
private theorem fhdRuf (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) (ok : FunctionHasContinuation r) :
    FunctionHasContinuation (r.ruf name args bind) := by
  unfold Rahmen.ruf
  simp only [Id.run]
  dsimp only
  split
  · next hfind =>
      split
      · next hargs =>
          split
          · next hres => simpa only [Rahmen.halt, FunctionHasContinuation] using ok
          split
          · next hfit => simpa only [Rahmen.halt, FunctionHasContinuation] using ok
          -- successful call
          let kont : Fortsetzung :=
            ⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen, r.funktion, r.mass, bind⟩
          split
          · next habstieg => simpa only [Rahmen.halt, FunctionHasContinuation] using ok
          · constructor
            · intro fname hfun
              simp only [kont] at hfun
              subst fname
              simp only [List.not_mem_nil]
            · exact fhdKons kont (r.fortsetzungen) (by
                intro fname hk
                simpa only [kont] using ok.1 fname hk) ok.2
  · simpa only [Rahmen.halt, FunctionHasContinuation] using ok

/-- Return either halts the loader frame or restores exactly one saved
    continuation. -/
private theorem fhdRueckkehr (r : Rahmen) (value : Option Dynamisch)
    (ok : FunctionHasContinuation r) : FunctionHasContinuation (r.rueckkehr value) := by
  unfold Rahmen.rueckkehr
  split
  · next hstack =>
      constructor
      · intro name hfun
        simp only [hstack] at hfun
        simp only [hstack] at ok
        exact ok.1 name hfun
      · simpa only [hstack] using ok.2
  · next k stack hstack =>
      subst hstack
      constructor
      · exact ok.2.1
      · exact ok.2.2

private theorem fhdTransfer (b : Befehl) (r : Rahmen) (live : Nat → Bool) (v : Int)
    (ok : FunctionHasContinuation r) : FunctionHasContinuation (b.uebertrag r live v) := by
  unfold Befehl.uebertrag
  cases b with
  | rufe name args bind =>
      simpa only [Befehl.auswerten, Id.run] using fhdRuf r name args bind ok
  | starte name =>
      -- a refused start halts; a successful start pushes a continuation
      unfold Befehl.auswerten
      simp only [Id.run]
      dsimp only
      let bad := r.halt (.ungueltigerRuf name)
      let names := r.funktionen.map (fun f => f.name.val)
      have hpure (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
      split
      · simpa only [bad, FunctionHasContinuation] using ok
      split
      · simpa only [bad, FunctionHasContinuation] using ok
      split
      · simpa only [bad, FunctionHasContinuation] using ok
      split
      · simpa only [bad, FunctionHasContinuation] using ok
      split
      · simpa only [bad, FunctionHasContinuation] using ok
      -- success: entry.ruf ..., use fhdRuf with the prepared entry
      rename_i callee entry
      have hentry : entry.funktion = none := by
        unfold Rahmen.eintrittArgumente at entry
        split <;> simp_all
      have hentryStack : entry.fortsetzungen = r.fortsetzungen := by
        unfold Rahmen.eintrittArgumente at entry
        split <;> simp_all
      have okEntry : FunctionHasContinuation entry := by
        constructor
        · intro fname hf
          rw [hentry] at hf
          cases hf
        · simpa only [hentryStack] using ok.2
      simpa only [hpure] using fhdRuf entry name callee.parameter callee.result okEntry
  | zurueck src target =>
      simpa only [Befehl.auswerten, Id.run] using fhdRueckkehr r ((r.temp src).bind (wertIn target)) ok
  | rueckVoid =>
      simpa only [Befehl.auswerten, Id.run] using fhdRueckkehr r none ok
  | zugriff form =>
      -- access forms only bind a value; they do not change frame or continuations
      cases form <;> simp only [Befehl.uebertrag, Zugriffsform.uebertrag, Rahmen.bindeGelesen,
        Rahmen.weiter] <;> simp only [FunctionHasContinuation] at ok ⊢ <;> try simpa using ok
  | faden form =>
      cases form <;> simp only [Befehl.uebertrag, Fadenform.uebertrag, Rahmen.bindeGelesen,
        Rahmen.weiter] <;> simp only [FunctionHasContinuation] at ok ⊢ <;> try simpa using ok
  | _ =>
      have hid := fhdIdentisch b r live
        (by intro n a bd h; cases b <;> simp_all only [reduceCtorEq])
        (by intro n h; cases b <;> simp_all only [reduceCtorEq])
        (by intro s t h; cases b <;> simp_all only [reduceCtorEq])
        (by intro h; cases b <;> simp_all only [reduceCtorEq])
      simpa only [hid.1, hid.2] using ok

/-- The active-function invariant holds in every frame of an admitted run. -/
theorem functionHasContinuation_lauf (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (t : Nat) (cut : ρ.zeit.zustand t = some s) : ∀ c, FunctionHasContinuation (s.lokal c) := by
  refine rahmenInvariant_lauf_eltern p P bounds run fhdStart ?_ ?_ fhdHalt fhdWeiter fhdKind t cut
  · intro t' s' c b atCut allOk head tick v
    exact fhdTransfer b (s'.lokal c) s'.regionLive v (allOk c)
  · intro r ok dst q a
    exact fhdVerbrauche r ok dst q a

end Gabbro.Core.Ast.InternalState
