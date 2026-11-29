/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/FunctionHasContinuation.lean
  Subject:   A frame whose function is active always owns a saved continuation.
             Only call and start set the active function, and both push a
             continuation; return consumes exactly one and restores its caller.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RahmenInvariantEltern
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Schritt
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Aufruf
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

theorem fhdLeer : FortsetzungenDiszipliniert [] := trivial

theorem fhdKons (k : Fortsetzung) (stack : List Fortsetzung)
    (hhead : ∀ name, k.funktion = some name → stack ≠ [])
    (htail : FortsetzungenDiszipliniert stack) :
    FortsetzungenDiszipliniert (k :: stack) := ⟨hhead, htail⟩

theorem fhdHalt (r : Rahmen) (ok : FunctionHasContinuation r) (reason) :
    FunctionHasContinuation (r.halt reason) := by
  simpa only [FunctionHasContinuation, Rahmen.halt] using ok

theorem fhdWeiter (r : Rahmen) (ok : FunctionHasContinuation r) :
    FunctionHasContinuation r.weiter := by
  simpa only [FunctionHasContinuation, Rahmen.weiter] using ok

theorem fhdSpringe (r : Rahmen) (pc : Nat) (ok : FunctionHasContinuation r) :
    FunctionHasContinuation { r with pc := pc } := by
  simpa only [FunctionHasContinuation] using ok

theorem fhdKind (r : Rahmen) (pc : Nat) (_ : FunctionHasContinuation r) :
    FunctionHasContinuation (r.kindRahmen pc) := by
  constructor
  · intro name h
    simp only [Rahmen.kindRahmen] at h
    cases h
  · simp only [Rahmen.kindRahmen, FortsetzungenDiszipliniert]

theorem fhdStart (scope : Scope) (pc : Nat) (platform : Plattform)
    (regions : List Strecke) (kanaele : Endpunkt → Nat → Option Handle) :
    FunctionHasContinuation
      ({ Rahmen.start scope with pc := pc, platform := platform, arrivalRegions := regions, kanaele := kanaele } : Rahmen) := by
  constructor
  · intro name h
    simp only [Rahmen.start] at h
    cases h
  · simp only [Rahmen.start, FortsetzungenDiszipliniert]

theorem fhdVerbrauche (r : Rahmen) (ok : FunctionHasContinuation r)
    (dst q a) : FunctionHasContinuation (verbraucheSchreibe dst q r a) := by
  unfold verbraucheSchreibe
  split
  · simpa only [FunctionHasContinuation, Rahmen.schreibe] using ok
  · exact fhdHalt r ok _

/-- Binding a read value leaves the active function unchanged. -/
theorem funktion_bindeGelesen (r : Rahmen) (ziel : Nat) (typ : Ty .value) (gelesen : Int) :
    (r.bindeGelesen ziel typ gelesen).funktion = r.funktion := by
  unfold Rahmen.bindeGelesen
  split <;> rfl

/-- An access instruction leaves the active function unchanged. -/
theorem funktion_zugriff (z : Zugriffsform) (r : Rahmen) (gelesen : Int) :
    (z.uebertrag r gelesen).funktion = r.funktion := by
  cases z with
  | erwarte _ _ _ _ _ _ =>
      simp only [Zugriffsform.uebertrag]
      split
      · exact funktion_bindeGelesen _ _ _ _
      · rfl
  | lade _ _ _ _ _ | tausche _ _ _ _ _ _ | vergleicheTausche _ _ _ _ _ _ _
  | holeUndAddiere _ _ _ _ _ _ =>
      simp only [Zugriffsform.uebertrag]
      exact funktion_bindeGelesen _ _ _ _
  | speichere _ _ _ _ | veroeffentliche _ _ _ | zaun _ =>
      simp only [Zugriffsform.uebertrag]
      rfl

/-- A lifecycle instruction leaves the active function unchanged. -/
theorem funktion_faden (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktion = r.funktion := by
  cases z with
  | starte _ _ _ _ | verbinde _ _ _ =>
      simp only [Fadenform.uebertrag]
      exact funktion_bindeGelesen _ _ _ _
  | beende _ | wechsle _ _ | kernStart _ _ =>
      simp only [Fadenform.uebertrag, Rahmen.weiter]

theorem pass_funktion (r : Rahmen) (takePass : Bool) (exit : Nat)
    (handler : Option Identifier) :
    (r.pass takePass exit handler).funktion = r.funktion := by
  unfold Rahmen.pass
  split
  · rfl
  · cases hz : r.zaehler r.pc with
    | none => simp only [hz, Rahmen.halt]
    | some z =>
      cases z with
      | zero => simp only [hz, Rahmen.halt]
      | succ z => simp only [hz]

theorem setzeMass_funktion (r : Rahmen) (slot : Nat) :
    (r.setzeMass slot).funktion = r.funktion := by
  have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
  unfold Rahmen.setzeMass
  cases hf : r.funktion with
  | none => simpa only [hf, Id.run, pureRahmen, Rahmen.halt] using hf
  | some name =>
    simp only [hf, Id.run]
    cases hv : r.zahl slot with
    | none => simpa only [hv, pureRahmen, Rahmen.halt] using hf
    | some value =>
      simp only [hv]
      split
      · simpa only [pureRahmen, Rahmen.halt] using hf
      · cases hp : List.find? (fun k => Option.map Subtype.val k.funktion == some name.val)
            r.fortsetzungen with
        | none => simpa only [hp, pureRahmen] using hf
        | some k =>
          simp only [hp]
          cases hm : k.mass with
          | none => simpa only [hm, pureRahmen, Rahmen.halt] using hf
          | some old =>
            simp only [hm]
            split
            · simpa only [pureRahmen, Rahmen.halt] using hf
            · simpa only [pureRahmen] using hf

/-- A command other than call, start and return leaves the active function untouched. -/
theorem funktion_auswerten (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : IstRufOderRueckkehr b = false) :
    (b.auswerten r live).funktion = r.funktion := by
  cases b <;>
    simp only [IstRufOderRueckkehr, Bool.false_eq_true] at h <;>
    try contradiction
  all_goals
    simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
      Rahmen.weiter, Rahmen.bindeGelesen, Rahmen.bindeRegion, Id.run]
  all_goals
    repeat split
    all_goals
      repeat split
      all_goals
        repeat split
        all_goals
          first
          | rfl
          | exact funktion_zugriff _ _ _
          | exact funktion_faden _ _ _
          | exact pass_funktion _ _ _ _
          | exact setzeMass_funktion _ _
          | (try simp only [Rahmen.halt]); rfl

/-- A call either leaves the acting frame's two fields unchanged and halts it,
    or activates the callee and pushes exactly its caller continuation. -/
theorem ruf_erfolg_oder_halt (frame : Rahmen) (name : Identifier)
    (sources : List (Ty .value)) (bind : Option (Ty .value)) :
    ((frame.ruf name sources bind).funktion = frame.funktion ∧
      (frame.ruf name sources bind).fortsetzungen = frame.fortsetzungen) ∨
    ((frame.ruf name sources bind).funktion = some name ∧
      (frame.ruf name sources bind).fortsetzungen =
        KontVonRuf frame bind :: frame.fortsetzungen) := by
  unfold Rahmen.ruf
  cases hc : Funktion.finde frame.funktionen name with
  | none =>
      simp only [hc, Id.run, Rahmen.halt]
      exact Or.inl ⟨rfl, rfl⟩
  | some callee =>
      simp only [hc, Id.run]
      cases ha : frame.rufArgumente 0 sources callee.parameter with
      | none =>
          simp only [ha, Rahmen.halt]
          exact Or.inl ⟨rfl, rfl⟩
      | some args =>
          simp only [ha]
          cases hbind : bind with
          | none =>
              simp only [hbind, Id.run]
              split
              · simp only [Rahmen.halt]
                exact Or.inl ⟨rfl, rfl⟩
              · rename_i hcond
                simp only [hcond, KontVonRuf]
                exact Or.inr ⟨rfl, rfl⟩
          | some target =>
              simp only [hbind, Id.run]
              cases hres : callee.result with
              | none =>
                  simp only [hres, Rahmen.halt]
                  exact Or.inl ⟨rfl, rfl⟩
              | some source =>
                  simp only [hres]
                  split
                  · simp only [Rahmen.halt]
                    exact Or.inl ⟨rfl, rfl⟩
                  · split
                    · simp only [Rahmen.halt]
                      exact Or.inl ⟨rfl, rfl⟩
                    · rename_i hcond1 hcond2
                      simp only [hcond1, hcond2, KontVonRuf]
                      exact Or.inr ⟨rfl, rfl⟩

/-- A successful call pushes a continuation whose function is the caller's and
    activates the callee; a refused call halts the acting frame. -/
theorem fhdRuf (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) (ok : FunctionHasContinuation r) :
    FunctionHasContinuation (r.ruf name args bind) := by
  rcases ruf_erfolg_oder_halt r name args bind with haltFields | successFields
  · rcases haltFields with ⟨hf, hs⟩
    simpa only [FunctionHasContinuation, hf, hs] using ok
  · rcases successFields with ⟨hf, hs⟩
    have hkont : (KontVonRuf r bind).funktion = r.funktion := rfl
    constructor
    · intro fname hfun
      rw [hf] at hfun
      have nameEq : name = fname := Option.some.inj hfun
      subst fname
      rw [hs]
      exact List.cons_ne_nil _ _
    · rw [hs]
      exact fhdKons (KontVonRuf r bind) r.fortsetzungen (by
        intro fname hk
        rw [hkont] at hk
        exact ok.1 fname hk) ok.2

/-- Return either halts the loader frame or restores exactly one saved
    continuation. -/
theorem fhdRueckkehr (r : Rahmen) (value : Option Dynamisch)
    (ok : FunctionHasContinuation r) : FunctionHasContinuation (r.rueckkehr value) := by
  unfold Rahmen.rueckkehr
  split
  · change (∀ name, r.funktion = some name → r.fortsetzungen ≠ []) ∧
      FortsetzungenDiszipliniert r.fortsetzungen
    exact ok
  · next k stack hstack =>
      have ok' : FortsetzungenDiszipliniert (k :: stack) := by
        simpa only [hstack, FunctionHasContinuation] using ok.2
      change (∀ name, k.funktion = some name → stack ≠ []) ∧
        FortsetzungenDiszipliniert stack
      exact ⟨ok'.1, ok'.2⟩

/-- Preparing an entry changes neither the active function nor the continuations. -/
theorem eintrittArgumente_funktion (frame : Rahmen) (types : List (Ty .value)) (entry : Rahmen)
    (h : frame.eintrittArgumente types = some entry) : entry.funktion = frame.funktion := by
  unfold Rahmen.eintrittArgumente at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
      rfl
    · cases h

theorem eintrittArgumente_fortsetzungen (frame : Rahmen) (types : List (Ty .value)) (entry : Rahmen)
    (h : frame.eintrittArgumente types = some entry) :
    entry.fortsetzungen = frame.fortsetzungen := by
  unfold Rahmen.eintrittArgumente at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
      rfl
    · cases h

/-- A call made from a prepared entry inherits the caller's invariant. -/
theorem fhdRufAusEntry (r : Rahmen) (name : Identifier) (target : Funktion)
    (entry : Rahmen) (hEntry : r.eintrittArgumente target.parameter = some entry)
    (ok : FunctionHasContinuation r) :
    FunctionHasContinuation (entry.ruf name target.parameter target.result) := by
  have hfEq : entry.funktion = r.funktion :=
    eintrittArgumente_funktion r target.parameter entry hEntry
  have hsEq : entry.fortsetzungen = r.fortsetzungen :=
    eintrittArgumente_fortsetzungen r target.parameter entry hEntry
  have okEntry : FunctionHasContinuation entry := by
    simpa only [FunctionHasContinuation, hfEq, hsEq] using ok
  exact fhdRuf entry name target.parameter target.result okEntry

/-- A start either halts the acting frame or calls the new function from a
    prepared entry whose function and continuation state are inherited. -/
theorem fhdStarte (r : Rahmen) (name : Identifier) (live : Nat → Bool)
    (ok : FunctionHasContinuation r) :
    FunctionHasContinuation ((Befehl.starte name).auswerten r live) := by
  unfold Befehl.auswerten
  dsimp only
  have hpure (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
  simp only [Id.run, hpure, Rahmen.halt]
  repeat' first | exact ok | split
  all_goals
    exact fhdRufAusEntry r name _ _ (by assumption) ok

theorem fhdTransfer (b : Befehl) (r : Rahmen) (live : Nat → Bool) (v : Int)
    (ok : FunctionHasContinuation r) : FunctionHasContinuation (b.uebertrag r live v) := by
  by_cases hzug : ∃ z, b = .zugriff z
  · rcases hzug with ⟨z, rfl⟩
    have hf := funktion_zugriff z r v
    have hs := (Zugriffsform.uebertrag_lokal z r v).1
    simpa only [Befehl.uebertrag, FunctionHasContinuation, hf, hs] using ok
  by_cases hfad : ∃ z, b = .faden z
  · rcases hfad with ⟨z, rfl⟩
    have hf := funktion_faden z r v
    have hs := (Fadenform.uebertrag_lokal z r v).1
    simpa only [Befehl.uebertrag, FunctionHasContinuation, hf, hs] using ok
  by_cases hcall : IstRufOderRueckkehr b = true
  · cases b with
    | rufe name args bind =>
        simpa only [Befehl.uebertrag, Befehl.auswerten, Id.run] using fhdRuf r name args bind ok
    | starte name =>
        simpa only [Befehl.uebertrag] using fhdStarte r name live ok
    | zurueck src target =>
        simpa only [Befehl.uebertrag, Befehl.auswerten, Id.run] using
          fhdRueckkehr r ((r.temp src).bind (wertIn target)) ok
    | rueckVoid =>
        simpa only [Befehl.uebertrag, Befehl.auswerten, Id.run] using fhdRueckkehr r none ok
    | _ => simp only [IstRufOderRueckkehr, Bool.false_eq_true] at hcall
  · have hfalse : IstRufOderRueckkehr b = false := by
      cases hval : IstRufOderRueckkehr b
      · rfl
      · exact (hcall hval).elim
    have hf := funktion_auswerten b r live hfalse
    have hs := fortsetzungen_auswerten b r live hfalse
    have hueb : b.uebertrag r live v = b.auswerten r live := by
      cases b with
      | zugriff z => exact (hzug ⟨z, rfl⟩).elim
      | faden z => exact (hfad ⟨z, rfl⟩).elim
      | _ => simp only [Befehl.uebertrag]
    simpa only [hueb, FunctionHasContinuation, hf, hs] using ok

/-- The active-function invariant holds in every frame of an admitted run. -/
theorem functionHasContinuation_lauf (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (t : Nat) (cut : ρ.zeit.zustand t = some s) : ∀ c, FunctionHasContinuation (s.lokal c) := by
  refine rahmenInvariant_lauf_eltern p P bounds run fhdStart ?_ ?_ fhdHalt fhdSpringe fhdKind t cut
  · intro t' s' c b atCut allOk head tick v
    exact fhdTransfer b (s'.lokal c) s'.regionLive v (allOk c)
  · intro r ok dst q a
    exact fhdVerbrauche r ok dst q a

end Gabbro.Core.Ast.InternalState
