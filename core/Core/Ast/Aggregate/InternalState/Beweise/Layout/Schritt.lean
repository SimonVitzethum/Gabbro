/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Schritt.lean
  Subject:   Per-instruction transport facts for static source-layout alignment:
             which commands change the continuation stack, and how their local height changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Statisch
public import Core.Ast.Semantik.Runtime.Atom.Form
public import Core.Ast.Semantik.Runtime.Faden.Form
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Commands whose successor is a function address or a saved continuation, not the
    next position of the enclosing fragment. -/
def IstRufOderRueckkehr : Befehl → Bool
  | .rufe .. | .rueckVoid | .zurueck .. | .starte .. => true
  | _ => false

theorem pass_fortsetzungen (r : Rahmen) (takePass : Bool) (exit : Nat)
    (handler : Option Identifier) :
    (r.pass takePass exit handler).fortsetzungen = r.fortsetzungen := by
  unfold Rahmen.pass
  split
  · rfl
  · cases hz : r.zaehler r.pc with
    | none => simp only [hz, Rahmen.halt]
    | some z =>
      cases z with
      | zero => simp only [hz, Rahmen.halt]
      | succ z => simp only [hz]

theorem setzeMass_fortsetzungen (r : Rahmen) (slot : Nat) :
    (r.setzeMass slot).fortsetzungen = r.fortsetzungen := by
  unfold Rahmen.setzeMass
  cases hf : r.funktion with
  | none => simp only [hf, Id.run]; rfl
  | some name =>
    simp only [hf, Id.run]
    cases hv : r.zahl slot with
    | none => simp only [hv]; rfl
    | some value =>
      simp only [hv]
      split
      · simp only [Rahmen.halt]; rfl
      · cases hp : List.find? (fun k => Option.map Subtype.val k.funktion == some name.val)
            r.fortsetzungen with
        | none => simp only [hp]; rfl
        | some k =>
          simp only [hp]
          cases hm : k.mass with
          | none => simp only [hm]; rfl
          | some old =>
            simp only [hm]
            split
            · simp only [Rahmen.halt]; rfl
            · rfl

/-- A non-call and non-return command leaves the saved continuations untouched. -/
theorem fortsetzungen_auswerten (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : IstRufOderRueckkehr b = false) :
    (b.auswerten r live).fortsetzungen = r.fortsetzungen := by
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
          | exact (Zugriffsform.uebertrag_lokal _ _ _).1
          | exact (Fadenform.uebertrag_lokal _ _ _).1
          | exact (pass_fortsetzungen _ _ _ _)
          | exact (setzeMass_fortsetzungen _ _)
          | (try simp only [Rahmen.halt]); rfl

end Gabbro.Core.Ast.InternalState
