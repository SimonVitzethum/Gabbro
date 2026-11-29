/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/FunktionsEintritt.lean
  Subject:   The local height at a function entry: the written parameters plus
             the constant prefix of the caller's globals, against the declared
             function scope.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Aufruf

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A successful argument conversion produces one value per declared parameter. -/
theorem rufArgumente_laenge (frame : Rahmen) (slot : Nat)
    (sources targets : List (Ty .value)) (args : List (Option Dynamisch))
    (h : frame.rufArgumente slot sources targets = some args) :
    args.length = targets.length := by
  induction sources generalizing slot targets args with
  | nil =>
      cases targets with
      | nil =>
          simp only [Rahmen.rufArgumente, Option.some.injEq] at h
          cases h
          rfl
      | cons target rest =>
          simp only [Rahmen.rufArgumente] at h
          cases h
  | cons source rest ih =>
      cases targets with
      | nil =>
          simp only [Rahmen.rufArgumente] at h
          cases h
      | cons target targets =>
          simp only [Rahmen.rufArgumente] at h
          split at h
          · cases h
          · rename_i fits
            cases hvalue : (frame.temp slot).bind (wertIn target) with
            | none =>
                simp only [hvalue] at h
                cases h
            | some value =>
                simp only [hvalue] at h
                cases hrec : frame.rufArgumente (slot + 1) rest targets with
                | none =>
                    simp only [hrec] at h
                    cases h
                | some args' =>
                    simp only [hvalue, hrec, Option.bind_eq_bind, Option.bind_some,
                      Option.pure_def, Option.some.injEq] at h
                    have got := ih (slot + 1) targets args' hrec
                    rw [← h]
                    simp only [List.length_cons, got]

/-- The declared function scope is the written parameters above the declaration
    scope, in reverse parameter order. -/
theorem functionScope_laenge (before : Scope) (parameters : List (Parameter before)) :
    (functionScope before parameters).length = parameters.length + before.length := by
  simp only [functionScope, List.length_append, List.length_reverse, List.length_map]

/-- The entry locals of a call have the height of the declared function scope,
    provided the callee's constants are present in the caller's globals. -/
theorem funktionsEintritt_laenge (before : Scope) (parameters : List (Parameter before))
    (callee : Funktion) (args : List (Option Dynamisch)) (globale : List (Option Dynamisch))
    (hparams : callee.parameter = parameters.map (fun p => p.written.type))
    (hkonst : callee.konstanten = before.length)
    (hargs : args.length = parameters.length)
    (hglobal : callee.konstanten ≤ globale.length) :
    (args.reverse ++ globale.drop (globale.length - callee.konstanten)).length =
      (functionScope before parameters).length := by
  rw [functionScope_laenge]
  simp only [List.length_append, List.length_reverse]
  rw [hargs, ← hkonst]
  have dropLen : (globale.drop (globale.length - callee.konstanten)).length =
      callee.konstanten := by
    rw [List.length_drop]
    omega
  rw [dropLen]

/-- A call and its entry preparation never replace the global store. -/
theorem ruf_globale (frame : Rahmen) (name : Identifier)
    (sources : List (Ty .value)) (bind : Option (Ty .value)) :
    (frame.ruf name sources bind).globale = frame.globale := by
  cases bind <;> simp only [Rahmen.ruf, Id.run, Rahmen.halt] <;>
    repeat' first | split | rfl

theorem eintrittArgumente_globale (frame : Rahmen) (types : List (Ty .value)) (entry : Rahmen)
    (h : frame.eintrittArgumente types = some entry) :
    entry.globale = frame.globale := by
  unfold Rahmen.eintrittArgumente at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
      rfl
    · cases h


/-- A step never removes globals, and only a function definition adds a function. -/
theorem globale_auswerten_ge (b : Befehl) (r : Rahmen) (live : Nat → Bool) :
    r.globale.length ≤ (b.auswerten r live).globale.length := by
  cases b <;>
    simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
      Rahmen.weiter, Rahmen.bindeGelesen, Rahmen.bindeRegion, Rahmen.rueckkehr,
      Rahmen.pass, Rahmen.setzeMass, ruf_globale, eintrittArgumente_globale,
      Zugriffsform.uebertrag, Fadenform.uebertrag, Id.run, pure,
      List.length_cons]
  all_goals
    repeat' first
    | split
    | simp only [List.length_cons]
    | simp only [ruf_globale, eintrittArgumente_globale]
    | omega
    | exact Nat.le_refl _

/-- The continuation invariant for globals survives a step: only a function
    definition adds an obligation, and its constants must already be present. -/
theorem globaleLage_auswerten (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (hold : ∀ f ∈ r.funktionen, f.konstanten ≤ r.globale.length)
    (hdef : ∀ name ps res globals skip measure calls effects,
      b = .definiere name ps res globals skip measure calls effects →
      globals ≤ r.globale.length) :
    ∀ f ∈ (b.auswerten r live).funktionen,
      f.konstanten ≤ (b.auswerten r live).globale.length := by
  intro f hf
  cases b <;>
    simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
      Rahmen.weiter, Rahmen.bindeGelesen, Rahmen.bindeRegion, Rahmen.rueckkehr,
      Rahmen.pass, Rahmen.setzeMass, Rahmen.ruf, Rahmen.eintrittArgumente,
      Zugriffsform.uebertrag, Fadenform.uebertrag, Id.run, pure, List.mem_cons] at hf ⊢
  case definiere name ps res globals skip measure calls effects =>
      rcases hf with rfl | hf
      · exact le_trans (hdef name ps res globals skip measure calls effects rfl) (Nat.le_refl _)
      · exact hold f hf
  all_goals
      exact le_trans (hold f hf) (globale_auswerten_ge _ r live)

end Gabbro.Core.Ast.InternalState
