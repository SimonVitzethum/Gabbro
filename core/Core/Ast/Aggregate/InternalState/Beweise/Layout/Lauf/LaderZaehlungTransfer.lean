/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Lauf/LaderZaehlungTransfer.lean
  Subject:   Pointwise transfer of the loader extension count across the
             evaluation of a loader command. The count of the taken code prefix
             grows by exactly the global store growth, except at a definition
             header (which skips a body of non-extending code) and at an
             activation (whose entry is bounded by the installed function's
             constant prefix).
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderInstalls
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungStatik
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLageLauf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- The extension count of the executed prefix cannot exceed the installed
    globals; the predicate is the run-level loader counting invariant at a frame. -/
def LaderZaehlungStark (u : Ast.Unit) (r : Rahmen) : Prop :=
  zaehleVerlaengert ((programm u).code.take r.pc) ≤ r.globale.length

/-- A command that advances the counter by one preserves the bound exactly when
    it extends the global store; every other successor command leaves both
    sides unchanged. -/
theorem zaehleVerlaengert_nachfolger (u : Ast.Unit) {r out : Rahmen} {b : Befehl} {live : Nat → Bool}
    (head : (programm u).code[r.pc]? = some b)
    (outEq : out = b.auswerten r live)
    (pcSucc : out.pc = r.pc + 1)
    (bound : LaderZaehlungStark u r) : LaderZaehlungStark u out := by
  dsimp only [LaderZaehlungStark] at bound ⊢
  rw [pcSucc]
  rw [zaehleVerlaengert_take_succ _ head]
  rw [outEq, globale_auswerten_laenge]
  omega

/-- A definition header jumps over a body that emits no global extension, so the
    count is unchanged and the bound passes through. -/
theorem zaehleVerlaengert_nach_definiere_auswerten (u : Ast.Unit)
    {r out : Rahmen} {live : Nat → Bool}
    {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (head : (programm u).code[r.pc]? =
      some (Befehl.definiere name ps res g skip m calls eff))
    (outEq : out = (Befehl.definiere name ps res g skip m calls eff).auswerten r live)
    (bound : LaderZaehlungStark u r) : LaderZaehlungStark u out := by
  dsimp only [LaderZaehlungStark] at bound ⊢
  have here : LaderPcUnit u r.pc := laderPcUnit_beiDefiniere u head
  have countEq := zaehleVerlaengert_nach_definiere u here head
  rw [outEq]
  simp only [Befehl.auswerten, Id.run]
  rw [countEq]
  exact bound

/-- The terminal command does not change the counter or the globals. -/
theorem zaehleVerlaengert_nach_ende_auswerten (u : Ast.Unit)
    {r out : Rahmen} {live : Nat → Bool}
    (outEq : out = (Befehl.ende : Befehl).auswerten r live)
    (bound : LaderZaehlungStark u r) : LaderZaehlungStark u out := by
  dsimp only [LaderZaehlungStark] at bound ⊢
  rw [outEq]
  simp only [Befehl.auswerten]
  exact bound

/-- A global binding, whether local or store-extending, advances by one. -/
theorem zaehleVerlaengert_nach_bindeWert_auswerten (u : Ast.Unit)
    {r out : Rahmen} {live : Nat → Bool} {src : Nat} {target : Ty .value} {global : Bool}
    (head : (programm u).code[r.pc]? = some (Befehl.bindeWert src target global))
    (outEq : out = (Befehl.bindeWert src target global).auswerten r live)
    (bound : LaderZaehlungStark u r) : LaderZaehlungStark u out := by
  apply zaehleVerlaengert_nachfolger u head outEq ?_ bound
  rw [outEq]
  rfl

/-- Environment selection is a straight-line loader command. -/
theorem zaehleVerlaengert_nach_waehleUmgebung_auswerten (u : Ast.Unit)
    {r out : Rahmen} {live : Nat → Bool} {name : Identifier} {abi : Katalog.DienstAbi}
    {row : Katalog.FirmwareZeile}
    (head : (programm u).code[r.pc]? = some (Befehl.waehleUmgebung name abi row))
    (outEq : out = (Befehl.waehleUmgebung name abi row).auswerten r live)
    (bound : LaderZaehlungStark u r) : LaderZaehlungStark u out := by
  apply zaehleVerlaengert_nachfolger u head outEq ?_ bound
  rw [outEq]
  rfl

/-- Record declaration is a straight-line store extension. -/
theorem zaehleVerlaengert_nach_definiereRecord_auswerten (u : Ast.Unit)
    {r out : Rahmen} {live : Nat → Bool} {name : List Char} {labels : List Identifier}
    {types : List (Ty .value)}
    (head : (programm u).code[r.pc]? = some (Befehl.definiereRecord name labels types))
    (outEq : out = (Befehl.definiereRecord name labels types).auswerten r live)
    (bound : LaderZaehlungStark u r) : LaderZaehlungStark u out := by
  apply zaehleVerlaengert_nachfolger u head outEq ?_ bound
  rw [outEq]
  rfl

/-- Variant declaration is a straight-line store extension. -/
theorem zaehleVerlaengert_nach_definiereVariante_auswerten (u : Ast.Unit)
    {r out : Rahmen} {live : Nat → Bool} {name : List Char} {labels : List Identifier}
    {cases : List (Option (Ty .value))}
    (head : (programm u).code[r.pc]? = some (Befehl.definiereVariante name labels cases))
    (outEq : out = (Befehl.definiereVariante name labels cases).auswerten r live)
    (bound : LaderZaehlungStark u r) : LaderZaehlungStark u out := by
  apply zaehleVerlaengert_nachfolger u head outEq ?_ bound
  rw [outEq]
  rfl

/-- Carrier declaration is a straight-line store extension. -/
theorem zaehleVerlaengert_nach_definiereTraeger_auswerten (u : Ast.Unit)
    {r out : Rahmen} {live : Nat → Bool} {count : Nat} {labels : List (List Char)}
    {layout : Ty .value} {exported : Bool}
    (head : (programm u).code[r.pc]? = some (Befehl.definiereTraeger count labels layout exported))
    (outEq : out = (Befehl.definiereTraeger count labels layout exported).auswerten r live)
    (bound : LaderZaehlungStark u r) : LaderZaehlungStark u out := by
  apply zaehleVerlaengert_nachfolger u head outEq ?_ bound
  rw [outEq]
  rfl

/-- Effect-group declaration is a straight-line store extension. -/
theorem zaehleVerlaengert_nach_definiereEffektgruppe_auswerten (u : Ast.Unit)
    {r out : Rahmen} {live : Nat → Bool} {effects : List CarrierEffect}
    (head : (programm u).code[r.pc]? = some (Befehl.definiereEffektgruppe effects))
    (outEq : out = (Befehl.definiereEffektgruppe effects).auswerten r live)
    (bound : LaderZaehlungStark u r) : LaderZaehlungStark u out := by
  apply zaehleVerlaengert_nachfolger u head outEq ?_ bound
  rw [outEq]
  rfl

private theorem finde_mem {funktionen : List Funktion} {name : Identifier} {callee : Funktion}
    (h : Funktion.finde funktionen name = some callee) : callee ∈ funktionen := by
  unfold Funktion.finde at h
  exact List.mem_of_find?_eq_some h

/-- At the entry address of an installed function, the count of the taken code
    prefix equals the function's declared constant prefix, hence fits the
    globals by the function-bound invariant. -/
theorem zaehleVerlaengert_amFunktionsEintritt (u : Ast.Unit) {r : Rahmen} {f : Funktion}
    (mem : f ∈ r.funktionen)
    (funOK : FunktionenPassen r)
    (herkunft : ∀ g ∈ r.funktionen, ∃ d skip,
      (programm u).code[d]? = some (Befehl.definiere g.name g.parameter g.result g.konstanten
        skip g.misstAbstieg g.ruft g.effects) ∧ g.adresse = d + 1) :
    LaderZaehlungStark u { r with pc := f.adresse } := by
  dsimp only [LaderZaehlungStark]
  obtain ⟨d, skip, header, adr⟩ := herkunft f mem
  have here : LaderPcUnit u d := laderPcUnit_beiDefiniere u header
  have gEq := definiere_globale_zaehle_unit u here header
  have fOK := funOK f mem
  have stepCount := zaehleVerlaengert_take_succ ((programm u).code) header
  rw [adr, stepCount]
  simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
  rw [← gEq]
  exact fOK

end Gabbro.Core.Ast.InternalState
