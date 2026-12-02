module

public import Core.Ast.Semantik.Runtime.Regeln
public import Core.Ast.Semantik.Runtime.Speicherplan.BootBooking

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog

/-- **Boot data of every context.** The entry context starts at the first instruction and owns the
    arrival regions; every other context rests, with its frame at the entry of its own body (the
    position `eintritte` gives, `0` if it has none). -/
def startdaten (scope : Scope) (eintritte : Kontext → Option Nat) (kern : Option Nat)
    (platform : Plattform := .x86_64) (regions : List Strecke := [])
    (kanaele : Endpunkt → Nat → Option Handle := fun _ _ => none) :
    Startdaten Int Nat Rahmen PUnit :=
  let bootFrame (c : Kontext) : Rahmen :=
    { Rahmen.start scope with
      platform := platform
      pc := if c = eintritt then 0 else (eintritte c).getD 0
      arrivalRegions := if c = eintritt then regions else []
      kanaele := if c = eintritt then kanaele else fun _ _ => none }
  ⟨bootFrame,
    fun c => if c = eintritt then .laeuft else .ruht,
    fun k => ⟨if some k = kern then some eintritt else none, .nutzer, 0, fun _ => false,
      0, false, []⟩, ⟨fun i => decide (i < regions.length), fun _ => 0⟩⟩

/-- **The unit's interpretation of memory** from its memory plan: the declared initial cells, the
    lock words, the one event location, the region slot as the object of a cell, and the handle a
    context holds. -/
def einrichtung (scope : Scope) (eintritte : Kontext → Option Nat) (plan : Speicherplan) :
    Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit :=
  ⟨plan.initial, Zelle.sperre, fun _ => Zelle.aussen, fun _ => 0, fun _ _ _ => False, fun _ _ => True,
    ⟨0, 0⟩, ⟨eintritt, 0, fun _ => startdaten scope eintritte (some 0), fun _ _ => 0,
      fun r => { r with fortsetzungen := [] }⟩,
    Zelle.objekt, Zustand.griff⟩

/-- The model's entry slot. An image compiler and its byte-level proof are later milestones. -/
def bild : Bild := ⟨elfBild, fun a => if a = 0 then some 0 else none, [0]⟩

def startmedium (_ : AussenStart) (_ : Nat) : UInt8 := 0

/-- The successful handoff books each granted byte and gives its generation-zero
    handle's read and write rights to the entry context. Admissibility remains
    a premise of both machine runs. -/
def startbuchung (a : AussenStart) : Sicherheit.Buchung Zelle :=
  { Beobachtung.handoffBooking 1 a.regions .leer with
    haelt := match a.regions with
      | [] => fun _context _handle _right => False
      | _ :: _ => fun context handle right =>
        context = eintritt ∧ handle.gen = 0 ∧ handle.objekt < a.regions.length ∧
          (right = .lesen ∨ right = .schreiben) }

theorem startbuchung_umfang (a : AussenStart) :
    (startbuchung a).umfang = Beobachtung.handoffCells 1 a.regions := rfl

theorem startbuchung_haelt (a : AussenStart) (context : Kontext) (handle : Griff)
    (right : Sicherheit.Speicherrecht) :
    (startbuchung a).haelt context handle right ↔
      context = eintritt ∧ handle.gen = 0 ∧ handle.objekt < a.regions.length ∧
        (right = .lesen ∨ right = .schreiben) := by
  cases regions : a.regions with
  | nil =>
    simp only [startbuchung, regions, List.length_nil, Nat.not_lt_zero, false_and, and_false]
  | cons => simp only [startbuchung, regions]

theorem startbuchung_eindeutig (a : AussenStart) : (startbuchung a).Eindeutig := by
  intro context other handle right _ holds otherHolds
  exact ((startbuchung_haelt a context handle right).mp holds).1.trans
    ((startbuchung_haelt a other handle right).mp otherHolds).1.symm

/-- Import one selected firmware handle from the outside start snapshot.
    The returned handle and its authority come from the same validated entry. -/
def ladeAussengriff (platform : Plattform) (a : AussenStart) (row : FirmwareZeile)
    (abi : DienstAbi) (slot : Nat) (recht : Recht) (buchung : Sicherheit.Buchung Zelle) :
    Option (Handle × Sicherheit.Buchung Zelle) :=
  (a.outside.channels row.endpunkt slot).bind fun griff =>
    if row.zugelassen platform.katalog abi ∧ griff.channel = slot ∧
        a.outside.gueltig row.endpunkt ⟨griff, recht⟩ = true then
      let befugt c g r := buchung.aussengriff c g r ∨ (c = eintritt ∧ g = griff ∧ r = recht)
      some (griff, { buchung with aussengriff := befugt })
    else none

/-- Handoff validates the selected catalogue row and grants precisely the
    imported handle and right to the entry context. -/
def QuellAussengriffHandoffAussage : Prop :=
  ∀ platform start row abi slot recht vor griff nach,
    ladeAussengriff platform start row abi slot recht vor = some (griff, nach) →
    row.zugelassen platform.katalog abi ∧ griff.channel = slot ∧
    start.outside.gueltig row.endpunkt ⟨griff, recht⟩ = true ∧
    nach.aussengriff eintritt griff recht ∧
    ∀ c g r, nach.aussengriff c g r ↔
      vor.aussengriff c g r ∨ (c = eintritt ∧ g = griff ∧ r = recht)

theorem quellAussengriffHandoff : QuellAussengriffHandoffAussage := by
  intro platform start row abi slot recht vor griff nach loaded
  cases entry : start.outside.channels row.endpunkt slot with
  | none => simp only [ladeAussengriff, entry, Option.bind_none, reduceCtorEq] at loaded
  | some handle =>
    simp only [ladeAussengriff, entry, Option.bind_some] at loaded
    split at loaded
    · rename_i valid
      have same := Option.some.inj loaded
      cases same
      exact ⟨valid.1, valid.2.1, valid.2.2, Or.inr ⟨rfl, rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩
    · cases loaded

def startzustand (scope : Scope) (eintritte : Kontext → Option Nat) (plan : Speicherplan)
    (platform : Plattform) (start : AussenStart) (kanaele : Endpunkt → Nat → Option Handle := fun _ _ => none) : Zustand :=
  let d := startdaten scope eintritte (start.assignment 0) platform start.regions kanaele
  { Maschine.Zustand.start d.lokal d.status d.kerne d.rechte
    (einrichtung scope eintritte plan).initial (.leer (startmedium start)) with
    buchung := startbuchung start }

inductive RessourcenLadefehler where
  | bildUngueltig
  | regionVoll

/-- Verify the image and the declared memory ceiling before publishing the initial state. -/
def ladeStartbuchung (scope : Scope) (eintritte : Kontext → Option Nat) (plan : Speicherplan)
    (platform : Plattform) (start : AussenStart) (image : Ladung) (speicher : Option Nat)
    (kanaele : Endpunkt → Nat → Option Handle := fun _ _ => none) :
    Except RessourcenLadefehler Zustand :=
  if image.starts 0 = some 0 ∧ image.bytes 0 = some 0 then
    if startRegionVoll speicher start then
      .error .regionVoll
    else
      .ok (startzustand scope eintritte plan platform start kanaele)
  else .error .bildUngueltig

def laden (scope : Scope) (eintritte : Kontext → Option Nat) (plan : Speicherplan)
    (platform : Plattform) (start : AussenStart) (image : Ladung)
    (speicher : Option Nat := none) (kanaele : Endpunkt → Nat → Option Handle := fun _ _ => none) : Option Zustand :=
  (ladeStartbuchung scope eintritte plan platform start image speicher kanaele).toOption

theorem laden_offen (scope : Scope) (eintritte : Kontext → Option Nat) (plan : Speicherplan)
    (platform : Plattform) (start : AussenStart) (image : Ladung)
    (kanaele : Endpunkt → Nat → Option Handle := fun _ _ => none) :
    laden scope eintritte plan platform start image none kanaele =
      if image.starts 0 = some 0 ∧ image.bytes 0 = some 0 then
        some (startzustand scope eintritte plan platform start kanaele) else none := by
  unfold laden ladeStartbuchung
  split <;> rfl

end Gabbro.Core.Ast.Semantik
