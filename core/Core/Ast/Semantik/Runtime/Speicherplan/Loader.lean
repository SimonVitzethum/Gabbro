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
    (platform : Plattform := .x86_64) (regions : List Strecke := []) :
    Startdaten Int Nat Rahmen PUnit :=
  let bootFrame (c : Kontext) : Rahmen :=
    { Rahmen.start scope with
      platform := platform
      pc := if c = eintritt then 0 else (eintritte c).getD 0
      arrivalRegions := if c = eintritt then regions else [] }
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
def bild : Bild := ⟨.elf, fun a => if a = 0 then some 0 else none, [0]⟩

def startmedium (_ : AussenStart) (_ : Nat) : UInt8 := 0

/-- Both machines install one booking entry per granted byte. -/
def startbuchung (a : AussenStart) : Sicherheit.Buchung Zelle :=
  Beobachtung.handoffBooking 1 a.regions .leer

def startzustand (scope : Scope) (eintritte : Kontext → Option Nat) (plan : Speicherplan)
    (platform : Plattform) (start : AussenStart) : Zustand :=
  let d := startdaten scope eintritte (start.assignment 0) platform start.regions
  { Maschine.Zustand.start d.lokal d.status d.kerne d.rechte
    (einrichtung scope eintritte plan).initial (.leer (startmedium start)) with
    buchung := startbuchung start }

inductive RessourcenLadefehler where
  | bildUngueltig
  | regionVoll

/-- Verify the image and the declared memory ceiling before publishing the initial state. -/
def ladeStartbuchung (scope : Scope) (eintritte : Kontext → Option Nat) (plan : Speicherplan)
    (platform : Plattform) (start : AussenStart) (image : Ladung) (speicher : Option Nat) :
    Except RessourcenLadefehler Zustand :=
  if image.starts 0 = some 0 ∧ image.bytes 0 = some 0 then
    if speicher.any (fun n => decide (n < Beobachtung.handoffByteFootprint start.regions)) then
      .error .regionVoll
    else
      .ok (startzustand scope eintritte plan platform start)
  else .error .bildUngueltig

def laden (scope : Scope) (eintritte : Kontext → Option Nat) (plan : Speicherplan)
    (platform : Plattform) (start : AussenStart) (image : Ladung)
    (speicher : Option Nat := none) : Option Zustand :=
  (ladeStartbuchung scope eintritte plan platform start image speicher).toOption

theorem laden_offen (scope : Scope) (eintritte : Kontext → Option Nat) (plan : Speicherplan)
    (platform : Plattform) (start : AussenStart) (image : Ladung) :
    laden scope eintritte plan platform start image =
      if image.starts 0 = some 0 ∧ image.bytes 0 = some 0 then
        some (startzustand scope eintritte plan platform start) else none := by
  unfold laden ladeStartbuchung
  split <;> rfl

end Gabbro.Core.Ast.Semantik
