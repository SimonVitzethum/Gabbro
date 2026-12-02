module

public import Core.Sicherheit.Einheit

@[expose] public section

namespace Gabbro.Core.Sicherheit

open Maschine Katalog

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]

/-- A context is inside the declared writer block of an invariant for one lock:
    the invariant table declares the lock for the invariant, and the lock owner
    is the context. Machine state, not a ghost: the block begins with the
    lock-protocol step that hands the lock to the context and ends with release,
    hand-over or crash. A hand-over to a waiter is the writer-begin of the NEW
    owner (the stricter variant): the hand-over itself is a change of owner, so
    the hand-off duty below still demands the invariant at its target cut. -/
def WriterOn (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (s : Zustand L Ort Wert Raum Lok Grund) (c : Kontext) (i : Nat) (l : L) : Prop :=
  ∃ d, E.invarianten[i]? = some d ∧ d.sperre = some l ∧ (s.sperren l).besitzer = some c

/-- A context is inside a declared writer block of an invariant. Invariants
    without a lock (`sperre = none`) have no writer scope and no exception. -/
def WriterActive (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (s : Zustand L Ort Wert Raum Lok Grund) (c : Kontext) (i : Nat) : Prop :=
  ∃ l, WriterOn E s c i l

/-- An invariant holds at a cut outside its machine-state writer scope. -/
def InvariantenAmSchnitt (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (s : Zustand L Ort Wert Raum Lok Grund) : Prop :=
  (∀ l, (s.sperren l).besitzer = none → E.maschine.einrichtung.invariant s l) ∧
  ∀ i d, E.invarianten[i]? = some d →
    (∀ c, s.status c = .laeuft → ¬ WriterActive E s c i) → d.gilt s

/-- A hand-off is both an acquisition and a release. Waiting and ticketing without
    a change of owner are neither. -/
def InvariantenBeimWechsel (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (vor nach : Zustand L Ort Wert Raum Lok Grund) : Prop :=
  ∀ l, (vor.sperren l).Wechsel (nach.sperren l) →
    E.maschine.einrichtung.invariant nach l ∧
      ∀ d ∈ E.invarianten, d.sperre = some l → d.gilt nach

/-- A crash retires the previous locks. -/
def InvariantenErhalten (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (_H : Umgebung) (ρ : Lauf E) : Prop :=
  (∀ (t : Maschine.Schnitt E.maschine ρ) s, ρ.zeit.zustand t.val = some s → InvariantenAmSchnitt E s) ∧
  ∀ t vor spur nach, Uebergang E ρ t vor spur nach → ¬ Absturz spur → InvariantenBeimWechsel E vor nach

end Gabbro.Core.Sicherheit
