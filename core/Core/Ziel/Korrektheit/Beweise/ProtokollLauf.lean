/-
  File:      core/Core/Ziel/Korrektheit/Beweise/ProtokollLauf.lean
  Subject:   THE PROTOCOL INVARIANTS HOLD AT THE START AND AT EVERY CUT OF BOTH MACHINES. This file proves the
             start and run statements pinned in `Core/Ziel/Korrektheit/Maschine.lean`; the step preservation
             statement is taken as a hypothesis proved by another agent.

  The loaded start is proved by unfolding `Ast.Semantik.laden`: a successful load is exactly a
  `Maschine.Zustand.start`, whose invariants come from `Zustand.start_gut` (memory and consumption) and from
  the empty ticket queue of `SperrZustand.frei`. The run statements then follow by induction over the hardware
  ticks of the `Zeitlauf`, as in `Core/Ideal/Komposition.lean`'s `speicher_gut_im_lauf`: a step is handed to
  `ProtokollSchrittErhaeltAussage` with the invariant of the preceding state, a pause keeps that state. The
  implementation run stores its states as `Option Zustand`, so its induction additionally shows that a cut
  with a loaded successor has a loaded predecessor (the implementation step relation has no transition from
  `none`); the ideal run stores states directly and needs no such case.
-/
module

public import Core.Ziel.Korrektheit.Maschine

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core Maschine

/-- A start state satisfies the protocol invariants. Feeds: `Zustand.start_gut` (consistent complete graph and
    consumption of a fresh state) and `SperrZustand.frei` (an empty, duplicate-free queue with no owner).
    Kept separate from the loader so both machines can use it at their initial cut. -/
theorem zustand_start_protokoll_gut (E : Ast.Semantik.Einheit) (a : Katalog.AussenStart)
    (sicht : Nat → Katalog.AussenSicht) : ProtokollGut (I.startzustand E a).2 := by
  let d := E.startdaten a
  have g := Zustand.start_gut (L := Nat) (Ort := Ast.Semantik.Zelle) (Wert := Int)
    (Raum := Nat) (Lok := Ast.Semantik.Rahmen) (Grund := PUnit)
    d.lokal d.status d.kerne d.rechte E.einrichtung.initial (.leer (E.startmedium a)) E.katalog sicht
  refine ⟨g.1, g.2.1, ?_⟩
  intro l
  change ([] : List Kontext).Nodup ∧ ∀ c : Kontext, none = some c → c ∉ ([] : List Kontext)
  exact ⟨List.nodup_nil, fun c hc => by cases hc⟩

/-- A successful load has the same protocol invariants as the ideal start. -/
theorem protokoll_start_gut : ProtokollStartGutAussage := by
  intro P t H s z loaded
  rw [((Ast.Semantik.fragment .unit t).laden_start P .leer loaded).1]
  exact zustand_start_protokoll_gut (einheitVon P t) s (fun n => H.politik.sicht n [])

/-- THE INVARIANTS HOLD AT EVERY CUT OF EVERY IMPLEMENTATION RUN (`ProtokollGutImLaufAussage`), given the step
    preservation statement. Feeds: `protokoll_start_gut`, `ProtokollSchrittErhaeltAussage`,
    `speicher_gut_im_lauf` (the induction shape). Proof sketch: induction over the ticks; at the initial cut use
    the loader equation of `Laeufe`; at a step, cases of `Lauffolge` give a loaded predecessor and an
    `ImplSchritt`, to which the step premise applies; at a pause the state is unchanged. -/
theorem protokoll_gut_im_lauf_aus (h : ProtokollSchrittErhaeltAussage) : ProtokollGutImLaufAussage := by
  intro P t H ρ lauf n
  induction n with
  | zero =>
      intro z atCut
      have loaded : (einheitVon P t).laden ρ.start (H.lade (einheitVon P t).bild) = some z := by
        rw [← atCut]
        exact lauf.anfang.symm
      exact protokoll_start_gut P t H ρ.start z loaded
  | succ n ih =>
      intro z atCut
      cases current : ρ.zeit.zustand n with
      | none =>
          have tick := ρ.zeit.takt n
          rw [current] at tick
          cases tick with
          | schritt _ step => cases step
          | wartet _ eq _pause =>
              rw [eq] at atCut
              cases atCut
      | some s =>
          have vorher : ProtokollGut s := ih s current
          have tick := ρ.zeit.takt n
          rw [current] at tick
          rw [atCut] at tick
          cases tick with
          | schritt _ step =>
              rename_i event label
              cases step with
              | schritt impl =>
                  have pres := h _ _ _ _ _ _ _ _ _
                    (einheitVon P t).einrichtung (einheitVon P t).system
                    (einheitVon P t).katalog ρ.hw n s z event vorher
                  exact pres.1 impl
          | wartet _ eq _pause =>
              exact ih z (current.trans eq.symm)

/-- THE INVARIANTS HOLD AT EVERY CUT OF EVERY IDEAL RUN (`IdealProtokollGutImLaufAussage`), given the same step
    preservation statement. Feeds: `zustand_start_protokoll_gut`, `Maschine.I.startzustand`,
    `ProtokollSchrittErhaeltAussage`. Proof sketch: the same induction over the ticks; the initial state is the
    canonical `I.startzustand`, and an ideal step is discharged by the second conjunct of the step premise. -/
theorem ideal_protokoll_gut_im_lauf_aus (h : ProtokollSchrittErhaeltAussage) :
    IdealProtokollGutImLaufAussage := by
  intro P t η lauf n
  induction n with
  | zero =>
      rw [lauf.2.2.2.1]
      exact zustand_start_protokoll_gut (einheitVon P t) η.start
        (fun m => η.umgebung.politik.sicht m [])
  | succ n ih =>
      cases η.zeit.takt n with
      | schritt _ step =>
          rename_i event label
          have pres := h _ _ _ _ _ _ _ _ _
            (einheitVon P t).einrichtung (einheitVon P t).system
            (einheitVon P t).katalog η.hw n (η.zeit.zustand n) (η.zeit.zustand (n + 1)) event ih
          exact pres.2 step
      | wartet _ eq _pause =>
          rw [eq]
          exact ih

end Gabbro.Core.Ziel.Korrektheit
