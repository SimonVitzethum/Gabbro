module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufDynamik
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufLiftUnit
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.SprungBasis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The callee entry barrier, discharged only at the frame actually reached by
    the active call. Quantifying over an arbitrary outgoing frame is unsound for
    expensive callees; the dynamic form prices exactly `b.auswerten r live`. -/
theorem kostenRestRuf_ausDyn
    (callee : ∀ (u : Ast.Unit) (depth : Nat) (counts : Nat → Option Nat)
      (r : Rahmen) (live : Nat → Bool) (b : Befehl) (name : Option Identifier)
      (calleeCost : Nat),
      (programm u).code[r.pc]? = some b → kostenTaktart b = .ruf →
      (b.auswerten r live).Aktiv →
      ∃ calleeEntry,
        kostenRestAmOrt u (depth - (if r.funktion.isSome then 1 else 0))
          (b.auswerten r live).pc (b.auswerten r live).funktion
          (b.auswerten r live).zaehler = some calleeEntry ∧
        calleeEntry ≤ calleeCost) :
    KostenRestRufAussage := by
  apply kostenRestRuf_of_supply
  intro u depth counts r live out b name current lookup art here outEq active
  obtain ⟨rows, place, profile, slot, placeOwner, value⟩ := kostenRestAmOrt_zeilenform here
  have ownerEq : place.name = name := by
    apply Option.map_injective Subtype.val_injective
    exact placeOwner
  have rowAt : rows[r.pc]? = some (some (⟨name, place.zeile⟩ : KostenRestOrt)) := by
    rw [slot]
    cases place
    simp only [Option.some.injEq, KostenRestOrt.mk.injEq]
    exact ⟨ownerEq, trivial⟩
  obtain ⟨next, extra, successor, shape⟩ :=
    (unitRestProfil_rufSupplyOrt profile).2 r.pc b lookup art name place.zeile rowAt
  have nextAt : rows[r.pc + 1]? = some (some (⟨name, next⟩ : KostenRestOrt)) := by
    simpa only [List.append_nil] using successor
  obtain ⟨calleeEntry, hafter, hle⟩ :=
    callee u depth counts r live b name extra lookup art active
  have hafter' : kostenRestAmOrt u (depth - (if r.funktion.isSome then 1 else 0))
      out.pc out.funktion out.zaehler = some calleeEntry := by
    rw [outEq]
    exact hafter
  refine ⟨next.wert counts, extra, calleeEntry, ?_, ?_, hafter', hle⟩
  · unfold kostenRestAmOrt
    simp only [profile, Option.bind_eq_bind, Option.bind_some, nextAt,
      Option.join_some, Option.map_some, if_true]
  · rw [← value, shape]
    simp only [KostenRestZeile.zahle_wert]
    omega

end Gabbro.Core.Beobachtung
