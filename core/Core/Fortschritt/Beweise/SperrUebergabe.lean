module

public import Core.Fortschritt.SperrFair

/-
  The handover and crash witnesses of the lock progress legs: the two-deep handover shape the release
  guard must admit, and the refutations of the unscoped persistence premise.
-/

@[expose] public section

namespace Gabbro.Core.Fortschritt

open Gabbro.Core.Maschine
open Gabbro.Core.Katalog
open Gabbro.Core.Annahme
open Gabbro.Core.Beobachtung

variable {L Ort Wert Raum Lok Grund Bedingung Wahl F : Type} [DecidableEq L]
variable {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl F}

/-- The exact two-deep handover shape the release guard must admit: the stuck holder in front,
    `A` at the head, the waiter `B` at position one — all by computation. -/
theorem w_pos1 : (⟨some stuckHalter, [A, B]⟩ : SperrZustand).schlange[1]? = some B := rfl

theorem w_besitzer :
    (⟨some stuckHalter, [A, B]⟩ : SperrZustand).besitzer = some stuckHalter := rfl

theorem w_besitzer_ne : stuckHalter ≠ B :=
  fun h => Nat.succ_ne_self 1 (Kontext.faden.inj h)

theorem w_AB_ne : A ≠ B :=
  fun h => Nat.succ_ne_self 0 (Kontext.faden.inj h).symm

theorem w_nodup : [A, B].Nodup :=
  List.nodup_cons.mpr
    ⟨fun h => w_AB_ne (List.mem_singleton.mp h),
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩

theorem w_ticketH : SperrSchritt .ticket stuckHalter SperrZustand.frei ⟨none, [stuckHalter]⟩ :=
  .ticket (fun h => nomatch h) List.not_mem_nil

theorem w_nimmtH : (⟨none, [stuckHalter]⟩ : SperrZustand).Nimmt stuckHalter
    ⟨some stuckHalter, []⟩ :=
  .frei _ _

theorem w_gibtH : (⟨some stuckHalter, [A, B]⟩ : SperrZustand).Gibt stuckHalter
    ⟨some A, [B]⟩ :=
  .besitzer _ _

theorem w_uebergabe1 : SperrZustand.abgeben ⟨some stuckHalter, [A, B]⟩ = ⟨some A, [B]⟩ :=
  rfl

theorem w_uebergabe2 : SperrZustand.abgeben ⟨some A, [B]⟩ = ⟨some B, []⟩ := rfl

/-- A handover with a later release refutes the unscoped persistence premise — the old
    `WartePraemissen.hbleibt` cannot hold on any run that hands the lock over and lets the
    waiter release it. -/
theorem bleibt_bricht_nach_abgabe {ρ : Maschine.Lauf E} {l : L} {c : Kontext} {a : Nat}
    (hbleibt : ∀ t s, a ≤ t → ρ.zeit.zustand t = some s →
      (s.sperren l).besitzer ≠ some c → c ∈ (s.sperren l).schlange)
    {b s_b : Nat} {_s : Zustand L Ort Wert Raum Lok Grund}
    (hab : a ≤ b) (_hzb : ρ.zeit.zustand b = some _s)
    (_hown : (_s.sperren l).besitzer = some c)
    {t : Nat} {s : Zustand L Ort Wert Raum Lok Grund}
    (hlt : b ≤ t) (hzt : ρ.zeit.zustand t = some s)
    (hfr : (s.sperren l).besitzer ≠ some c) (hweg : c ∉ (s.sperren l).schlange) :
    False :=
  hweg (hbleibt t s (hab.trans hlt) hzt hfr)

/-- A crash refutes the unscoped persistence premise — the restart wipes the queue while the
    waiter is not the owner. -/
theorem bleibt_bricht_bei_absturz {ρ : Maschine.Lauf E} {l : L} {c : Kontext} {a k : Nat}
    (hbleibt : ∀ t s, a ≤ t → ρ.zeit.zustand t = some s →
      (s.sperren l).besitzer ≠ some c → c ∈ (s.sperren l).schlange)
    {sk s' : Zustand L Ort Wert Raum Lok Grund}
    (hle : a ≤ k)
    (hz1 : ρ.zeit.zustand (k + 1) = some s')
    (hcrash : AbsturzSchritt E.einrichtung.persistenzRegion E.einrichtung.wiederanlauf
      E.katalog ρ.hw k sk absturzSpur s') :
    False := by
  have hq := hbleibt (k + 1) s' (Nat.le_succ_of_le hle) hz1 ?_
  · have hempty := (absturz_leert_schlange (l := l) hcrash).1
    rw [hempty] at hq
    exact (List.not_mem_nil hq).elim
  · have hfree := (absturz_leert_schlange (l := l) hcrash).2
    rw [hfree]
    intro hcontra
    nomatch hcontra


end Gabbro.Core.Fortschritt
