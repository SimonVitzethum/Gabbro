module

public import Core.Linken.Montage.Abgeschlossen
public import Core.Linken.Montage.Siegel.Siegel
public import Core.Linken.Montage.Ruhend.Aufwecken
public import Core.Linken.Montage.EintritteImBand
public import Core.Linken.Montage.SegmentChirurgie

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A control instruction at a boundary enters its module: its successor is running, in the band
    and open. The last two come from the backward argument over the crash-free running span, not
    from the refuted running invariant. -/
theorem eintritt_nach_kontrollschritt (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (hρ : I.Laeufe _ ρ)
    (t i k : Nat) (m : Modul) (off : Nat) (c : Kontext) (b : Befehl)
    (u : Zustand) (w : PUnit) (p : Plan) (spur : SchrittSpur Zelle Int)
    (hband : (off, m) ∈ modulBaender plan.module 0)
    (hki : k + 1 = i) (hit : i ≤ t)
    (hseg_i : segmentPredicate plan m off c ρ t i)
    (hhead : kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c = some b)
    (hb : (∃ name args bind, b = .rufe name args bind) ∨ (∃ name, b = .starte name) ∨
      (∃ src typ, b = .zurueck src typ) ∨ b = .rueckVoid)
    (regel : ((verknuepfteFragmente plan).einheit plan.plattform).system.ISchritt
      c (ρ.zeit.zustand k) w [p] u)
    (aus : FuehrtSchrittAus ((verknuepfteFragmente plan).einheit plan.plattform).einrichtung
      k c (ρ.zeit.zustand k) u p spur (ρ.zeit.zustand (k + 1)))
    (hnotclosed_t : ¬ FrameAbgeschlossen (ρ.zeit.zustand t) c) :
    Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand i)) := by
  obtain ⟨_, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  obtain ⟨b', head', idealStep⟩ := regel
  change kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c = some b' at head'
  rw [hhead] at head'
  cases head'
  have hbpriv : b.Privat := hpriv b (kopf_mem hhead)
  have idealPrivat : b.ideal c (ρ.zeit.zustand k) w [p] u := by
    simpa only [system, Schrittform.regel, Schrittform.mitStapelgrenze, Befehl.ideal,
      Fragment.einheit, Beobachtung.Schrankendaten.leer] using idealStep
  obtain ⟨hpl, hu⟩ := (b.ideal_privat hbpriv c (ρ.zeit.zustand k) w [p] u).1 idealPrivat
  have himpl : b.impl c (ρ.zeit.zustand k) w [p] u :=
    (b.impl_privat hbpriv c (ρ.zeit.zustand k) w [p] u).2 ⟨hpl, hu⟩
  obtain ⟨_, hlokal, hstatus, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    b.vollzug_genau_privat hbpriv (w := w) himpl aus
  have hd := segmentPredicate_daten plan m off c ρ t i hseg_i
  have hstatus_i : (ρ.zeit.zustand i).status c = .laeuft := hd.2.1 i (by omega) hit
  have hpc_i : off ≤ ((ρ.zeit.zustand i).lokal c).pc ∧
      ((ρ.zeit.zustand i).lokal c).pc < off + m.fragment.code.length := hd.1 i (by omega) hit
  have hoffen_i : ¬ FrameAbgeschlossen (ρ.zeit.zustand i) c := by
    intro hcl
    exact hnotclosed_t (abgeschlossen_vorwaerts plan (verknuepfteFragmente plan) hlink hpriv
      ρ hρ c i t hit
      (fun j hj hjt => hd.2.1 j hj hjt)
      (fun j hj hjt => hd.2.2.2 j hj hjt) hcl)
  have hlokal_c : (ρ.zeit.zustand (k + 1)).lokal c = u.lokal c := by rw [hlokal]
  have hu_offen : ¬ FrameAbgeschlossen u c := by
    intro hcl
    exact hoffen_i (by
      rw [← hki]
      exact frameAbgeschlossen_nach_lokal c hlokal_c hcl)
  have hurueck : (u.lokal c).rueckgabe = none := by
    by_contra h
    exact hu_offen (Or.inl h)
  have hustopp : (u.lokal c).stopp = none := by
    by_contra h
    exact hu_offen (Or.inr h)
  have hustatus : u.status c = .laeuft := by
    rw [← hstatus, hki]
    exact hstatus_i
  have hpcin : off ≤ (u.lokal c).pc ∧ (u.lokal c).pc < off + m.fragment.code.length := by
    rw [← hlokal, hki]
    exact hpc_i
  exact eintrittszustand_gleich m off c (s := u) (s' := ρ.zeit.zustand i)
    (by rw [← hki, hstatus]) (by rw [← hki, hlokal])
    (eintrittszustand_nach_eigener_adresse plan (verknuepfteFragmente plan) hlink hpriv
      ρ hρ k m off c b u hband hhead hu hustatus hurueck hustopp hpcin hb)

end Gabbro.Core.Linken
