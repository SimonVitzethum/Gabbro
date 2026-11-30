module

public import Core.Linken.Chirurgie.Takt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The fresh entry frame of a context: the loader frame of its own body, positioned at the
    context's declared entry. This is the frame the boot path installs on every resting context. -/
def Eintrittsframe (frag : Fragment) (platform : Plattform) (c : Kontext) : Rahmen :=
  { Rahmen.start frag.eingang with
    platform := platform
    pc := (frag.eintritte c).getD 0 }

/-- A resting context at boot carries its fresh entry frame. -/
theorem eintrittsframe_bei_start (frag : Fragment) (platform : Plattform) (a : AussenStart)
    {c : Kontext} (hruht : (I.startzustand (frag.einheit platform) a).2.status c = .ruht) :
    (I.startzustand (frag.einheit platform) a).2.lokal c = Eintrittsframe frag platform c := by
  by_cases hce : c = eintritt
  · subst c
    simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, if_true] at hruht
    cases hruht
  · simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, hce, if_false,
      Eintrittsframe, Rahmen.start]

/-- A restart rebuilds every resting context's frame from the same boot data. -/
theorem eintrittsframe_nach_absturz (frag : Fragment) (platform : Plattform)
    (ρ : I.Lauf (frag.einheit platform)) (j : Nat) (s' : Zustand)
    (step : AbsturzSchritt (frag.einheit platform).einrichtung.persistenzRegion
      (frag.einheit platform).einrichtung.wiederanlauf
      (frag.einheit platform).katalog ρ.hw j (ρ.zeit.zustand j) absturzSpur s')
    {c : Kontext} (hruht : s'.status c = .ruht) :
    s'.lokal c = Eintrittsframe frag platform c := by
  rw [step.genau.2] at hruht ⊢
  by_cases hce : c = eintritt
  · subst c
    simp only [Fragment.einheit, einrichtung, Zustand.wiederanlauf, Zustand.start, startdaten,
      if_true] at hruht
    cases hruht
  · simp only [Fragment.einheit, einrichtung, Zustand.wiederanlauf, Zustand.start, startdaten,
      hce, if_false, Eintrittsframe, Rahmen.start]

end Gabbro.Core.Linken
