module

public import Core.Linken.Chirurgie.PrivatZiel

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- If a band ends at `p = off + len` and `p` lies in another band of the same layout, that other
    band starts at `p`. The bands are laid out back to back, so a boundary position cannot fall
    strictly inside a later band. -/
theorem modulBaender_grenze (ms : List Modul) (start : Nat) :
    ∀ o m, (o, m) ∈ modulBaender ms start →
    ∀ p o' m', (o', m') ∈ modulBaender ms start →
      p = o + m.fragment.code.length →
      o' ≤ p ∧ p < o' + m'.fragment.code.length →
      o' = p := by
  induction ms generalizing start with
  | nil => intro o m h; cases h
  | cons m0 rest ih =>
    intro o m hmem p o' m' hmem' hp hb
    simp only [modulBaender, List.mem_cons] at hmem hmem'
    rcases hmem with heq | htail
    · cases heq
      rcases hmem' with heq' | htail'
      · cases heq'
        omega
      · have hge := modulBaender_ge rest (start + m0.fragment.code.length) o' m' htail'
        omega
    · rcases hmem' with heq' | htail'
      · cases heq'
        have hge := modulBaender_ge rest (start + m0.fragment.code.length) o m htail
        omega
      · exact ih (start + m0.fragment.code.length) o m htail p o' m' htail' hp hb

/-- The generated library transfer at the last slot of a module lands at offset zero of the
    following module. Relocation of the successor frame is entry form (iii): the acting context
    runs, has no return value and no stop reason, and its relocated position is zero. -/
theorem eintrittszustand_nach_bruecke (plan : Bauplan) (m : Modul) (off' : Nat) (c : Kontext)
    (s : Zustand)
    (head : kopf (verknuepfteFragmente plan).code s c = some (.springe 1))
    (hpc' : (s.lokal c).pc + 1 = off') :
    Eintrittszustand m (zustandImModul off' c ((Befehl.springe 1).nach c s)) := by
  have hsakt := kopf_aktiv (verknuepfteFragmente plan).code s c (Befehl.springe 1) head
  apply eintrittszustand_bei_null m off' c ((Befehl.springe 1).nach c s)
  · simp only [Befehl.nach, Function.update_self, Befehl.auswerten]
    exact hpc'
  · simpa only [Befehl.nach, Function.update_self] using hsakt.1
  · simp only [Befehl.nach, Function.update_self, Befehl.auswerten]
    exact hsakt.2.1
  · simp only [Befehl.nach, Function.update_self, Befehl.auswerten]
    exact hsakt.2.2

/-- An entry state survives equality of the whole status and local maps. -/
theorem eintrittszustand_gleich (m : Modul) (off : Nat) (c : Kontext) {s s' : Zustand}
    (hstatus : s'.status = s.status) (hlokal : s'.lokal = s.lokal) :
    Eintrittszustand m (zustandImModul off c s) → Eintrittszustand m (zustandImModul off c s') := by
  intro h
  unfold zustandImModul at h ⊢
  rw [hstatus, hlokal]
  exact h

/-- A context step of the linked whole whose head is the synthesized library transfer enters the
    following module at offset zero. The machine transfer of a private instruction changes neither
    the acting status nor the acting frame, so the entry state lives at the whole's successor state. -/
theorem eintrittszustand_nach_bruecken_schritt (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (s u s' : Zustand) (j : Nat) (c : Kontext) (w : PUnit) (p : Plan)
    (spur : SchrittSpur Zelle Int)
    (m : Modul) (off' : Nat)
    (head : kopf (verknuepfteFragmente plan).code s c = some (.springe 1))
    (hpc' : (s.lokal c).pc + 1 = off')
    (regel : (frag.einheit plan.plattform).system.ISchritt c s w [p] u)
    (aus : FuehrtSchrittAus (frag.einheit plan.plattform).einrichtung j c s u p spur s') :
    Eintrittszustand m (zustandImModul off' c s') := by
  obtain ⟨hok, hfrag⟩ := linke_eq_some hlink
  subst frag
  obtain ⟨b, headregel, idealStep⟩ := regel
  change kopf (verknuepfteFragmente plan).code s c = some b at headregel
  rw [head] at headregel
  cases headregel
  have hbpriv : (Befehl.springe 1).Privat := hpriv (Befehl.springe 1) (kopf_mem head)
  have hu : u = (Befehl.springe 1).nach c s :=
    ((Befehl.springe 1).ideal_privat hbpriv c s w [p] u).1 (by
      simpa only [Befehl.ideal, system, Schrittform.regel, Schrittform.mitStapelgrenze,
        Fragment.einheit, Beobachtung.Schrankendaten.leer] using idealStep) |>.2
  have himpl : (Befehl.springe 1).impl c s w [p] u :=
    (Befehl.springe 1).impl_privat hbpriv c s w [p] u |>.2 ⟨by
      simpa only [Befehl.ideal, system, Schrittform.regel, Schrittform.mitStapelgrenze,
        Fragment.einheit, Beobachtung.Schrankendaten.leer] using idealStep, hu⟩
  obtain ⟨_, hlokal, hstatus, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    (Befehl.springe 1).vollzug_genau_privat hbpriv (w := w) himpl aus
  apply eintrittszustand_gleich m off' c (s' := s')
  · exact hstatus
  · exact hlokal
  · rw [hu]
    exact eintrittszustand_nach_bruecke plan m off' c s head hpc'

end Gabbro.Core.Linken
