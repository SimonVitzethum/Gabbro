module

public import Core.Linken.Chirurgie.PrivatSchluss
public import Core.Linken.Chirurgie.KontextGleich
public import Core.Linken.Montage.SegmentEintritt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The interleaved segment data of the open run surgery at a guard use: the acting module and
    context, the relocated entry state at the segment start, the relocated guard use, and for every
    whole tick of the segment either a tick that leaves the acting context unchanged (another
    context, a pause or a protocol step) or a frame-only step of the acting context whose relocated
    successor is the module's own step at the relocated head. Other contexts may interleave. -/
def ChirurgieSegment (plan : Bauplan) : Prop :=
  ∀ (frag : Fragment), linke plan = some frag →
    ∀ (ρ : I.Lauf (frag.einheit plan.plattform)) (_ : I.Laeufe _ ρ)
      (t : I.Schnitt _ ρ) (op : PartielleOperation) (args : Operanden op),
      (kanonischeVerwendung _).bedarf ρ t op args →
      ∃ (m : Modul) (_ : m ∈ plan.module) (off : Nat) (c : Kontext) (i₀ : Nat),
        i₀ ≤ t.val ∧
        Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand i₀)) ∧
        zustandsBedarfBei m.fragment c (zustandImModul off c (ρ.zeit.zustand t.val)) op args ∧
        (∀ j, i₀ ≤ j → j < t.val →
          Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand (j + 1)) =
            Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j)) ∧
        ∀ j, i₀ ≤ j → j < t.val →
          StimmtAmKontext c (ρ.zeit.zustand (j + 1)) (ρ.zeit.zustand j) ∨
          ∃ b : Befehl, b.Privat ∧
            kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand j)) c = some b ∧
            StimmtAmKontext c (zustandImModul off c (ρ.zeit.zustand (j + 1)))
              (b.nach c (zustandImModul off c (ρ.zeit.zustand j)))

/-- The interleaved segment surgery for a private linked whole: the entry half is derived from
    the link, the privacy of the whole's code and the declared entries. -/
theorem chirurgieSegment_privat (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (hwell : EintritteImModulAussage plan) :
    ChirurgieSegment plan :=
  chirurgieSegment_aus_eintritt plan hpriv (eintrittAmSegmentStart plan frag hlink hpriv hwell)

/-- Linker acceptance for a private linked whole with an open module layout. -/
theorem linker_akzeptiert_aus_offen_segment_privat (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (offen : (verknuepfteFragmente plan).hatGeheimeLokale = false)
    (hoff : ∀ m ∈ plan.module, OffenAkzeptiertAussage m plan.plattform)
    (hwell : EintritteImModulAussage plan) :
    Akzeptiert (frag.einheit plan.plattform) :=
  linker_akzeptiert_aus_offen_segment_aus_eintritt plan frag hlink hpriv offen hoff
    (eintrittAmSegmentStart plan frag hlink hpriv hwell)

end Gabbro.Core.Linken
