module

public import Core.Linken.Chirurgie.PrivatSchluss
public import Core.Linken.Chirurgie.Satz.KontextGleich
public import Core.Linken.Montage.SegmentEintritt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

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
