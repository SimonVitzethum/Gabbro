module

public import Core.Linken.Chirurgie.SegmentLauf
public import Core.Linken.Chirurgie.PrivatSchluss

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Linker acceptance for a private linked whole with an interleaved segment. The segment premise is
    discharged by `offeneLaufChirurgie_segment_mitRegion`; the liveness premise is the one step the
    statement still needs. -/
theorem linker_akzeptiert_aus_offen_segment
    (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (offen : (verknuepfteFragmente plan).hatGeheimeLokale = false)
    (hoff : ∀ m ∈ plan.module, OffenAkzeptiertAussage m plan.plattform)
    (hseg : ChirurgieSegment plan)
    (hregion : ∀ (frag : Fragment), linke plan = some frag →
      ∀ (ρ : I.Lauf (frag.einheit plan.plattform)) (_ : I.Laeufe _ ρ)
        (t : I.Schnitt _ ρ) (i₀ : Nat), i₀ ≤ t.val →
        ∀ j, i₀ ≤ j → j ≤ t.val →
          Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j) =
            Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand i₀)) :
    Akzeptiert (frag.einheit plan.plattform) := by
  apply linker_akzeptiert_aus_offen plan frag hlink hpriv offen hoff
  exact offeneLaufChirurgie_segment_mitRegion plan hseg hregion

/-- The interleaved segment bundle is satisfiable: the guard-free example plan has no guard use to
    cover, and all of its instructions are private. -/
theorem segment_bundle_erfuellbar :
    ∃ plan, (∀ b ∈ (verknuepfteFragmente plan).code, b.Privat) ∧ ChirurgieSegment plan := by
  refine ⟨beispielPlan, ?_, ?_⟩
  · exact beispielRein
  · intro frag hlink ρ hρ t op args need
    obtain ⟨hok, hfrag⟩ := linke_eq_some hlink
    subst hfrag
    rw [bedarf_ist_zustandsBedarf] at need
    obtain ⟨c, b, head, g⟩ := need
    have hmem : b ∈ beispielFragment.code := kopf_mem head
    have gnone : b.guard ((ρ.zeit.zustand t.val).lokal c) = none :=
      beispielGuard b hmem _
    rw [gnone] at g
    cases g

end Gabbro.Core.Linken
