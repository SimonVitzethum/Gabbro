module

public import Core.Linken.Montage.EintritteImBand
public import Core.Linken.Montage.SegmentStart
public import Core.Linken.Chirurgie.SegmentSchluss

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The entry half of the segment surgery: at a guard use there is a module band, an acting
    context and a segment start at which that module is entered. The per-tick data are not part of
    this statement; they are supplied by `segment_daten_aus_eintritt`. The minimal start supplied
    here also carries the segment predicate, so the band and the crash-free span are fixed. -/
def EintrittAmSegmentStartAussage (plan : Bauplan) : Prop :=
  ∀ (frag : Fragment), linke plan = some frag →
    ∀ (ρ : I.Lauf (frag.einheit plan.plattform)) (_ : I.Laeufe _ ρ)
      (t : I.Schnitt _ ρ) (op : PartielleOperation) (args : Operanden op),
      (kanonischeVerwendung _).bedarf ρ t op args →
      ∃ (m : Modul) (_ : m ∈ plan.module) (off : Nat) (c : Kontext) (i₀ : Nat),
        (off, m) ∈ modulBaender plan.module 0 ∧ i₀ ≤ t.val ∧
        Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand i₀)) ∧
        zustandsBedarfBei m.fragment c (zustandImModul off c (ρ.zeit.zustand t.val)) op args ∧
        segmentPredicate plan m off c ρ t.val i₀

/-- The interleaved segment surgery follows from the entry half: the segment predicate supplies
    the band, running status and crash-free span for every tick, and `kopf_im_band'` localizes the
    whole's head to the module even at the synthesized transfer's own slot excluded by the
    predicate. -/
theorem chirurgieSegment_aus_eintritt (plan : Bauplan)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (hstart : EintrittAmSegmentStartAussage plan) :
    ChirurgieSegment plan := by
  intro frag hlink ρ hρ t op args need
  obtain ⟨_, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  obtain ⟨m, hm, off, c, i₀, hband, hle, hentry, hguard, hseg⟩ :=
    hstart (verknuepfteFragmente plan) hlink ρ hρ t op args need
  refine segment_daten_aus_eintritt plan hpriv m hm off c i₀ ρ hρ t op args
    hle hentry hguard ?_ ?_ ?_ ?_
  · exact (segmentPredicate_daten plan m off c ρ t.val i₀ hseg).1
  · exact (segmentPredicate_daten plan m off c ρ t.val i₀ hseg).2.2.2
  · exact (segmentPredicate_daten plan m off c ρ t.val i₀ hseg).2.1
  · intro j hj₀ hj b hb
    have hdaten := segmentPredicate_daten plan m off c ρ t.val i₀ hseg
    apply kopf_im_band' plan (ρ.zeit.zustand j) c b off m hband
      (hdaten.1 j hj₀ (Nat.le_of_lt hj)).1 (hdaten.1 j hj₀ (Nat.le_of_lt hj)).2
    intro hnot
    exact (hdaten.2.2.2 j hj₀ (Nat.le_of_lt hj)) ⟨hnot.1, by rw [hb]; exact hnot.2⟩
    exact hb

/-- Linker acceptance for a private linked whole whose segment entry half is supplied. -/
theorem linker_akzeptiert_aus_offen_segment_aus_eintritt (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (offen : (verknuepfteFragmente plan).hatGeheimeLokale = false)
    (hoff : ∀ m ∈ plan.module, OffenAkzeptiertAussage m plan.plattform)
    (hstart : EintrittAmSegmentStartAussage plan) :
    Akzeptiert (frag.einheit plan.plattform) := by
  exact linker_akzeptiert_aus_offen_segment plan frag hlink hpriv offen hoff
    (chirurgieSegment_aus_eintritt plan hpriv hstart)

end Gabbro.Core.Linken
