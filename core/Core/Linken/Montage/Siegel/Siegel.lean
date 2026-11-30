module

public import Core.Linken.Montage.Siegel.Versiegelung
public import Core.Linken.Montage.StartEintritt
public import Core.Linken.Montage.Bruecke

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog
open Gabbro.Core.Ast.InternalState

/-- A non-call, non-bridge instruction at a segment boundary leaves the acting context in the
    module band: its successor is a sealed static target or a fall-through that cannot cross a
    band boundary. This is the seal half of the minimality argument for the segment start. -/
theorem pc_im_band_am_kontextschritt
    (plan : Bauplan) (frag : Fragment) (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (m : Modul) (off : Nat) (hband : (off, m) ∈ modulBaender plan.module 0) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (k t : Nat)
    (hkt : k < t) (hP : segmentPredicate plan m off c ρ t (k + 1))
    (w : PUnit) (p : Plan) (spur : SchrittSpur Zelle Int) (u : Zustand)
    (regel : ((verknuepfteFragmente plan).einheit plan.plattform).system.ISchritt
      c (ρ.zeit.zustand k) w [p] u)
    (aus : FuehrtSchrittAus ((verknuepfteFragmente plan).einheit plan.plattform).einrichtung
      k c (ρ.zeit.zustand k) u p spur (ρ.zeit.zustand (k + 1)))
    (b : Befehl) (head : kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c = some b)
    (hcall : IstRufOderRueckkehr b = false) (hnotbridge : b ≠ .springe 1) :
    off ≤ ((ρ.zeit.zustand k).lokal c).pc ∧
      ((ρ.zeit.zustand k).lokal c).pc < off + m.fragment.code.length := by
  obtain ⟨_, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  have hbpriv : b.Privat := hpriv b (kopf_mem head)
  obtain ⟨b0, hi, idealStep⟩ := regel
  change kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c = some b0 at hi
  rw [head] at hi
  cases hi
  have idealPrivat : b.ideal c (ρ.zeit.zustand k) w [p] u := by
    simpa only [system, Schrittform.regel, Schrittform.mitStapelgrenze, Befehl.ideal,
      Fragment.einheit, Beobachtung.Schrankendaten.leer] using idealStep
  obtain ⟨hpl, hu⟩ := (b.ideal_privat hbpriv c (ρ.zeit.zustand k) w [p] u).1 idealPrivat
  have himpl : b.impl c (ρ.zeit.zustand k) w [p] u :=
    (b.impl_privat hbpriv c (ρ.zeit.zustand k) w [p] u).2 ⟨hpl, hu⟩
  obtain ⟨_, hlokal, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    b.vollzug_genau_privat hbpriv (w := w) himpl aus
  let r := (ρ.zeit.zustand k).lokal c
  let live := Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand k)
  have hlokal_c : (ρ.zeit.zustand (k + 1)).lokal c = b.auswerten r live := by
    rw [hlokal, hu]
    simp only [Befehl.nach, Function.update_self, r, live]
  have hpcP := (segmentPredicate_daten plan m off c ρ t (k + 1) hP).1
    (k + 1) (by omega) (by omega)
  by_cases hmove : (b.auswerten r live).pc = r.pc
  · have heq : ((ρ.zeit.zustand (k + 1)).lokal c).pc = ((ρ.zeit.zustand k).lokal c).pc := by
      rw [hlokal_c]
      exact hmove
    simpa only [heq] using hpcP
  · have hsaktiv := kopf_aktiv (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c b head
    have hstop : (b.auswerten r live).stopp = none :=
      auswerten_stopp_bei_move b r live hcall hsaktiv.2.2 hmove
    have hnach := nachfolgerPcSchnitt b r live hcall hstop hmove
    have hnach' : ((ρ.zeit.zustand (k + 1)).lokal c).pc ∈
        schnittSprungZiele b ((ρ.zeit.zustand k).lokal c).pc ∪
          {((ρ.zeit.zustand k).lokal c).pc + 1} := by
      simpa only [hlokal_c] using hnach
    have hvers := versiegelt_aus_link hlink
    have hleacc : Fragment.leer.code.length ≤ ((ρ.zeit.zustand k).lokal c).pc := by
      simp only [Fragment.leer, List.length_nil, Nat.zero_le]
    rcases kopf_foldl_versiegelt plan.module Fragment.leer (ρ.zeit.zustand k) c b
        hvers hleacc hnotbridge head with
      ⟨o, m0, letzter, hband0, hlo0, hhi0, hzi, hsealm0, hend⟩
    have hpos : ((ρ.zeit.zustand k).lokal c).pc - o < m0.fragment.code.length := by omega
    have hpceq : o + (((ρ.zeit.zustand k).lokal c).pc - o) =
        ((ρ.zeit.zustand k).lokal c).pc := by omega
    have hpcInBand0 : o ≤ ((ρ.zeit.zustand (k + 1)).lokal c).pc ∧
        ((ρ.zeit.zustand (k + 1)).lokal c).pc < o + m0.fragment.code.length := by
      by_cases hfall : ((ρ.zeit.zustand (k + 1)).lokal c).pc =
          ((ρ.zeit.zustand k).lokal c).pc + 1
      · by_cases hlt : ((ρ.zeit.zustand k).lokal c).pc + 1 < o + m0.fragment.code.length
        · omega
        · exfalso
          have heqend : ((ρ.zeit.zustand k).lokal c).pc + 1 = o + m0.fragment.code.length := by
            omega
          have hposlast : (((ρ.zeit.zustand k).lokal c).pc - o) + 1 =
              m0.fragment.code.length := by omega
          have hheadm : kopf m0.fragment.code (zustandImModul o c (ρ.zeit.zustand k)) c = some b :=
            kopf_im_band plan (ρ.zeit.zustand k) c b o m0 hband0 hlo0 hhi0 hnotbridge head
          have hslot : m0.fragment.code[((ρ.zeit.zustand k).lokal c).pc - o]? = some b := by
            have := kopf_code hheadm
            simpa only [zustandImModul_lokal_pc] using this
          by_cases hl : letzter = true
          · have htotal0 := hend hl
            have htotalm := modulBaender_ende plan.module 0 off m hband
            have hpc'eq : ((ρ.zeit.zustand (k + 1)).lokal c).pc =
                o + m0.fragment.code.length := by omega
            omega
          · have hclosed : istAbschluss b = true := by
              rcases istAbschluss_am_ende m0 letzter hsealm0
                (((ρ.zeit.zustand k).lokal c).pc - o) b hposlast hslot with htrue | hcl
              · exact (hl htrue).elim
              · exact hcl
            have hnofall := auswerten_nicht_fallthrough_am_ende b r live
              (((ρ.zeit.zustand k).lokal c).pc - o) m0.fragment.code.length hposlast
              hcall hzi hclosed
            have hpc'aus : (b.auswerten r live).pc = r.pc + 1 := by
              rw [← hlokal_c, hfall]
            exact hnofall hpc'aus
      · have ht : ((ρ.zeit.zustand (k + 1)).lokal c).pc ∈
            schnittSprungZiele b ((ρ.zeit.zustand k).lokal c).pc := by
          rcases (List.mem_union_iff.mp hnach') with htmem | htmem
          · exact htmem
          · have hsingle : ((ρ.zeit.zustand (k + 1)).lokal c).pc ∈
                [((ρ.zeit.zustand k).lokal c).pc + 1] := htmem
            rw [List.mem_singleton] at hsingle
            exact (hfall hsingle).elim
        have hback := sprungZielInnen_rueck
          (((ρ.zeit.zustand k).lokal c).pc - o) m0.fragment.code.length b hzi
        have ho_le : o ≤ ((ρ.zeit.zustand (k + 1)).lokal c).pc := by
          have htshift : ((ρ.zeit.zustand (k + 1)).lokal c).pc ∈
              schnittSprungZiele b (o + (((ρ.zeit.zustand k).lokal c).pc - o)) := by
            rw [hpceq]
            exact ht
          exact schnittSprungZiele_ge hback htshift
        have htpos : ((ρ.zeit.zustand (k + 1)).lokal c).pc - o ∈
            schnittSprungZiele b (((ρ.zeit.zustand k).lokal c).pc - o) := by
          have htshift : o + (((ρ.zeit.zustand (k + 1)).lokal c).pc - o) ∈
              schnittSprungZiele b (o + (((ρ.zeit.zustand k).lokal c).pc - o)) := by
            rw [Nat.add_sub_of_le ho_le, hpceq]
            exact ht
          exact schnittSprungZiele_verschoben_zurueck hback htshift
        have hlt' : ((ρ.zeit.zustand (k + 1)).lokal c).pc - o < m0.fragment.code.length :=
          sprungZielInnen_ziele (((ρ.zeit.zustand k).lokal c).pc - o)
            m0.fragment.code.length b hpos hcall hzi _ htpos
        exact ⟨ho_le, by omega⟩
    have hbandeq := modulBaender_eindeutig plan.module 0
      ((ρ.zeit.zustand (k + 1)).lokal c).pc o m0 hband0 hpcInBand0 off m hband hpcP
    have ho_eq : o = off := congrArg Prod.fst hbandeq
    have hm_eq : m0 = m := congrArg Prod.snd hbandeq
    subst off
    subst m
    exact ⟨hlo0, hhi0⟩

/-- The seal lemma: a non-call context step at the predecessor of a minimal segment start keeps
    the segment predicate at that predecessor, contradicting minimality. -/
theorem segmentPredicate_am_kontextschritt
    (plan : Bauplan) (frag : Fragment) (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (m : Modul) (off : Nat) (hband : (off, m) ∈ modulBaender plan.module 0) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (k t : Nat)
    (hkt : k < t) (hP : segmentPredicate plan m off c ρ t (k + 1))
    (w : PUnit) (p : Plan) (spur : SchrittSpur Zelle Int) (u : Zustand)
    (keinAbsturz : (ρ.hw.angebot k).crash = false)
    (regel : ((verknuepfteFragmente plan).einheit plan.plattform).system.ISchritt
      c (ρ.zeit.zustand k) w [p] u)
    (aus : FuehrtSchrittAus ((verknuepfteFragmente plan).einheit plan.plattform).einrichtung
      k c (ρ.zeit.zustand k) u p spur (ρ.zeit.zustand (k + 1)))
    (b : Befehl) (head : kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c = some b)
    (hcall : IstRufOderRueckkehr b = false) (hnotbridge : b ≠ .springe 1) :
    segmentPredicate plan m off c ρ t k := by
  have hpc := pc_im_band_am_kontextschritt plan frag hlink hpriv m off hband c ρ k t hkt hP
    w p spur u regel aus b head hcall hnotbridge
  have hsaktiv := kopf_aktiv (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c b head
  refine ⟨?_, ?_⟩
  · intro j hj hjle
    by_cases hjk : j = k
    · subst j
      refine ⟨hpc.1, hpc.2, hsaktiv.1, ?_⟩
      intro hbr
      have hbbridge : b = .springe 1 := by
        have hheadbridge := hbr.2
        rw [head] at hheadbridge
        exact Option.some.inj hheadbridge
      exact hnotbridge hbbridge
    · have hjge : k + 1 ≤ j := by omega
      exact hP.1 j hjge hjle
  · intro j hj hjlt
    by_cases hjk : j = k
    · subst j
      intro hcrash
      have hc : (ρ.hw.angebot k).crash = true := hcrash.2
      rw [keinAbsturz] at hc
      cases hc
    · have hjge : k + 1 ≤ j := by omega
      exact hP.2 j hjge hjlt

end Gabbro.Core.Linken
