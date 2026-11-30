module

public import Core.Linken.Montage.Abgeschlossen
public import Core.Linken.Montage.Siegel.Siegel
public import Core.Linken.Montage.Ruhend.Aufwecken
public import Core.Linken.Montage.EintritteImBand
public import Core.Linken.Montage.StartEintritt
public import Core.Linken.Montage.Band
public import Core.Linken.Montage.Grenze
public import Core.Linken.Montage.Bruecke
public import Core.Linken.Montage.SegmentChirurgie
public import Core.Linken.Chirurgie.SegmentEintritt
public import Core.Linken.DeckungsZustand
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Statisch

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog
open Gabbro.Core.Ast.InternalState

/-- The control classifier names exactly the four forms that can enter a module. -/
theorem istRufOderRueckkehr_forms (b : Befehl) (h : IstRufOderRueckkehr b = true) :
    (∃ name args bind, b = .rufe name args bind) ∨ (∃ name, b = .starte name) ∨
      (∃ src typ, b = .zurueck src typ) ∨ b = .rueckVoid := by
  cases b with
  | rufe name args bind => exact Or.inl ⟨name, args, bind, rfl⟩
  | starte name => exact Or.inr (Or.inl ⟨name, rfl⟩)
  | zurueck src typ => exact Or.inr (Or.inr (Or.inl ⟨src, typ, rfl⟩))
  | rueckVoid => exact Or.inr (Or.inr (Or.inr rfl))
  | _ => simp only [IstRufOderRueckkehr, Bool.false_eq_true] at h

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

/-- A band member names a module of the plan. -/
theorem modulBaender_hat_modul (ms : List Modul) (start off : Nat) (m : Modul)
    (h : (off, m) ∈ modulBaender ms start) : m ∈ ms := by
  induction ms generalizing start with
  | nil => cases h
  | cons m' rest ih =>
      simp only [modulBaender, List.mem_cons] at h
      rcases h with heq | htail
      · cases heq
        simp only [List.mem_cons]
        exact Or.inl trivial
      · exact List.mem_cons_of_mem _ (ih (start + m'.fragment.code.length) htail)

/-- A context step of another context keeps a context's status unless it is the freshly started
    thread, which was at rest beforehand. -/
theorem status_nach_kontext_anderer (plan : Bauplan) (c0 c : Kontext) (s u v : Zustand)
    (t : Nat) (p : Plan) (sperren : List (Speicher.Etikett Zelle Int)) (ereignisse : List Ereignis)
    (fa : FuehrtAus ((verknuepfteFragmente plan).einheit plan.plattform).einrichtung
      t c0 s u p.aktion sperren ereignisse v)
    (hu : u.status = s.status) :
    v.status c = s.status c ∨ s.status c = .ruht := by
  generalize hA : p.aktion = a at fa
  cases fa with
  | starte ruht =>
      by_cases hthread : (.faden s.naechsterFaden : Kontext) = c
      · exact Or.inr (by simpa only [hthread] using ruht)
      · exact Or.inl (by
          change Function.update u.status (.faden s.naechsterFaden) Status.laeuft c = s.status c
          rw [Function.update_of_ne (fun h => hthread h.symm), hu])
  | _ =>
      exact Or.inl (by
        change u.status c = s.status c
        exact congrFun hu c)

/-- The segment predicate survives to the predecessor when the acting frame and status are
    unchanged and no crash is offered there. -/
theorem segmentPredicate_nach_stimmt (plan : Bauplan) (m : Modul) (off : Nat) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (t k : Nat)
    (hkt : k < t)
    (hP : segmentPredicate plan m off c ρ t (k + 1))
    (hstimm : StimmtAmKontext c (ρ.zeit.zustand (k + 1)) (ρ.zeit.zustand k))
    (hnocrash : ¬ AbsturzAngeboten ((verknuepfteFragmente plan).einheit plan.plattform).katalog
      ρ.hw k) :
    segmentPredicate plan m off c ρ t k := by
  have hkopf : kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c =
      kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand (k + 1)) c := by
    simp only [kopf, ← hstimm.1, ← hstimm.2]
  refine ⟨?_, ?_⟩
  · intro j hj hjle
    by_cases hjk : j = k
    · subst j
      have hdat := segmentPredicate_daten plan m off c ρ t (k + 1) hP
      have hdpc := hdat.1 (k + 1) (by omega) (by omega)
      have hdst := hdat.2.1 (k + 1) (by omega) (by omega)
      have hdnb := hdat.2.2.1 (k + 1) (by omega) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [← hstimm.2] using hdpc.1
      · simpa only [← hstimm.2] using hdpc.2
      · simpa only [← hstimm.1] using hdst
      · intro hbr
        have hbr' : ((ρ.zeit.zustand (k + 1)).lokal c).pc =
            off + m.fragment.code.length - 1 ∧
            kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand (k + 1)) c =
              some (.springe 1) :=
          ⟨by simpa only [← hstimm.2] using hbr.1, by simpa only [hkopf] using hbr.2⟩
        exact hdnb hbr'
    · exact hP.1 j (by omega) hjle
  · intro j hj hjlt
    by_cases hjk : j = k
    · subst j
      exact hnocrash
    · exact hP.2 j (by omega) hjlt

/-- A context that rested before the boundary and runs at its successor entered its module at the
    declared entry: the resting frame survives the wake and the whole's declaration lies in the
    acting band. -/
theorem eintritt_nach_ruhendem_frame (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (hwell : EintritteImModulAussage plan)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (hρ : I.Laeufe _ ρ)
    (m : Modul) (off : Nat) (c : Kontext) (k : Nat)
    (hband : (off, m) ∈ modulBaender plan.module 0)
    (hruht : (ρ.zeit.zustand k).status c = .ruht)
    (hlokal : (ρ.zeit.zustand (k + 1)).lokal c = (ρ.zeit.zustand k).lokal c)
    (hle : off ≤ ((ρ.zeit.zustand (k + 1)).lokal c).pc)
    (hlt : ((ρ.zeit.zustand (k + 1)).lokal c).pc < off + m.fragment.code.length)
    (hclaeuft : (ρ.zeit.zustand (k + 1)).status c = .laeuft) :
    Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand (k + 1))) := by
  obtain ⟨_, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  have hinv := ruhendTraegtEintritt plan (verknuepfteFragmente plan) hlink hpriv ρ hρ k c hruht
  have hpck : ((ρ.zeit.zustand (k + 1)).lokal c).pc =
      ((verknuepfteFragmente plan).eintritte c).getD 0 := by
    rw [hlokal]
    exact hinv.1
  have hr : ((ρ.zeit.zustand (k + 1)).lokal c).rueckgabe = none := by
    rw [hlokal]
    exact hinv.2.1
  have hs : ((ρ.zeit.zustand (k + 1)).lokal c).stopp = none := by
    rw [hlokal]
    exact hinv.2.2
  cases hentry : (verknuepfteFragmente plan).eintritte c with
  | none =>
      have hpc0 : ((ρ.zeit.zustand (k + 1)).lokal c).pc = 0 := by
        rw [hpck, hentry]
        rfl
      have hoff : off = 0 := by omega
      subst off
      exact eintrittszustand_bei_null m 0 c (ρ.zeit.zustand (k + 1)) hpc0 hclaeuft hr hs
  | some q =>
      have hq : ((ρ.zeit.zustand (k + 1)).lokal c).pc = q := by
        rw [hpck, hentry]
        rfl
      have hle' : off ≤ q := by simpa only [← hq] using hle
      have hlt' : q < off + m.fragment.code.length := by simpa only [← hq] using hlt
      have hmEntry : m.fragment.eintritte c = some (q - off) :=
        eintritte_im_band plan c q off m hwell hband hle' hlt' hentry
      have hp : ((ρ.zeit.zustand (k + 1)).lokal c).pc = off + (q - off) := by
        rw [hq]
        omega
      exact eintrittszustand_bei_eintrag m off (q - off) c (ρ.zeit.zustand (k + 1))
        hmEntry hp hclaeuft
        (by simpa only [zustandImModul_lokal_rueckgabe] using hr)
        (by simpa only [zustandImModul_lokal_stopp] using hs)

/-- The entry half of the segment surgery is derived from link, privacy and the declared entries.
    The five boundary cases are bridge, crash, wake, control and the sealed non-control case. -/
theorem eintrittAmSegmentStart (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (hwell : EintritteImModulAussage plan) :
    EintrittAmSegmentStartAussage plan := by
  obtain ⟨_, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  intro ρ hρ t op args need
  rw [bedarf_ist_zustandsBedarf] at need
  rcases need with ⟨c, b, head_t, guard_t⟩
  have needBei : zustandsBedarfBei (verknuepfteFragmente plan) c (ρ.zeit.zustand t.val) op args :=
    ⟨b, head_t, guard_t⟩
  obtain ⟨off, m, hband, hoffle, hofflt, needm⟩ :=
    zustandsBedarfBei_band plan (ρ.zeit.zustand t.val) c op args needBei
  have hm : m ∈ plan.module := modulBaender_hat_modul plan.module 0 off m hband
  have hsaktiv_t := kopf_aktiv (verknuepfteFragmente plan).code (ρ.zeit.zustand t.val) c b head_t
  have hnotbridge_t := guard_head_nicht_bruecke plan (ρ.zeit.zustand t.val) c op args needBei
  have hseg_t := segmentPredicate_bei_guard plan m off c ρ t.val hoffle hofflt
    hsaktiv_t.1 hnotbridge_t
  obtain ⟨i₀, hi₀t, hseg₀, hminimal⟩ := segment_start_existiert plan m off c ρ t.val hseg_t
  have hd₀ := segmentPredicate_daten plan m off c ρ t.val i₀ hseg₀
  have hnotclosed_t : ¬ FrameAbgeschlossen (ρ.zeit.zustand t.val) c := by
    intro hcl
    rcases hcl with hr | hs
    · exact hr hsaktiv_t.2.1
    · exact hs hsaktiv_t.2.2
  have hentry : Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand i₀)) := by
    by_cases hi₀zero : i₀ = 0
    · subst i₀
      exact eintrittszustand_bei_laufstart plan m off c ρ hρ
        (hd₀.1 0 (by omega) hi₀t) (hd₀.2.1 0 (by omega) hi₀t)
    · let k := i₀ - 1
      have hklt : k < t.val := by dsimp [k]; omega
      have hki : k + 1 = i₀ := by dsimp [k]; omega
      have hfail : ¬ segmentPredicate plan m off c ρ t.val k := by
        rcases hminimal with hzero | hmin
        · exact (hi₀zero hzero).elim
        · exact hmin k (by dsimp [k]; omega)
      have hstat_i : (ρ.zeit.zustand i₀).status c = .laeuft := hd₀.2.1 i₀ (by omega) hi₀t
      have hpc_i : off ≤ ((ρ.zeit.zustand i₀).lokal c).pc ∧
          ((ρ.zeit.zustand i₀).lokal c).pc < off + m.fragment.code.length :=
        hd₀.1 i₀ (by omega) hi₀t
      cases ρ.zeit.takt k with
      | wartet label eq hp =>
          exact (grenz_nicht_pause plan m off c ρ t.val k hklt hfail
            (by simpa only [← hki] using hseg₀) label).elim
      | schritt label step =>
          cases step with
          | kontext keinAbsturz bereit regel aus =>
              rename_i u0 plan0 spur0 c0 w0
              have regelK := regel
              obtain ⟨b0, head_k0, idealStep⟩ := regel
              change kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c0 = some b0 at head_k0
              by_cases hcc : c0 = c
              · subst c0
                have head_k : kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand k) c = some b0 := head_k0
                by_cases hcall : IstRufOderRueckkehr b0 = true
                · have hbforms := istRufOderRueckkehr_forms b0 hcall
                  exact eintritt_nach_kontrollschritt plan (verknuepfteFragmente plan) hlink hpriv
                    ρ hρ t.val i₀ k m off c b0 u0 w0 plan0 spur0 hband hki hi₀t hseg₀ head_k
                    hbforms regelK aus hnotclosed_t
                · have hcallfalse : IstRufOderRueckkehr b0 = false := by
                    cases hval : IstRufOderRueckkehr b0 <;> simp_all
                  by_cases hbridge : b0 = .springe 1
                  · subst b0
                    have hbpriv : (Befehl.springe 1).Privat :=
                      hpriv (Befehl.springe 1) (kopf_mem head_k)
                    have idealPrivat : (Befehl.springe 1).ideal c (ρ.zeit.zustand k) w0 [plan0] u0 := by
                      simpa only [system, Schrittform.regel, Schrittform.mitStapelgrenze,
                        Befehl.ideal, Fragment.einheit, Beobachtung.Schrankendaten.leer] using idealStep
                    obtain ⟨hpl, hu⟩ :=
                      ((Befehl.springe 1).ideal_privat hbpriv c (ρ.zeit.zustand k) w0 [plan0] u0).1 idealPrivat
                    have himpl : (Befehl.springe 1).impl c (ρ.zeit.zustand k) w0 [plan0] u0 :=
                      ((Befehl.springe 1).ideal_privat hbpriv c (ρ.zeit.zustand k) w0 [plan0] u0).2 ⟨hpl, hu⟩
                    obtain ⟨_, hlokal, hstatusB, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
                      (Befehl.springe 1).vollzug_genau_privat hbpriv (w := w0) himpl aus
                    have hpcgleich : ((ρ.zeit.zustand (k + 1)).lokal c).pc =
                        ((ρ.zeit.zustand k).lokal c).pc + 1 := by
                      rw [hlokal, hu]
                      simp only [Befehl.nach, Function.update_self, Befehl.auswerten]
                    have hpci : ((ρ.zeit.zustand i₀).lokal c).pc =
                        ((ρ.zeit.zustand k).lokal c).pc + 1 := by
                      rw [← hki]
                      exact hpcgleich
                    have hoffeq : ((ρ.zeit.zustand k).lokal c).pc + 1 = off := by
                      by_contra hne
                      have hltOff : off < ((ρ.zeit.zustand k).lokal c).pc + 1 := by omega
                      have hpckge : off ≤ ((ρ.zeit.zustand k).lokal c).pc := by omega
                      have hpcklt : ((ρ.zeit.zustand k).lokal c).pc <
                          off + m.fragment.code.length := by omega
                      have hsakt := kopf_aktiv (verknuepfteFragmente plan).code
                        (ρ.zeit.zustand k) c (Befehl.springe 1) head_k
                      apply hfail
                      refine ⟨?_, ?_⟩
                      · intro j hj hjle
                        by_cases hjk : j = k
                        · subst j
                          refine ⟨hpckge, hpcklt, hsakt.1, ?_⟩
                          intro hbr
                          have : ((ρ.zeit.zustand i₀).lokal c).pc =
                              off + m.fragment.code.length := by omega
                          omega
                        · exact hseg₀.1 j (by omega) hjle
                      · intro j hj hjlt
                        by_cases hjk : j = k
                        · subst j
                          intro hcr
                          have hc := hcr.2
                          rw [keinAbsturz] at hc
                          cases hc
                        · exact hd₀.2.2.2 j (by omega) hjlt
                    exact eintrittszustand_gleich m off c
                      (s := ρ.zeit.zustand (k + 1))
                      (s' := ρ.zeit.zustand i₀)
                      (by rw [← hki])
                      (by rw [← hki])
                      (eintrittszustand_nach_bruecken_schritt plan (verknuepfteFragmente plan)
                        hlink hpriv (ρ.zeit.zustand k) u0 (ρ.zeit.zustand (k + 1)) k c
                        w0 plan0 spur0 m off head_k hoffeq regelK aus)
                  · exfalso
                    exact hfail (segmentPredicate_am_kontextschritt plan (verknuepfteFragmente plan)
                      hlink hpriv m off hband c ρ k t.val hklt
                      (by simpa only [← hki] using hseg₀) w0 plan0 spur0 u0
                      keinAbsturz regelK aus b0 head_k0 hcallfalse hbridge)
              · have hbpriv0 : b0.Privat := hpriv b0 (kopf_mem head_k0)
                have idealPrivat0 : b0.ideal c0 (ρ.zeit.zustand k) w0 [plan0] u0 := by
                  simpa only [system, Schrittform.regel, Schrittform.mitStapelgrenze,
                    Befehl.ideal, Fragment.einheit, Beobachtung.Schrankendaten.leer] using idealStep
                obtain ⟨_, hu0⟩ :=
                  (b0.ideal_privat hbpriv0 c0 (ρ.zeit.zustand k) w0 [plan0] u0).1 idealPrivat0
                have hstatusu : u0.status = (ρ.zeit.zustand k).status := by
                  rw [hu0, nach_status]
                have hlokalu : u0.lokal c = (ρ.zeit.zustand k).lokal c := by
                  rw [hu0, Befehl.nach_lokal_anderer b0 (fun h => hcc h.symm)]
                have ausK := aus
                rcases ausK with ⟨_, _, sperren, v, fa, _, nextEq⟩
                have hstatusv := status_nach_kontext_anderer plan c0 c (ρ.zeit.zustand k)
                  u0 v k plan0 sperren spur0.aussen fa hstatusu
                have hstatusnext : (ρ.zeit.zustand (k + 1)).status c = v.status c := by
                  rw [nextEq]
                rcases hstatusv with hgl | hruht
                · have hclaeuft_k : (ρ.zeit.zustand k).status c = .laeuft := by
                    rw [hgl] at hstatusnext
                    rw [← hki] at hstat_i
                    rw [hstatusnext] at hstat_i
                    exact hstat_i
                  exfalso
                  apply hfail
                  exact segmentPredicate_nach_stimmt plan m off c ρ t.val k hklt
                   (by simpa only [← hki] using hseg₀)
                    (StimmtAmKontext_nach_kontext_anderer (verknuepfteFragmente plan)
                      plan.plattform ρ.hw k c0 c (ρ.zeit.zustand k) (ρ.zeit.zustand (k + 1))
                      w0 spur0 b0 plan0 hbpriv0 hclaeuft_k (fun h => hcc h) head_k0 u0
                      ⟨b0, head_k0, idealStep⟩ aus)
                    (by intro hcr; have hc := hcr.2; rw [keinAbsturz] at hc; cases hc)
                · have hlokalf : v.lokal = u0.lokal :=
                    fuehrtAus_lokal_erhaelt _ k c0 (ρ.zeit.zustand k) u0 v
                      plan0.aktion sperren spur0.aussen fa
                  have hlokalnext : (ρ.zeit.zustand (k + 1)).lokal c = (ρ.zeit.zustand k).lokal c := by
                    rw [nextEq, hlokalf, hlokalu]
                  exact eintrittszustand_gleich m off c (s := ρ.zeit.zustand (k + 1))
                    (s' := ρ.zeit.zustand i₀) (by rw [← hki]) (by rw [← hki])
                    (eintritt_nach_ruhendem_frame plan (verknuepfteFragmente plan) hlink hpriv
                      hwell ρ hρ m off c k hband hruht hlokalnext
                      (by simpa only [← hki] using (hd₀.1 i₀ (by omega) hi₀t).1)
                      (by simpa only [← hki] using (hd₀.1 i₀ (by omega) hi₀t).2)
                      (by simpa only [← hki] using hstat_i))
          | antwort keinA astep =>
              obtain ⟨_, _, _, hnext⟩ := astep
              have hstatusgl : (ρ.zeit.zustand (k + 1)).status c = (ρ.zeit.zustand k).status c := by
                rw [hnext]
                rfl
              have hclaeuft_k : (ρ.zeit.zustand k).status c = .laeuft := by
                rw [← hstatusgl, hki]
                exact hstat_i
              exfalso
              apply hfail
              exact segmentPredicate_nach_stimmt plan m off c ρ t.val k hklt
                  (by simpa only [← hki] using hseg₀)
                (by
                  constructor
                  · rw [hnext]
                    rfl
                  · rw [hnext]
                    rfl)
                (by intro hcr; have hc := hcr.2; rw [keinA] at hc; cases hc)
          | interrupt keinInt istep =>
              have istepK := istep
              obtain ⟨kk, irq, cc, nmi, _, _, _, hruhtcc, _, _, hnextI⟩ := istep
              by_cases hcw : c = cc
              · subst cc
                exact eintrittszustand_gleich m off c (s := ρ.zeit.zustand (k + 1))
                  (s' := ρ.zeit.zustand i₀) (by rw [← hki]) (by rw [← hki])
                  (eintritt_nach_ruhendem_frame plan (verknuepfteFragmente plan) hlink hpriv
                    hwell ρ hρ m off c k hband hruhtcc
                    (by rw [hnextI]; rfl)
                    (by simpa only [← hki] using hpc_i.1)
                    (by simpa only [← hki] using hpc_i.2)
                    (by simpa only [← hki] using hstat_i))
              · have hstatusgl : (ρ.zeit.zustand (k + 1)).status c = (ρ.zeit.zustand k).status c := by
                  rw [hnextI]
                  simp only [Zustellzustand, Zustandseintritt]
                  rw [Function.update_of_ne (fun h => hcw h)]
                have hclaeuft_k : (ρ.zeit.zustand k).status c = .laeuft := by
                  rw [← hstatusgl, hki]
                  exact hstat_i
                exfalso
                apply hfail
                exact segmentPredicate_nach_stimmt plan m off c ρ t.val k hklt
                  (by simpa only [← hki] using hseg₀)
                  (StimmtAmKontext_nach_interrupt c istepK hclaeuft_k)
                  (by intro hcr; have hc := hcr.2; rw [keinInt] at hc; cases hc)
          | iommu dma =>
              have hnocrash : ¬ AbsturzAngeboten ((verknuepfteFragmente plan).einheit
                  plan.plattform).katalog ρ.hw k := by
                intro hoffer
                have hc := I.absturz_am_schnitt ((verknuepfteFragmente plan).einheit
                  plan.plattform) ρ hoffer
                rw [label] at hc
                cases hc.1
              have hstatusgl := (StimmtAmKontext_nach_iommu c dma).1
              have hclaeuft_k : (ρ.zeit.zustand k).status c = .laeuft := by
                rw [← hstatusgl, hki]
                exact hstat_i
              exfalso
              apply hfail
              exact segmentPredicate_nach_stimmt plan m off c ρ t.val k hklt
                  (by simpa only [← hki] using hseg₀)
                (StimmtAmKontext_nach_iommu c dma) hnocrash
          | absturz crash =>
              exact eintrittszustand_gleich m off c (s := ρ.zeit.zustand (k + 1))
                (s' := ρ.zeit.zustand i₀) (by rw [← hki]) (by rw [← hki])
                (grenz_eintrag_nach_absturz plan (verknuepfteFragmente plan) hlink m hm off c
                  ρ k crash.1 (by simpa only [← hki] using hstat_i)
                  (by simpa only [← hki] using hpc_i))
  exact ⟨m, hm, off, c, i₀, hband, hi₀t, hentry, needm, hseg₀⟩

end Gabbro.Core.Linken
