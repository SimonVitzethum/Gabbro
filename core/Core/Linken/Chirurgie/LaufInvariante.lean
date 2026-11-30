module

public import Core.Linken.GegenbeispielVerknuepft

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The proposed run invariant: a running context carries no outstanding return value and no stop
    reason. This definition is stated so the model rule it needs can be refuted explicitly. -/
def LaeufendTraegtKeinenAbschluss (frag : Fragment) (platform : Plattform)
    (ρ : I.Lauf (frag.einheit platform)) : Prop :=
  ∀ j c, (ρ.zeit.zustand j).status c = .laeuft →
    ((ρ.zeit.zustand j).lokal c).rueckgabe = none ∧
      ((ρ.zeit.zustand j).lokal c).stopp = none

/-- A frame with no stored continuation answers a `rueckVoid` with a finished stop reason and no
    return value. This is the local half of the counterexample; the frame's status field is not
    touched by the evaluation, so a running context keeps its status while gaining a stop reason. -/
theorem rueckVoid_auswerten_stopp (r : Rahmen) (hstack : r.fortsetzungen = []) :
    (Befehl.auswerten .rueckVoid r).stopp = some .fertig ∧
      (Befehl.auswerten .rueckVoid r).rueckgabe = none := by
  rw [Befehl.auswerten, Rahmen.rueckkehr, hstack]
  exact ⟨rfl, rfl⟩

/-- A fragment whose only instruction returns without a value. Its entry frame has no stored
    continuation, so the return writes a stop reason while the status map still says `laeuft`. -/
def fragRV : Fragment := codeFrag [.rueckVoid]

def modulRV : Modul :=
  { name := "rv", inhalt := .roh fragRV, exporte := [], importe := [] }

def planRV : Bauplan :=
  { module := [modulRV], abhaengigkeiten := [], plattform := .x86_64, einstieg := "rv" }

def E_rv : Einheit := (verknuepfteFragmente planRV).einheit .x86_64

theorem planRV_code : (verknuepfteFragmente planRV).code = [.rueckVoid] := rfl

theorem rv_system_kopf (s : Zustand) (c : Kontext) :
    E_rv.system.kopf s c = kopf (verknuepfteFragmente planRV).code s c := rfl

theorem rv_boot_status_entry (s : AussenStart) :
    ((I.startzustand E_rv s).2).status eintritt = .laeuft := rfl

theorem rv_boot_status_other (s : AussenStart) (c : Kontext) (hne : c ≠ eintritt) :
    ((I.startzustand E_rv s).2).status c = .ruht := by
  show (if c = eintritt then Status.laeuft else Status.ruht) = .ruht
  rw [if_neg hne]

theorem rv_boot_dispatch (s : AussenStart) (k : Nat) (assigned : s.assignment 0 = some k) :
    (((I.startzustand E_rv s).2).kerne k).laeuft = some eintritt := by
  show (if some k = s.assignment 0 then some eintritt else none) = some eintritt
  rw [assigned]
  exact if_pos rfl

theorem rv_kopf_ruht {s : Zustand} {c : Kontext}
    (h : s.status c = .ruht) : kopf (verknuepfteFragmente planRV).code s c = none := by
  simp only [kopf, h]

theorem rv_start_fortsetzungen (s : AussenStart) :
    ((I.startzustand E_rv s).2.lokal eintritt).fortsetzungen = [] := by
  simp only [I.startzustand, Zustand.start, E_rv, Fragment.einheit, startdaten, if_true,
    Rahmen.start]

theorem rv_start_pc (s : AussenStart) : ((I.startzustand E_rv s).2.lokal eintritt).pc = 0 := by
  simp only [I.startzustand, Zustand.start, E_rv, Fragment.einheit, startdaten, if_true,
    Rahmen.start]

theorem rv_start_rueckgabe_stopp (s : AussenStart) :
    ((I.startzustand E_rv s).2.lokal eintritt).rueckgabe = none ∧
      ((I.startzustand E_rv s).2.lokal eintritt).stopp = none := by
  simp only [I.startzustand, Zustand.start, E_rv, Fragment.einheit, startdaten, if_true,
    Rahmen.start, true_and]

/-- The witness hardware is conformant for the return fragment. -/
theorem rv_konformHw (h : Umgebung) (s : AussenStart) (zul : E_rv.ZulStart h s)
    (k : Nat) (assigned : s.assignment 0 = some k) :
    (hwLinked h k).konform E_rv.katalog h := by
  unfold HwLauf.konform
  refine ⟨rfl, fun i => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro core hc
    cases hc
    exact (zul.2.2.2.1 0 k assigned).2
  · intro core hc
    cases hc
  · intro signal mem
    exact (List.not_mem_nil mem).elim
  · intro e hd
    cases hd
  · intro hmed
    rcases hmed with hmed | hcrash
    · cases hmed
    · cases hcrash

/-- Forcing the first ideal step of the return fragment: the run takes the `rueckVoid` step and its
    successor agrees with the concrete transfer. -/
theorem rv_forceStep (ρ : I.Lauf E_rv) (hρ : I.Laeufe E_rv ρ)
    (t : Nat) (k : Nat) (b : Befehl) (sPre : Zustand)
    (hNoCrash : (ρ.hw.angebot t).crash = false)
    (hCore : (ρ.hw.angebot t).core = some k)
    (hNoInt : (ρ.hw.angebot t).interrupt = fun _ => false)
    (hNoInts : ∀ i, (ρ.hw.angebot i).interrupts = [])
    (hNoDel : (ρ.hw.angebot t).delivery = fun _ => false)
    (hFrei : ρ.belegt t = none)
    (hEqL : (ρ.zeit.zustand t).lokal = sPre.lokal)
    (hEqS : (ρ.zeit.zustand t).status = sPre.status)
    (hEqK : (ρ.zeit.zustand t).kerne = sPre.kerne)
    (hEqF : (ρ.zeit.zustand t).fragen = sPre.fragen)
    (hEqR : Zustand.regionLive (ρ.zeit.zustand t) = Zustand.regionLive sPre)
    (hHead : kopf (verknuepfteFragmente planRV).code sPre eintritt = some b)
    (hPriv : b.klasse = .lokal ∨ b.klasse = .ruf)
    (hReady : KannSchreiten ρ.hw t eintritt sPre)
    (hStPre : ∀ c, c ≠ eintritt → sPre.status c = .ruht)
    (hFrPre : sPre.fragen = []) :
    (∃ ev, ρ.zeit.spur t = some ev) ∧
      (ρ.zeit.zustand (t + 1)).lokal = (b.nach eintritt sPre).lokal ∧
      (ρ.zeit.zustand (t + 1)).status = (b.nach eintritt sPre).status ∧
      (ρ.zeit.zustand (t + 1)).kerne = (b.nach eintritt sPre).kerne ∧
      (ρ.zeit.zustand (t + 1)).fragen = [] ∧
      Zustand.regionLive (ρ.zeit.zustand (t + 1)) = Zustand.regionLive (b.nach eintritt sPre) := by
  have hReadyT : KannSchreiten ρ.hw t eintritt (ρ.zeit.zustand t) := by
    obtain ⟨kk, hg, hd, hs⟩ := hReady
    refine ⟨kk, hg, ?_, ?_⟩
    · rw [hEqK]
      exact hd
    · rw [hEqS]
      exact hs
  have headT : kopf (verknuepfteFragmente planRV).code (ρ.zeit.zustand t) eintritt = some b := by
    simp only [kopf, hEqS, hEqL]
    exact hHead
  have stepT : I.Schritt E_rv.einrichtung E_rv.system E_rv.katalog ρ.hw t
      (ρ.zeit.zustand t) (.kontext eintritt (), ⟨[], []⟩)
      (b.maschinennach t eintritt (ρ.zeit.zustand t) (b.nach eintritt (ρ.zeit.zustand t))) :=
    .kontext hNoCrash hReadyT
      ⟨b, headT, (b.ideal_privat (hPriv.elim Or.inl (Or.inr ∘ Or.inl)) eintritt (ρ.zeit.zustand t) () [_] _).2 ⟨rfl, rfl⟩⟩
      (b.vollzug E_rv.einrichtung _ _ _ (hPriv.elim Or.inl (Or.inr ∘ Or.inl)))
  have hsome : ∃ ev, ρ.zeit.spur t = some ev := by
    cases hsp : ρ.zeit.spur t with
    | none =>
      exfalso
      obtain ⟨maxA, _⟩ := (hρ.2.2.2.2).1
      exact (maxA t hsp hFrei _ _ stepT).elim
    | some ev => exact ⟨ev, rfl⟩
  obtain ⟨ev, hev⟩ := hsome
  have htakt := ρ.zeit.takt t
  rw [hev] at htakt
  cases htakt with
  | schritt label step =>
    cases step with
    | kontext _ bereit regel aus =>
      rename_i u0 plan0 spur0 c0 w0 kab0
      by_cases heq : c0 = eintritt
      · subst heq
        obtain ⟨b', head', ideal'⟩ := regel
        have hb' : b' = b := by
          rw [rv_system_kopf, headT] at head'
          cases head'
          rfl
        subst b'
        obtain ⟨same, after⟩ :=
          (b.ideal_privat (hPriv.elim Or.inl (Or.inr ∘ Or.inl)) eintritt (ρ.zeit.zustand t) w0 [plan0] u0).1 ideal'
        cases same
        cases after
        obtain ⟨rahmen, _, sperren, v, fuehrt, _, hstate⟩ := aus
        rcases b.plan_privat_aktion (hPriv.elim Or.inl (Or.inr ∘ Or.inl)) ((ρ.zeit.zustand t).lokal eintritt) with hL|⟨v1,a1,hL⟩|⟨g1,hL⟩|⟨v2,k2,hL⟩|⟨l3,k3,p3,hL⟩
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | intern =>
          refine ⟨⟨ev, hev⟩, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hstate]
            simp only [Befehl.nach, hEqL, hEqR]
          · rw [hstate]
            simp only [Befehl.nach, hEqS]
          · rw [hstate]
            simp only [Befehl.nach, hEqK]
          · rw [hstate]
            simp only [Befehl.nach, hEqF, hFrPre]
          · rw [hstate, regionLive_graph_irrelevant, Befehl.nach_regionLive, hEqR,
              ← Befehl.nach_regionLive]
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .maskiere v1 a1 := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | maskiere _ _ =>
          have hI : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := by
            rcases hPriv with h|h <;> simp only [Befehl.plan, Schrittform.plan, Befehl.form, Wirkungsklasse.plan, h, Semantik.plan]
          rw [hI] at hL
          cases hL
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .prioritaet g1 := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | prioritaet _ =>
          have hI : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := by
            rcases hPriv with h|h <;> simp only [Befehl.plan, Schrittform.plan, Befehl.form, Wirkungsklasse.plan, h, Semantik.plan]
          rw [hI] at hL
          cases hL
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .sende v2 k2 := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | sende _ _ _ =>
          have hI : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := by
            rcases hPriv with h|h <;> simp only [Befehl.plan, Schrittform.plan, Befehl.form, Wirkungsklasse.plan, h, Semantik.plan]
          rw [hI] at hL
          cases hL
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .leite l3 k3 p3 := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | leite _ _ _ =>
          have hI : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := by
            rcases hPriv with h|h <;> simp only [Befehl.plan, Schrittform.plan, Befehl.form, Wirkungsklasse.plan, h, Semantik.plan]
          rw [hI] at hL
          cases hL
      · exfalso
        obtain ⟨b', head', _⟩ := regel
        have hruht : (ρ.zeit.zustand t).status c0 = .ruht := by
          rw [hEqS]
          exact hStPre c0 heq
        rw [rv_system_kopf, rv_kopf_ruht hruht] at head'
        cases head'
    | antwort _ reply =>
      exfalso
      obtain ⟨offered, _, _, _⟩ := reply
      obtain ⟨q, hmem, _, _⟩ := offered.2.2.2.1
      rw [hEqF, hFrPre] at hmem
      exact (List.not_mem_nil hmem).elim
    | interrupt _ enters =>
      exfalso
      obtain ⟨kk, irq, cc, nmi, _, haus, _, _, _, _, _⟩ := enters
      have hoffer := haus.2.2.2.2
      rw [Gelegenheit.zustellAuswahl_leer (hNoInts t)] at hoffer
      cases hoffer
    | absturz crash =>
      exfalso
      have hcon := crash.1.2
      rw [hNoCrash] at hcon
      exact Bool.false_ne_true hcon
    | iommu dma => exact (Bool.false_ne_true (by assumption)).elim
  | wartet label _ _ =>
    cases label

/-- The running-context invariant is false in the model: there is a valid ideal run of the linked
    return fragment whose first successor still runs the entry context but carries a stop reason. -/
theorem laeufend_traegt_keinen_abschluss_widerlegt :
    ∃ (ρ : I.Lauf E_rv) (hρ : I.Laeufe E_rv ρ),
      ¬ LaeufendTraegtKeinenAbschluss fragRV .x86_64 ρ := by
  obtain ⟨h, hwF, hardwareH, fairH⟩ :=
    katalog_nichtLeer E_rv.katalog (Plattform.katalog_wohlgeformt .x86_64)
  have imageH : E_rv.bild.gueltig E_rv.katalog.plattform.ziel :=
    Sicherheit.Laufkonstruktion.bild_gueltig
  obtain ⟨s, zul⟩ := zulStart_erfuellbar hardwareH imageH
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ _)
  obtain ⟨zeit, init⟩ := Zeitlauf.existiert
    (I.Schritt E_rv.einrichtung E_rv.system E_rv.katalog (hwLinked h k))
    (I.startzustand E_rv s).2
  have pauseOk : ∀ t z,
      KeinSchritt (I.Schritt E_rv.einrichtung E_rv.system E_rv.katalog (hwLinked h k)) t z →
        ¬ AbsturzAngeboten E_rv.katalog (hwLinked h k) t :=
    fun t z _ offer => Bool.false_ne_true offer.2
  let ρ : I.Lauf E_rv :=
    ⟨s, h, hwLinked h k, zeit.erlaubePausen pauseOk, fun _ => none⟩
  have hρ : I.Laeufe E_rv ρ :=
    ⟨hardwareH, rv_konformHw h s zul k assigned, zul, init,
      zeit.erlaubePausen_maximal pauseOk _ (fun _ => rfl), (fun _ _ h => nomatch h), rfl⟩
  have init0 : ρ.zeit.zustand 0 = (I.startzustand E_rv s).2 := init
  have baseL : (ρ.zeit.zustand 0).lokal = ((I.startzustand E_rv s).2).lokal := by
    rw [init0]
  have baseS : (ρ.zeit.zustand 0).status = ((I.startzustand E_rv s).2).status := by
    rw [init0]
  have baseK : (ρ.zeit.zustand 0).kerne = ((I.startzustand E_rv s).2).kerne := by
    rw [init0]
  have baseF : (ρ.zeit.zustand 0).fragen = ((I.startzustand E_rv s).2).fragen := by
    rw [init0]
  have baseR : Zustand.regionLive (ρ.zeit.zustand 0) =
      Zustand.regionLive ((I.startzustand E_rv s).2) := by
    rw [init0]
  have hwCrash : ∀ t, (ρ.hw.angebot t).crash = false := fun t => rfl
  have hwCore : ∀ t, (ρ.hw.angebot t).core = some k := fun t => rfl
  have hwInt : ∀ t, (ρ.hw.angebot t).interrupt = fun _ => false := fun t => rfl
  have hwInts : ∀ i, (ρ.hw.angebot i).interrupts = [] := fun i => rfl
  have hwDel : ∀ t, (ρ.hw.angebot t).delivery = fun _ => false := fun t => rfl
  have hwFrei : ∀ t, ρ.belegt t = none := fun t => rfl
  have hStPre : ∀ (sPre : Zustand) (c : Kontext), c ≠ eintritt →
      sPre.status = ((I.startzustand E_rv s).2).status → sPre.status c = .ruht := by
    intro sPre c hne heq
    rw [heq]
    exact rv_boot_status_other s c hne
  have readyAt : ∀ (sPre : Zustand) (t : Nat),
      sPre.kerne = ((I.startzustand E_rv s).2).kerne →
      sPre.status = ((I.startzustand E_rv s).2).status →
      KannSchreiten ρ.hw t eintritt sPre := by
    intro sPre t hK hS
    refine ⟨k, hwCore t, ?_, ?_⟩
    · rw [hK]
      exact rv_boot_dispatch s k assigned
    · rw [hS]
      exact rv_boot_status_entry s
  have head0 : kopf (verknuepfteFragmente planRV).code ((I.startzustand E_rv s).2) eintritt =
      some .rueckVoid := by
    have hstatus := rv_boot_status_entry s
    have hr := (rv_start_rueckgabe_stopp s).1
    have hs := (rv_start_rueckgabe_stopp s).2
    have hpc := rv_start_pc s
    simp only [kopf, hstatus, hr, hs, Option.isNone_none, if_true, hpc, planRV_code,
      List.getElem?_cons_zero]
  have st0 := rv_forceStep ρ hρ 0 k .rueckVoid ((I.startzustand E_rv s).2)
    (hwCrash 0) (hwCore 0) (hwInt 0) hwInts (hwDel 0) (hwFrei 0)
    baseL baseS baseK baseF baseR
    head0 (Or.inl rfl) (readyAt _ _ rfl rfl)
    (fun c hne => hStPre _ c hne rfl) (by rfl)
  have hstatus1 : (ρ.zeit.zustand 1).status eintritt = .laeuft := by
    rw [st0.2.2.1]
    change ((I.startzustand E_rv s).2).status eintritt = .laeuft
    exact rv_boot_status_entry s
  have hstopp1 : ((ρ.zeit.zustand 1).lokal eintritt).stopp = some .fertig := by
    rw [st0.2.1]
    simp only [Befehl.nach, Function.update_self, Befehl.auswerten, Rahmen.rueckkehr,
      rv_start_fortsetzungen s, Option.isSome_none, Bool.false_eq_true, if_false]
  refine ⟨ρ, hρ, ?_⟩
  intro hinv
  have hconj := hinv 1 eintritt hstatus1
  rw [hstopp1] at hconj
  cases hconj.2

end Gabbro.Core.Linken
