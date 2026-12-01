/-
  File:      core/Core/Ast/Semantik/Runtime/Unterbrechung/BeweiseFair.lean
  Subject:   Proofs for the two fairness duties: `sendeLiefert` closes `SendeLiefertAussage`
              over the named selection-fairness row `AuswahlFair`, `zaehlerUmlauf` closes
              `ZaehlerUmlaufAussage` over the counter row `ZaehlerZeile` with
              `ZaehlerLebendigAussage`. The positive witnesses are fair runs built below;
              the negative legs (`_nichtTrivial`) stay in `Beweise`.
-/
module

public import Core.Ast.Semantik.Runtime.Unterbrechung.Aussagen
public import Core.Ast.Semantik.Runtime.Unterbrechung.Quelllauf
import Core.Beobachtung.Fluss.Fragment
import Core.Sicherheit.Laufkonstruktion

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog Beobachtung

private def softwareAngebot : Nat → Gelegenheit
  | 1 => { Fortschritt.angebotV 0 with interrupts := [.softwareZustellen 0 (0, 0) 0] }
  | t => { Fortschritt.angebotV (t + 1) with interrupts := [] }

private def softwareLauf : HwLauf := ⟨softwareAngebot, Fortschritt.HV.politik, (fun _ => false)⟩

private theorem softwareLauf_konform :
    softwareLauf.konform Plattform.x86_64.katalog Fortschritt.HV := by
  have ohneSignale (i : Nat) (ursprung : (Nat × Nat) → Nat → Unterbrechung → Prop) :
      AngebotGueltig Plattform.x86_64.katalog Fortschritt.HV
        { Fortschritt.angebotV i with interrupts := [] } ursprung := by
    have gut := Fortschritt.gueltigV i
    exact ⟨gut.1, gut.2.1, fun _ mem => (List.not_mem_nil mem).elim, gut.2.2.2.1, gut.2.2.2.2⟩
  refine ⟨rfl, fun t => ?_⟩
  cases t with
  | zero => exact ohneSignale 1 _
  | succ t =>
    cases t with
    | zero =>
      have gut := Fortschritt.gueltigV 0
      refine ⟨gut.1, gut.2.1, ?_, gut.2.2.2.1, gut.2.2.2.2⟩
      intro signal mem
      change signal ∈ [.softwareZustellen 0 (0, 0) 0] at mem
      cases List.mem_singleton.mp mem
      exact ⟨Nat.zero_lt_succ 0, Fortschritt.hsupV, rfl, rfl, rfl, fun _ => rfl⟩
    | succ t => exact ohneSignale (t + 3) _

/-- A canonical loaded program sends at cut zero. Both machines use the same selected offer and
    trace at cut one, enter the same handler, and remove the queued raise. -/
theorem software_zustellung_erfuellbar :
    let E := (Fragment.einzel (.sendeUnterbrechung 0 0)).einheit .x86_64
    ∃ (h : Katalog.Umgebung) (start : AussenStart) (hw : HwLauf)
      (queued entered : Zustand) (ingress : SchrittSpur Zelle Int),
      let z := (I.startzustand E start).2
      Hardware E.katalog h ∧ E.ZulStart h start ∧ hw.konform E.katalog h ∧
      E.laden start (h.lade E.bild) = some z ∧
      ImplSchritt E.einrichtung E.system E.katalog hw 0 z (.kontext eintritt (), ⟨[], []⟩) queued ∧
      I.Schritt E.einrichtung E.system E.katalog hw 0 z (.kontext eintritt (), ⟨[], []⟩) queued ∧
      ImplSchritt E.einrichtung E.system E.katalog hw 1 queued (.interrupt (0, 0), ingress) entered ∧
      I.Schritt E.einrichtung E.system E.katalog hw 1 queued (.interrupt (0, 0), ingress) entered ∧
      ingress.aussen = [.interrupt 0 (.maskierbar 0 0) .handler] ∧
      (hw.angebot 0).interrupts = [] ∧
      (hw.angebot 1).zustellSignal = some (.softwareZustellen 0 (0, 0) 0) ∧
      SoftwareUrsprung queued hw 1 0 (0, 0) (.maskierbar 0 0) ∧
      z.software = [] ∧ queued.software = [⟨0, 0, 0, none⟩] ∧ entered.software = [] ∧
      entered.geliefert = [(0, 0)] ∧ (entered.kerne 0).laeuft = some Fortschritt.Hv := by
  let b := Befehl.sendeUnterbrechung 0 0
  let p := Fragment.einzel b
  let E := p.einheit .x86_64
  have hardware : Hardware E.katalog Fortschritt.HV := Fortschritt.fairV.hardware
  obtain ⟨start, zul⟩ := zulStart_erfuellbar (bild := E.bild) hardware
    Sicherheit.Laufkonstruktion.bild_gueltig
  let z := (I.startzustand E start).2
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ 0)
  have kZero : k = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (zul.2.2.2.1 0 k assigned).2)
  subst k
  have ready : KannSchreiten softwareLauf 0 eintritt z := by
    refine ⟨0, rfl, ?_, rfl⟩
    change (if some 0 = start.assignment 0 then some eintritt else none) = some eintritt
    rw [assigned, ite_eq_left rfl]
  have priv : b.Privat := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  let queued := b.maschinennach 0 eintritt z (b.nach eintritt z)
  have send := b.vollzug E.einrichtung 0 eintritt z priv
  have impl := (b.impl_privat priv eintritt z () [_] (b.nach eintritt z)).2 ⟨rfl, rfl⟩
  have ideal := (b.ideal_privat priv eintritt z () [_] (b.nach eintritt z)).2 ⟨rfl, rfl⟩
  let event := Ereignis.interrupt 0 Fortschritt.irqV .handler
  let label := aussenEtikett E.einrichtung event
  obtain ⟨graph, append⟩ := Speicher.Zustand.schritt_ohne_lesen
    (Z := queued.graph) Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig
    .aussen label (fun impossible => nomatch impossible)
  let entered := { Zustellzustand queued (softwareLauf.angebot 1) 0 (0, 0) Fortschritt.irqV Fortschritt.Hv false with graph := graph }
  let ingress : SchrittSpur Zelle Int := ⟨[(.aussen, label)], [event]⟩
  have origin : SoftwareUrsprung queued softwareLauf 1 0 (0, 0) Fortschritt.irqV :=
    ⟨Nat.zero_lt_succ 0, rfl, 0, none, rfl, List.mem_cons_self⟩
  have delivery : UnterbrechungsSchritt E.einrichtung softwareLauf 1 (0, 0) queued ingress entered :=
    ⟨0, Fortschritt.irqV, Fortschritt.Hv, false, rfl,
      ⟨Nat.le_refl _, Nat.zero_le _, origin, List.not_mem_nil, rfl⟩,
      NimmtUnterbrechung.handler_bei ⟨rfl, rfl⟩ (Nat.le_refl _), rfl, rfl,
      .cons (.ohne (Or.inl rfl)) append (.nil _), rfl⟩
  exact ⟨Fortschritt.HV, start, softwareLauf, queued, entered, ingress,
    hardware, zul, softwareLauf_konform, fragment_geladen p .x86_64 (Katalog.hardware_to_core hardware) zul,
    .kontext rfl ready ⟨b, rfl, impl⟩ send, .kontext rfl ready ⟨b, rfl, ideal⟩ send,
    .interrupt rfl delivery, .interrupt rfl delivery, rfl, rfl, rfl, origin, rfl, rfl, rfl, rfl, rfl⟩

/-- A fair witness offer: every cut raises line 0 at priority 0 and selects it with its
    own origin. The raise sits at index 0, the selection names the cut as its origin. -/
private def fairAngebot : Nat → Gelegenheit
  | t => ⟨none, fun _ => true, [.erhoben 0 (.maskierbar 0 0), .zustellen 0 (t, 0) (.maskierbar 0 0)],
      fun _ => false, false, false, t⟩

/-- A fair witness run over the reference policy. -/
private def fairLauf : HwLauf :=
  ⟨fairAngebot,
    (Katalog.Umgebung.referenz Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer)).politik, (fun _ => false)⟩

/-- A raise in the fair witness sits at index 0 and names line 0 at priority 0. -/
private theorem fairAngebot_erhoben {t i kern : Nat} {irq : Unterbrechung}
    (raise : (fairAngebot t).interrupts[i]? = some (.erhoben kern irq)) :
    i = Nat.zero ∧ kern = Nat.zero ∧ irq = .maskierbar 0 0 := by
  cases i with
  | zero =>
    have h0 : (fairAngebot t).interrupts[Nat.zero]? =
        some (.erhoben 0 (.maskierbar 0 0)) := rfl
    rw [h0] at raise
    cases raise
    exact ⟨rfl, rfl, rfl⟩
  | succ n =>
    cases n with
    | zero =>
      have h1 : (fairAngebot t).interrupts[Nat.succ Nat.zero]? =
          some (.zustellen 0 (t, 0) (.maskierbar 0 0)) := rfl
      rw [h1] at raise
      cases raise
    | succ m =>
      have hn : (fairAngebot t).interrupts[Nat.succ (Nat.succ m)]? = none := rfl
      rw [hn] at raise
      cases raise

/-- The fair witness is selection-fair: every raise is selected at its own cut. -/
private theorem fairLauf_fair :
    AuswahlFair (Katalog.Umgebung.referenz Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer))
      fairLauf := by
  intro t i kern irq raise _hk _sup
  obtain ⟨hi, hk0, hirq⟩ := fairAngebot_erhoben raise
  subst hi
  subst hk0
  subst hirq
  refine ⟨t, (t, 0), Nat.le_refl t, ?_, ?_⟩
  · rfl
  · cases t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n => exact ⟨Nat.le_refl _, rfl⟩

/-- A counter witness offer: every cut raises the row's trap line; the counter is the cut. -/
private def zaehlerAngebot : Nat → Gelegenheit
  | t => ⟨none, fun _ => true, [.erhoben 0 (.maskierbar 32 0)], fun _ => false, false, false, t⟩

/-- A counter witness run over the reference policy. -/
private def zaehlerLauf : HwLauf :=
  ⟨zaehlerAngebot,
    (Katalog.Umgebung.referenz Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer)).politik, (fun _ => false)⟩

/-- The counter witness raises the trap line of the x86-64 row at every cut. -/
private theorem zaehlerLauf_lebendig :
    ZaehlerLebendigAussage .x86_64
      (Katalog.Umgebung.referenz Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer))
      zaehlerLauf := by
  intro _hziel t kern hk _cyc
  have hk1 : kern < 1 := hk
  have hk0 : kern = 0 := Nat.lt_one_iff.mp hk1
  subst hk0
  refine ⟨t, 0, Nat.le_refl t, ?_⟩
  rfl

/-- **A sent interrupt is selected** (proof of `SendeLiefertAussage`): the row at the raise cut. -/
theorem sendeLiefert : SendeLiefertAussage := by
  intro h run t vektor kern i fair raise hk sup
  exact fair t i kern _ raise hk sup

/-- **The bound raises the trap line** (proof of `ZaehlerUmlaufAussage`): the row at the bound cut. -/
theorem zaehlerUmlauf : ZaehlerUmlaufAussage := by
  intro p h run t kern leb hziel hk cyc
  obtain ⟨t', i, le, raise⟩ := leb hziel t kern hk cyc
  refine ⟨t', p.zaehlerZeile.trap, le, ?_, i, raise⟩
  rw [hziel]
  exact p.zaehlerZeile_unterstuetzt

/-- The premises of `SendeLiefertAussage` hold jointly: a fair raise exists. -/
theorem sendeLiefert_erfuellbar :
    ∃ (h : Katalog.Umgebung) (run : HwLauf) (t vektor kern i : Nat),
      AuswahlFair h run ∧
      (run.angebot t).interrupts[i]? = some (.erhoben kern (.maskierbar vektor 0)) ∧
      kern < h.kernzahl ∧ h.ziel.unterstuetzt (.maskierbar vektor 0) := by
  refine ⟨Katalog.Umgebung.referenz Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer),
    fairLauf, 0, 0, 0, 0, fairLauf_fair, rfl, by decide, ?_⟩
  show (Plattform.x86_64.ziel.unterstuetzt (.maskierbar 0 0))
  simp only [ZielDaten.unterstuetzt, Plattform.ziel]
  decide

/-- The premises of `ZaehlerUmlaufAussage` hold jointly: the row's bound is reached and raised. -/
theorem zaehlerUmlauf_erfuellbar :
    ∃ (p : Plattform) (h : Katalog.Umgebung) (run : HwLauf) (t kern : Nat),
      ZaehlerLebendigAussage p h run ∧ h.ziel = p.ziel ∧ kern < h.kernzahl ∧
      (run.angebot t).cycles = p.zaehlerZeile.schranke := by
  refine ⟨.x86_64,
    Katalog.Umgebung.referenz Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer),
    zaehlerLauf, Plattform.x86_64.zaehlerZeile.schranke, 0,
    zaehlerLauf_lebendig, rfl, by decide, rfl⟩

/-- A silent offer: no core selected, no raises, no deliveries, counter equal to the cut. -/
private def stillAngebot : Nat → Gelegenheit
  | t => ⟨none, fun _ => true, [], fun _ => false, false, false, t⟩

/-- A silent run over the reference policy: the counter advances but nothing is ever raised. -/
private def stillLauf : HwLauf :=
  ⟨stillAngebot,
    (Katalog.Umgebung.referenz Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer)).politik,
    (fun _ => false)⟩

/-- The liveness premise bundle is jointly satisfiable: the counter witness raises the trap line. -/
theorem zaehlerLebendig_erfuellbar :
    ∃ (p : Plattform) (h : Katalog.Umgebung) (run : HwLauf),
      ZaehlerLebendigAussage p h run :=
  ⟨.x86_64,
    Katalog.Umgebung.referenz Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer),
    zaehlerLauf, zaehlerLauf_lebendig⟩

/-- Liveness is not vacuous: the silent run reaches the bound but never raises the trap line. -/
theorem zaehlerLebendig_nichtTrivial :
    ∃ (p : Plattform) (h : Katalog.Umgebung) (run : HwLauf),
      ¬ ZaehlerLebendigAussage p h run := by
  refine ⟨.x86_64,
    Katalog.Umgebung.referenz Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer),
    stillLauf, ?_⟩
  intro hleb
  obtain ⟨t', i, _, hraise⟩ :=
    hleb rfl (Plattform.x86_64.zaehlerZeile.schranke) 0 (by decide) rfl
  have hempty : (stillLauf.angebot t').interrupts = [] := rfl
  rw [hempty] at hraise
  have hnone : (([] : List InterruptSignal)[i]? = none) := rfl
  rw [hnone] at hraise
  cases hraise

end Gabbro.Core.Ast.Semantik
