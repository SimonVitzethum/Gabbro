module
public import Core.Katalog.Auswahl
public import Core.Katalog.IommuIngress
public import Core.Katalog.VirtUnit

@[expose] public section

namespace Gabbro.Core.Katalog

/-- The public projection supplied to the outside policy. Context and request-instance identities
    belong to the composed machine's events. -/
inductive AussenEreignis where
  | frage (q : Frage)
  | antwort (q : Frage) (a : Antwort)

abbrev AussenVerlauf := List (Nat × AussenEreignis)

/-- A total policy even on histories with no corresponding program run. The same policy can be used
    for runs with different requests. The snapshot at a cut may reflect prior outside interactions. -/
structure AussenPolitik where
  sicht : Nat → AussenVerlauf → AussenSicht
  antwort : Nat → AussenVerlauf → Frage → Entscheidung
  dma : Nat → AussenVerlauf → Endpunkt → GeraetePhase → Option DmaZugriff
  /-- IOMMU input is exogenous even before a requester has a mapped or lent byte. -/
  iommu : Nat → Option IommuOffer := fun _tick => none

structure Umgebung where
  ziel : ZielDaten
  systemAbi : SystemAbi
  kernzahl : Nat
  float : GleitHardware
  ladeBild : Bild → Ladung
  translate : MmuSicht → Nat → Nat → Nat → Speicherdienst → Except MmuFehler (Nat × Nat)
  pages : Seitenbestand → SeitenEreignis → Seitenbestand → Prop
  interrupt : Maske → Unterbrechung → Eintritt
  medium : Strecke → PersistZustand → PersistEreignis → PersistZustand → Prop
  politik : AussenPolitik

/-- The validated environment supplies topology independently of the image loader's contents. -/
def Umgebung.lade (h : Umgebung) (bild : Bild) : Ladung :=
  { h.ladeBild bild with kernzahl := h.kernzahl }

/-- The entire outside policy is governed by the selected rows. A permitted DMA operation uses only
    the currently supplied loan. For replies, only a fixing row fixes the answer — a hardware
    device as silicon, or the hosted question through the OS row (`os`, legacy
    `.endpoint .hosted`); firmware, foreign callers and all other outside software answer
    unbounded outside events. -/
structure Hardware (k : Katalog) (h : Umgebung) : Prop where
  katalog : KatalogWohlgeformt k
  ziel : h.ziel = k.plattform.ziel
  abi : h.systemAbi = k.plattform.systemAbi
  kerne : 0 < h.kernzahl
  float : nativeFloat h.float
  lader : ∀ b : Bild, b.gueltig h.ziel → lader h.ziel (b.beobachtung (h.lade b))
  mmu : h.translate = uebersetze h.ziel
  pages : h.pages = SeitenSchritt h.ziel
  interrupts : h.interrupt = unterbrechungen
  persistence : ∀ r s e t, h.medium r s e t ↔ k.enthaelt .persistence ∧ persistenz r s e t
  antwort : ∀ time history q, wirdFixiert k q →
    h.politik.antwort time history q = atomar k.plattform (h.politik.sicht time history) q
  dma : ∀ time history e phase access, h.politik.dma time history e phase = some access →
    k.enthaelt (.endpoint e) ∧ isHardwareEndpoint e = true ∧
      ∃ d l, k.plattform.geraet e = some d ∧ dma d phase l access

/-- The optional virtualization row. Availability is per core and configuration, including the
    ability to enforce every mandatory control. The same row applies to all backends. -/
def VirtUnitAussage (k : Katalog) (h : Umgebung) (u : VirtUnit) : Prop :=
  ∀ entry request result, u.step entry request result ↔
    k.enthaelt .virtUnit ∧ entry.core < h.kernzahl ∧ u.supports entry.core entry.config = true ∧
      entry.permits h.ziel request result

/-- External delivery identifies a hardware raise. Software delivery requests an entry
    produced by a machine send, whose presence is checked at the machine boundary. -/
inductive InterruptSignal where
  | erhoben (kern : Nat) (irq : Unterbrechung)
  | zustellen (kern : Nat) (id : Nat × Nat) (irq : Unterbrechung)
  | softwareZustellen (kern : Nat) (id : Nat × Nat) (vektor : Nat)

/-- The exogenous opportunities at a hardware cut, including raised interrupts and delivery attempts. -/
structure Gelegenheit where
  core : Option Nat
  interrupt : Nat → Bool
  interrupts : List InterruptSignal
  delivery : Endpunkt → Bool
  medium : Bool
  crash : Bool
  cycles : Nat

def Gelegenheit.zustellSignal (g : Gelegenheit) : Option InterruptSignal :=
  g.interrupts.findSome? fun
    | .erhoben .. => none
    | signal => some signal

/-- The external-only projection used by hardware selection fairness. -/
def Gelegenheit.interruptAuswahl (g : Gelegenheit) : Option (Nat × (Nat × Nat) × Unterbrechung) :=
  match g.zustellSignal with
  | some (.zustellen kern id irq) => some (kern, id, irq)
  | some (.erhoben ..) | some (.softwareZustellen ..) | none => none

def Gelegenheit.zustellAuswahl (g : Gelegenheit) : Option (Nat × (Nat × Nat) × Unterbrechung) :=
  match g.zustellSignal with
  | some (.softwareZustellen kern id vektor) => some (kern, id, .maskierbar vektor 0)
  | some (.erhoben ..) | some (.zustellen ..) | none => g.interruptAuswahl

def Gelegenheit.softwareAuswahl (g : Gelegenheit) : Bool :=
  match g.zustellSignal with
  | some (.softwareZustellen ..) => true
  | some (.erhoben ..) | some (.zustellen ..) | none => false

theorem Gelegenheit.zustellAuswahl_leer {g : Gelegenheit} (leer : g.interrupts = []) :
    g.zustellAuswahl = none := by
  simp only [zustellAuswahl, interruptAuswahl, zustellSignal, leer, List.findSome?_nil]

/-- A delivery consumes the cut's single transition opportunity. Multiple raises can
    still be recorded at that cut, and a crash takes precedence over delivery. -/
def Gelegenheit.interruptGueltig (g : Gelegenheit) (h : Umgebung)
    (ursprung : (Nat × Nat) → Nat → Unterbrechung → Prop) : InterruptSignal → Prop
  | .erhoben kern irq => kern < h.kernzahl ∧ h.ziel.unterstuetzt irq
  | .zustellen kern id irq =>
    kern < h.kernzahl ∧ h.ziel.unterstuetzt irq ∧ g.interrupt kern = true ∧
      g.interruptAuswahl = some (kern, id, irq) ∧ ursprung id kern irq ∧
      g.core = none ∧ ∀ e, g.delivery e = false
  | .softwareZustellen kern id vektor =>
    kern < h.kernzahl ∧ h.ziel.unterstuetzt (.maskierbar vektor 0) ∧ g.interrupt kern = true ∧
      g.zustellSignal = some (.softwareZustellen kern id vektor) ∧
      g.core = none ∧ ∀ e, g.delivery e = false

/-- Infinite hardware input even where the composed implementation run stops at a finite cut. -/
structure HwLauf where
  angebot : Nat → Gelegenheit
  politik : AussenPolitik
  iommuGelegenheit : Nat → Bool := fun _tick => false

/-- The controller uses an outside opportunity of its own. Raises that are
    not being delivered may still be recorded at the same cut. -/
def HwLauf.iommuAngeboten (run : HwLauf) (k : Katalog) (t : Nat) (offer : IommuOffer) : Prop :=
  let opportunity := run.angebot t
  k.enthaelt .iommu ∧ run.politik.iommu t = some offer ∧
    opportunity.crash = false ∧ opportunity.core = none ∧
    opportunity.zustellAuswahl = none ∧ (∀ endpoint, opportunity.delivery endpoint = false) ∧
    run.iommuGelegenheit t = true

/-- The origin is an actual raise at or before the delivery attempt. The first cut
    can be audited on its own, without consulting any future offer. -/
def InterruptSignal.ursprung (signale : Nat → List InterruptSignal) :
    Nat → (Nat × Nat) → Nat → Unterbrechung → Prop
  | 0, id, kern, irq => id.1 = 0 ∧ (signale 0)[id.2]? = some (.erhoben kern irq)
  | t + 1, id, kern, irq =>
    id.1 ≤ t + 1 ∧ (signale id.1)[id.2]? = some (.erhoben kern irq)

def HwLauf.interruptUrsprung (run : HwLauf) := InterruptSignal.ursprung (fun t => (run.angebot t).interrupts)

/-- Validate one offer against the hardware rows. Run conformance also supplies its
    history to validate references in interrupt delivery attempts. Delivery for the hosted
    endpoint is valid through the OS row (`.os`, legacy `.endpoint .hosted`); delivery for
    any other endpoint needs its selected endpoint row. Firmware, foreign callers and all
    other outside software never fix an answer, so no delivery promise covers them. -/
def AngebotGueltig (k : Katalog) (h : Umgebung) (g : Gelegenheit)
    (ursprung : (Nat × Nat) → Nat → Unterbrechung → Prop := fun _ _ _ => True) : Prop :=
  (∀ core, g.core = some core → core < h.kernzahl) ∧
  (∀ core, g.interrupt core = true → core < h.kernzahl) ∧
  (∀ signal ∈ g.interrupts, g.interruptGueltig h ursprung signal) ∧
  (∀ e, g.delivery e = true →
    k.enthaelt (.endpoint e) ∨ (e = .hosted ∧ k.enthaelt .os)) ∧
  ((g.medium = true ∨ g.crash = true) → k.enthaelt .persistence)

theorem AngebotGueltig.interrupt_reserviert {k h g ursprung kern id irq}
    (gueltig : AngebotGueltig k h g ursprung) (wahl : g.zustellAuswahl = some (kern, id, irq)) :
    g.core = none ∧ ∀ e, g.delivery e = false := by
  cases selection : g.zustellSignal with
  | none => simp only [Gelegenheit.zustellAuswahl, Gelegenheit.interruptAuswahl, selection] at wahl; cases wahl
  | some signal =>
    obtain ⟨source, mem, eq⟩ := List.exists_of_findSome?_eq_some selection
    have mem' : signal ∈ g.interrupts := by
      cases source <;> cases eq <;> exact mem
    cases signal with
    | erhoben => simp only [Gelegenheit.zustellAuswahl, Gelegenheit.interruptAuswahl, selection] at wahl; cases wahl
    | zustellen => exact (gueltig.2.2.1 _ mem').2.2.2.2.2
    | softwareZustellen => exact (gueltig.2.2.1 _ mem').2.2.2.2

/-- Row-conformant input for arbitrary implementation runs, including unfair ones. -/
def HwLauf.konform (k : Katalog) (h : Umgebung) (run : HwLauf) : Prop :=
  run.politik = h.politik ∧ ∀ i, AngebotGueltig k h (run.angebot i) (run.interruptUrsprung i)

/-- Fairness quantifies over physical cores and offered service, independently of dispatch, masking,
    query traffic, arrival consumption, or the existence of a successful implementation step.
    Delivery fairness covers only the hosted question through the OS row (`.os`, legacy
    `.endpoint .hosted`) — the only answer arrival the OS row fixes. Firmware, foreign callers,
    devices and all other outside software may never answer: no delivery promise covers them. -/
structure FairLaeufe (k : Katalog) (h : Umgebung) (run : HwLauf) : Prop where
  hardware : Hardware k h
  politik : run.politik = h.politik
  gueltig : ∀ i, AngebotGueltig k h (run.angebot i) (run.interruptUrsprung i)
  kerne : kerneSchreiten h.kernzahl (fun i => (run.angebot i).core)
  interrupts : ∀ c, c < h.kernzahl → ∀ cut, ∃ i, cut ≤ i ∧ (run.angebot i).interrupt c = true
  auslieferung : (k.enthaelt .os ∨ k.enthaelt (.endpoint .hosted)) →
    ∀ cut, ∃ i, cut ≤ i ∧ (run.angebot i).delivery .hosted = true
  medium : k.enthaelt .persistence → ∀ cut, ∃ i, cut ≤ i ∧ (run.angebot i).medium = true
  cycles : ∀ i j, i ≤ j → (run.angebot i).cycles ≤ (run.angebot j).cycles
  zeit : ∀ cut cycles, ∃ i, cut ≤ i ∧ cycles ≤ (run.angebot i).cycles

theorem FairLaeufe.konform (fair : FairLaeufe k h run) : run.konform k h :=
  ⟨fair.politik, fair.gueltig⟩

/-- **Selection fairness: the named hardware row for raised interrupts.** Every raised
    interrupt on a supported line of a live core is eventually selected with its origin
    (the raise cut and position it comes from). This row is bound to the catalogue
    environment `h`, never a free parameter, and it lives only in the progress leg:
    `FairLaeufe` and `Laeufe` never assume it. -/
def AuswahlFair (h : Umgebung) (run : HwLauf) : Prop :=
  ∀ (t i kern : Nat) (irq : Unterbrechung),
    (run.angebot t).interrupts[i]? = some (.erhoben kern irq) →
    kern < h.kernzahl →
    h.ziel.unterstuetzt irq →
    ∃ (t' : Nat) (id : Nat × Nat),
      t ≤ t' ∧ (run.angebot t').interruptAuswahl = some (kern, id, irq) ∧
        run.interruptUrsprung t' id kern irq

/-- **Counter liveness: the row behind the counter bound.** When the cycle counter of an
    offer reaches the bound register of the platform row, the hardware raises the row's
    trap line on that core at a later cut. -/
def ZaehlerLebendigAussage (p : Plattform) (h : Umgebung) (run : HwLauf) : Prop :=
  ∀ (hziel : h.ziel = p.ziel) (t kern : Nat),
    kern < h.kernzahl →
    (run.angebot t).cycles = p.zaehlerZeile.schranke →
    ∃ (t' i : Nat),
      t ≤ t' ∧ (run.angebot t').interrupts[i]? = some (.erhoben kern p.zaehlerZeile.trap)

/-- Runtime identity for an issued question. It is independent of the external handle and scope. -/
structure FrageEreignis where
  cut : Nat
  context : Nat
  questionInstance : Nat
  question : Frage
  deriving DecidableEq, Repr

/-- An arrived reply is a distinct run event with its own cut, context instance and question instance.
    Whether the context later consumes it is recorded by the composition. -/
structure AntwortEreignis where
  cut : Nat
  context : Nat
  questionInstance : Nat
  question : Frage
  reply : Antwort
  deriving Repr

/-- Whether a supported pending interrupt can be presented at a cut is independent of whether the
    implementation consumes the offer. The architectural result is computed from the current mask. -/
def HwLauf.interruptAngeboten (run : HwLauf) (h : Umgebung) (cut core : Nat)
    (irq : Unterbrechung) : Prop :=
  (run.angebot cut).interrupt core = true ∧ h.ziel.unterstuetzt irq

theorem unterbrechung_angeboten {k h run} (fair : FairLaeufe k h run) (core cut : Nat)
    (existsCore : core < h.kernzahl) (irq : Unterbrechung) (supported : h.ziel.unterstuetzt irq) :
    ∃ i, cut ≤ i ∧ run.interruptAngeboten h i core irq := by
  obtain ⟨i, after, offer⟩ := fair.interrupts core existsCore cut
  exact ⟨i, after, offer, supported⟩

def AntwortEreignis.zu (a : AntwortEreignis) (q : FrageEreignis) : Prop :=
  q.cut ≤ a.cut ∧ q.context = a.context ∧ q.questionInstance = a.questionInstance ∧ q.question = a.question

def AntwortEreignis.erlaubt (e : AntwortEreignis) (run : HwLauf) (history : AussenVerlauf) : Prop :=
  (run.angebot e.cut).delivery e.question.endpoint = true ∧
    run.politik.antwort e.cut history e.question = .antwort e.reply

/-- On a fair hardware history, the OS row that keeps requiring a hosted answer offers it
    on a later cut. This conclusion is solely about the policy and the schedule; only fixing
    rows promise delivery, so only the hosted question is offered. -/
theorem antwort_angeboten {k h run} (fair : FairLaeufe k h run)
    (q : Frage) (history : Nat → AussenVerlauf) (cut : Nat)
    (hosted : q.endpoint = .hosted)
    (osSel : k.enthaelt .os ∨ k.enthaelt (.endpoint .hosted))
    (ready : ∀ i, cut ≤ i → ∃ a,
      atomar k.plattform (h.politik.sicht i (history i)) q = .antwort a) :
    ∃ i a, cut ≤ i ∧ (run.angebot i).delivery q.endpoint = true ∧
      run.politik.antwort i (history i) q = .antwort a := by
  obtain ⟨i, later, offer⟩ := fair.auslieferung osSel cut
  obtain ⟨a, answer⟩ := ready i later
  refine ⟨i, a, ?_, ?_⟩
  · rw [hosted]
    exact ⟨later, offer⟩
  · rw [fair.politik, fair.hardware.antwort i (history i) q (Or.inr ⟨hosted, osSel⟩), answer]

end Gabbro.Core.Katalog
