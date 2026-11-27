module

public import Core.Maschine.Zustand

@[expose] public section

namespace Gabbro.Core.Maschine

open Gabbro.Core.Katalog

variable {L Ort Wert Raum Lok Grund : Type}

/-- The software identity uses the first slot beyond the hardware signals at the send cut.
    Hardware raises always have an in-bounds slot. -/
def SoftwareUrsprung (s : Zustand L Ort Wert Raum Lok Grund) (run : HwLauf)
    (t kern : Nat) (id : Nat × Nat) (irq : Unterbrechung) : Prop :=
  id.1 < t ∧ id.2 = (run.angebot id.1).interrupts.length ∧
    ∃ vektor, irq = .maskierbar vektor 0 ∧ ⟨id.1, kern, vektor⟩ ∈ s.software

/-- A pending selection names either an external raise or a queued machine send. -/
def UnterbrechungAusstehend (s : Zustand L Ort Wert Raum Lok Grund) (run : HwLauf)
    (t kern : Nat) (id : Nat × Nat) (irq : Unterbrechung) : Prop :=
  s.epoche ≤ id.1 ∧ id.1 ≤ t ∧
    (if (run.angebot t).softwareAuswahl then SoftwareUrsprung s run t kern id irq
     else (run.angebot id.1).interrupts[id.2]? = some (.erhoben kern irq)) ∧
    id ∉ s.geliefert ∧ (run.angebot t).zustellAuswahl = some (kern, id, irq)

theorem UnterbrechungAusstehend.transport
    {s u : Zustand L Ort Wert Raum Lok Grund} {run run' : HwLauf} {t kern id irq}
    (epoche : s.epoche = u.epoche) (geliefert : s.geliefert = u.geliefert)
    (software : s.software = u.software)
    (auswahl : (run.angebot t).interrupts = (run'.angebot t).interrupts)
    (ursprung : (run.angebot id.1).interrupts = (run'.angebot id.1).interrupts)
    (pending : UnterbrechungAusstehend s run t kern id irq) :
    UnterbrechungAusstehend u run' t kern id irq := by
  simpa only [UnterbrechungAusstehend, SoftwareUrsprung, Gelegenheit.softwareAuswahl,
    Gelegenheit.zustellAuswahl, Gelegenheit.interruptAuswahl, Gelegenheit.zustellSignal,
    epoche, geliefert, software, auswahl, ursprung] using pending

/-- Enter a normal handler or an NMI handler. The same mask translation supplies the pinned
    catalogue row, including the suppression of normal interrupts while an NMI is active. -/
inductive NimmtUnterbrechung (z : KernZustand Raum) (k : Kern) (instanceId : Nat) :
    Unterbrechung → Kontext → Bool → Prop where
  | handler {vector priority} (maske : z.NimmtAn vector)
      (row : unterbrechungen ⟨z.maske vector || z.nmiAktiv, z.untergrenze, z.nmiAktiv, false⟩
        (.maskierbar vector priority) = .handler) :
      NimmtUnterbrechung z k instanceId (.maskierbar vector priority) (.handler k vector instanceId) false
  | nmi (maske : z.NimmtNmiAn)
      (row : unterbrechungen ⟨false, 0, z.nmiAktiv, false⟩ .nmi = .handler) :
      NimmtUnterbrechung z k instanceId .nmi (.nmi k instanceId) true

theorem NimmtUnterbrechung.handler_bei {z : KernZustand Raum} {k i v p}
    (can : z.NimmtAn v) (priority : z.untergrenze ≤ p) :
    NimmtUnterbrechung z k i (.maskierbar v p) (.handler k v i) false :=
  .handler can (by simp only [unterbrechungen, can.1, can.2, Bool.false_or, Nat.not_lt.mpr priority,
    decide_false, Bool.false_eq_true, ite_false])

theorem NimmtUnterbrechung.nmi_bei {z : KernZustand Raum} {k i}
    (can : z.NimmtNmiAn) : NimmtUnterbrechung z k i .nmi (.nmi k i) true :=
  .nmi can (by
    change z.nmiAktiv = false at can
    simp only [unterbrechungen, can, Bool.false_eq_true, ite_false])

/-- Delivery starts a fresh handler on this physical core and records the consumed offer. -/
def Zustandseintritt (s : Zustand L Ort Wert Raum Lok Grund) (k : Kern) (id : Nat × Nat)
    (c : Kontext) (nmi : Bool) : Zustand L Ort Wert Raum Lok Grund :=
  { s with
    kerne := Function.update s.kerne k ((s.kerne k).unterbrechen c nmi)
    status := Function.update s.status c .laeuft
    geliefert := s.geliefert ++ [id] }

/-- A software selection removes the named enqueue occurrence. An external selection
    leaves all queued sends intact. -/
def Zustellzustand (s : Zustand L Ort Wert Raum Lok Grund) (g : Gelegenheit) (k : Kern) (id : Nat × Nat)
    (irq : Unterbrechung) (c : Kontext) (nmi : Bool) : Zustand L Ort Wert Raum Lok Grund :=
  { Zustandseintritt s k id c nmi with
    software := if g.softwareAuswahl then
      match irq with
      | .maskierbar vektor _ => s.software.eraseP (fun entry => decide (entry = ⟨id.1, k, vektor⟩))
      | .nmi => s.software
    else s.software }

/-- Delivery removes one occurrence and leaves all earlier non-matches and the whole suffix in order. -/
theorem zustellzustand_software {s : Zustand L Ort Wert Raum Lok Grund} {g k id vektor c nmi}
    {vor nach : List SoftwareUnterbrechung}
    (auswahl : g.softwareAuswahl = true)
    (queue : s.software = vor ++ ⟨id.1, k, vektor⟩ :: nach)
    (aelter : ∀ eintrag ∈ vor, eintrag ≠ ⟨id.1, k, vektor⟩) :
    (Zustellzustand s g k id (.maskierbar vektor 0) c nmi).software = vor ++ nach := by
  simp only [Zustellzustand, auswahl, if_true, queue]
  rw [List.eraseP_append_right _ (fun entry mem => by simpa using aelter entry mem)]
  simp

theorem zustellzustand_extern {s : Zustand L Ort Wert Raum Lok Grund} {g k id irq c nmi}
    (extern : g.softwareAuswahl = false) :
    Zustellzustand s g k id irq c nmi = Zustandseintritt s k id c nmi := by
  simp only [Zustellzustand, Zustandseintritt, extern, Bool.false_eq_true, if_false]

/-- A return belongs to the handler currently running on its own core, with a frame to restore. -/
inductive KehrtZurueck (s : Zustand L Ort Wert Raum Lok Grund) :
    Kontext → Kern → Prop where
  | handler {k v i} (aktiv : (s.kerne k).laeuft = some (.handler k v i))
      (frame : (s.kerne k).stapel ≠ []) : KehrtZurueck s (.handler k v i) k
  | nmi {k i} (aktiv : (s.kerne k).laeuft = some (.nmi k i))
      (frame : (s.kerne k).stapel ≠ []) : KehrtZurueck s (.nmi k i) k

def Zustandsrueckkehr (s : Zustand L Ort Wert Raum Lok Grund) (k : Kern) :
    Zustand L Ort Wert Raum Lok Grund :=
  { s with kerne := Function.update s.kerne k (s.kerne k).zurueck }

/-- A terminal action can restore only the active interrupt frame on the handler's own core.
    An ordinary thread has no interrupt frame to restore. -/
def Abschlussrueckkehr (s u : Zustand L Ort Wert Raum Lok Grund) (c : Kontext) :
    Zustand L Ort Wert Raum Lok Grund :=
  { u with kerne :=
      match c with
      | .faden _thread => u.kerne
      | .handler k _vector _delivery | .nmi k _delivery =>
        if (s.kerne k).laeuft = some c ∧ (s.kerne k).stapel ≠ [] then
          Function.update u.kerne k (s.kerne k).zurueck
        else u.kerne }

theorem KehrtZurueck.abschluss {s u : Zustand L Ort Wert Raum Lok Grund} {c k}
    (aktiv : KehrtZurueck s c k) (rahmen : u.kerne = s.kerne) :
    Abschlussrueckkehr s u c = Zustandsrueckkehr u k := by
  cases aktiv with
  | handler aktiv frame | nmi aktiv frame =>
    simp only [Abschlussrueckkehr, if_pos (And.intro aktiv frame), Zustandsrueckkehr, rahmen]

theorem rueckkehr_setzt_fort (s : Zustand L Ort Wert Raum Lok Grund) (k : Kern)
    (id : Nat × Nat) (c : Kontext) (nmi : Bool) :
    ((Zustandsrueckkehr (Zustandseintritt s k id c nmi) k).kerne k).laeuft = (s.kerne k).laeuft ∧
      ((Zustandsrueckkehr (Zustandseintritt s k id c nmi) k).kerne k).stapel = (s.kerne k).stapel := by
  simp only [Zustandseintritt, Zustandsrueckkehr, Function.update_self]
  exact ⟨rfl, rfl⟩

theorem unterbrechung_erfuellbar (s : Zustand L Ort Wert Raum Lok Grund) (k : Kern) (id : Nat × Nat) :
    let z := { s with
      kerne := Function.update s.kerne k
        { s.kerne k with maske := fun _ => false, untergrenze := 0, nmiAktiv := false } }
    let i := Nat.pair id.1 id.2
    NimmtUnterbrechung (z.kerne k) k i (.maskierbar 0 0) (.handler k 0 i) false ∧
      NimmtUnterbrechung (z.kerne k) k i .nmi (.nmi k i) true ∧
      KehrtZurueck (Zustandseintritt z k id (.nmi k i) true) (.nmi k i) k := by
  dsimp only
  refine ⟨NimmtUnterbrechung.handler_bei ?_ ?_, NimmtUnterbrechung.nmi_bei ?_, .nmi ?_ ?_⟩
  · simp only [Function.update_self, KernZustand.NimmtAn, and_self]
  · simp only [Function.update_self, Nat.le_refl]
  · simp only [KernZustand.NimmtNmiAn, Function.update_self]
  · simp only [Zustandseintritt, Function.update_self, KernZustand.unterbrechen]
  · simp only [Zustandseintritt, Function.update_self, KernZustand.unterbrechen, List.cons_ne_nil]
    exact fun h => nomatch h

end Gabbro.Core.Maschine
