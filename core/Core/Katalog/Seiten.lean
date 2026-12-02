module
public import Core.Katalog.Ziel

@[expose] public section

namespace Gabbro.Core.Katalog

/-- A half-open physical extent. Authority for the extent is carried separately by its grant. -/
structure Strecke where
  von : Nat
  bis : Nat
  deriving DecidableEq, Repr

def Strecke.drin (r : Strecke) (a : Nat) : Prop := r.von ≤ a ∧ a < r.bis

def Strecke.getrennt (r s : Strecke) : Prop := r.bis ≤ s.von ∨ s.bis ≤ r.von

theorem Strecke.getrennt_symm {r s : Strecke} (h : r.getrennt s) : s.getrennt r :=
  h.elim Or.inr Or.inl

def Strecke.enthaelt (r s : Strecke) : Prop := r.von ≤ s.von ∧ s.von < s.bis ∧ s.bis ≤ r.bis

def Strecke.seiten (z : ZielDaten) (r : Strecke) : Prop :=
  r.von < r.bis ∧ r.bis ≤ 2 ^ z.physicalBits ∧
  r.von % z.seitengranule = 0 ∧ r.bis % z.seitengranule = 0

/-- Installed reservation and committed RAM pages. Reservation alone creates no usable RAM. -/
structure Seitenbestand where
  reserviert : List Strecke
  anwesend : Nat → Bool

def Seitenbestand.leer : Seitenbestand := ⟨[], fun _ => false⟩

inductive SeitenEreignis where
  | hole (r : Strecke)
  | fuell (r : Strecke)
  | zurueck (r : Strecke)
  | gib (r : Strecke)
  deriving DecidableEq, Repr

def Seitenbestand.setAnwesend (s : Seitenbestand) (r : Strecke) (wert : Bool) : Nat → Bool :=
  fun a => if r.von ≤ a ∧ a < r.bis then wert else s.anwesend a

/-- The extent has aligned endpoints and a representable physical limit in the selected target row. -/
inductive SeitenSchritt (z : ZielDaten) : Seitenbestand → SeitenEreignis → Seitenbestand → Prop where
  | hole {s r} (gueltig : r.seiten z) (frisch : ∀ r' ∈ s.reserviert, r.getrennt r') :
      SeitenSchritt z s (.hole r) { s with reserviert := r :: s.reserviert }
  | fuell {s r parent} (gueltig : r.seiten z) (vorhanden : parent ∈ s.reserviert)
      (darin : parent.enthaelt r) :
      SeitenSchritt z s (.fuell r) { s with anwesend := s.setAnwesend r true }
  | zurueck {s r parent} (gueltig : r.seiten z) (vorhanden : parent ∈ s.reserviert)
      (darin : parent.enthaelt r) :
      SeitenSchritt z s (.zurueck r) { s with anwesend := s.setAnwesend r false }
  | gib {s r} (vorhanden : r ∈ s.reserviert) :
      SeitenSchritt z s (.gib r)
        ⟨s.reserviert.erase r, s.setAnwesend r false⟩

inductive SeitenLauf (z : ZielDaten) : Seitenbestand → List SeitenEreignis → Seitenbestand → Prop where
  | nil (s) : SeitenLauf z s [] s
  | cons {s t u e es} : SeitenSchritt z s e t → SeitenLauf z t es u → SeitenLauf z s (e :: es) u

def regionen (z : ZielDaten) (spur : List SeitenEreignis) : Prop :=
  ∃ s, SeitenLauf z Seitenbestand.leer spur s

theorem hole_ram_gleich {z s t r} (h : SeitenSchritt z s (.hole r) t) : t.anwesend = s.anwesend := by
  cases h with
  | hole => rfl

theorem ueberlapp_verweigert {z s t r r'} (vorhanden : r' ∈ s.reserviert)
    (ueberlappt : ¬ r.getrennt r') : ¬ SeitenSchritt z s (.hole r) t := by
  intro h
  cases h with
  | hole _ frisch => exact ueberlappt (frisch r' vorhanden)

theorem fuell_draussen_verweigert {z s t r}
    (outside : ∀ parent ∈ s.reserviert, ¬ parent.enthaelt r) :
    ¬ SeitenSchritt z s (.fuell r) t := by
  intro h
  cases h with
  | fuell _ held contained => exact outside _ held contained

inductive Speicherdienst where

  | read
  | write
  | execute
  deriving DecidableEq, Repr

/-- Target-neutral attributes of a mapping. The names denote observable behaviour. -/
inductive MemoryKind where
  | normal
  | uncached
  | device
  | writeCombining
  deriving DecidableEq, Repr

structure MemoryKindProperties where
  cacheable : Bool
  idempotent : Bool
  gathering : Bool
  reordering : Bool
  writeCombining : Bool

def MemoryKind.properties : MemoryKind → MemoryKindProperties
  | .normal => ⟨true, true, true, true, false⟩
  | .uncached => ⟨false, true, false, false, false⟩
  | .device => ⟨false, false, false, false, false⟩
  | .writeCombining => ⟨false, true, true, true, true⟩

/-- The RAM grant and the named target's paging row must both admit the requested kind.
    The x86 paging row assumes the effective UC and WC attributes for applicable RAM
    grants. Base Sv39 has no page-based memory type extension in this catalogue. -/
def ZielDaten.ramMappingKind (z : ZielDaten) (kind : MemoryKind) : Bool :=
  kind.properties.idempotent &&
    (kind == .normal ||
      (z.page.uncachedUndKombiniert && (kind == .uncached || kind == .writeCombining)))

/-- Meaning preservation per row: the x86 row admits exactly the idempotent kinds
    with uncached and write-combining beside normal, as the former x86 paging row did. -/
theorem x86_ramMappingKind (kind : MemoryKind) :
    Plattform.x86_64.ziel.ramMappingKind kind =
      (kind.properties.idempotent &&
        (kind == .normal || (kind == .uncached || kind == .writeCombining))) := by
  cases kind <;> decide

/-- Meaning preservation per row: the AArch64 and RISC-V rows admit exactly the
    idempotent normal kind, as their former paging rows did. -/
theorem arm_ramMappingKind (kind : MemoryKind) :
    Plattform.aarch64.ziel.ramMappingKind kind =
      (kind.properties.idempotent && kind == .normal) := by
  cases kind <;> decide

theorem riscv_ramMappingKind (kind : MemoryKind) :
    Plattform.riscv64.ziel.ramMappingKind kind =
      (kind.properties.idempotent && kind == .normal) := by
  cases kind <;> decide

/-- The decoded page table and the cache view of a core. The language owns shootdown and reuse. -/
structure Seiteneintrag where
  frame : Nat
  rights : List Speicherdienst
  generation : Nat
  kind : MemoryKind := .normal
  deriving DecidableEq, Repr

structure MmuSicht where
  tables : Nat → Nat → Option Seiteneintrag
  tlb : Nat → Nat → Nat → Option Seiteneintrag

inductive MmuFehler where
  | address
  | absent
  | rights
  deriving DecidableEq, Repr

def ZielDaten.virtuell (z : ZielDaten) (addr : Nat) : Prop :=
  addr < 2 ^ (z.virtualBits - 1) ∨
    (2 ^ z.wbits - 2 ^ (z.virtualBits - 1) ≤ addr ∧ addr < 2 ^ z.wbits)

instance (z : ZielDaten) (addr : Nat) : Decidable (z.virtuell addr) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

/-- The effect-level hardware events of the translation caches. `ungueltig` is the shared effect
    of x86-64 `invlpg`, AArch64 `tlbi` and RISC-V `sfence.vma`: one core loses one cached
    translation. A fill installs the table entry the walk used. -/
inductive MmuEreignis where
  | ungueltig (core space page : Nat)
  | gefuellt (core space page : Nat) (entry : Seiteneintrag)
  deriving DecidableEq, Repr

/-- The hardware row behind those events. A fill or an invalidation changes only the named cached
    entry of the named core; the installed tables and every other cached entry are unchanged.
    Without this row a cached translation could still be used after the language's invalidation
    protocol completed, which is not what the three architectures do. -/
def MmuSicht.schritt (vor : MmuSicht) : MmuEreignis → MmuSicht → Prop
  | .ungueltig core space page, nach =>
      nach.tables = vor.tables ∧
      (∀ c s p, c = core ∧ s = space ∧ p = page → nach.tlb c s p = none) ∧
      ∀ c s p, ¬ (c = core ∧ s = space ∧ p = page) → nach.tlb c s p = vor.tlb c s p
  | .gefuellt core space page entry, nach =>
      nach.tables = vor.tables ∧
      (∀ c s p, c = core ∧ s = space ∧ p = page → nach.tlb c s p = some entry) ∧
      ∀ c s p, ¬ (c = core ∧ s = space ∧ p = page) → nach.tlb c s p = vor.tlb c s p

/-- The premises of the invalidation row hold jointly on an explicit cached state: core 0 keeps a
    stale translation for (space 1, page 7) and loses it at the invalidation, while the installed
    table entry stays put. This is a proof over two finite states, not a checker run. -/
theorem mmu_sicht_erfuellbar :
    ∃ (s t : MmuSicht), s.schritt (.ungueltig 0 1 7) t ∧
      s.tlb 0 1 7 = some ⟨9, [.read, .write], 0, .normal⟩ ∧
      t.tlb 0 1 7 = none ∧
      t.tables 1 7 = some ⟨2, [.read], 0, .normal⟩ := by
  let tab : Nat → Nat → Option Seiteneintrag := fun _ _ => some ⟨2, [.read], 0, .normal⟩
  let s : MmuSicht := ⟨tab, fun _ _ _ => some ⟨9, [.read, .write], 0, .normal⟩⟩
  let t : MmuSicht := ⟨tab, fun c sp pg =>
    if c = 0 ∧ sp = 1 ∧ pg = 7 then none else s.tlb c sp pg⟩
  refine ⟨s, t, ?_, rfl, ?_, rfl⟩
  · refine ⟨rfl, ?_, ?_⟩
    · intro c sp pg h
      simp only [t]
      rw [if_pos ⟨h.1, h.2.1, h.2.2⟩]
    · intro c sp pg h
      simp only [t]
      rw [if_neg h]
  · simp only [t, true_and, if_true]

/-- An invalidation removes exactly the cached translation it names. -/
theorem mmu_invalidierung_entfernt_eintrag (s t : MmuSicht) (core space page : Nat)
    (h : s.schritt (.ungueltig core space page) t) : t.tlb core space page = none :=
  h.2.1 core space page ⟨rfl, rfl, rfl⟩

/-- Decode a translation from a local cached mapping or the installed table. A core may use a cached
    translation until the language's invalidation protocol removes it. -/
def uebersetze (z : ZielDaten) (s : MmuSicht) (core space addr : Nat) (right : Speicherdienst) :
    Except MmuFehler (Nat × Nat) :=
  if ¬ z.virtuell addr then .error .address
  else
    let page := addr / z.seitengranule
    match (s.tlb core space page).orElse (fun () => s.tables space page) with
    | none => .error .absent
    | some entry =>
      let phys := entry.frame * z.seitengranule + addr % z.seitengranule
      if phys ≥ 2 ^ z.physicalBits then .error .address
      else if right ∈ entry.rights then .ok (phys, entry.generation)
      else .error .rights

end Gabbro.Core.Katalog
