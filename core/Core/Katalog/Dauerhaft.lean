module
public import Core.Katalog.Seiten
public import Core.Katalog.Ziel

@[expose] public section

namespace Gabbro.Core.Katalog

/-- A write is identified by its issue order within one persistence domain. -/
structure PersistSchreib where
  index : Nat
  addr : Nat
  wert : UInt8
  deriving DecidableEq, Repr

structure PersistZustand where
  /-- Newest first. Superseded writes may have already reached the medium. -/
  fluechtig : List PersistSchreib
  eingereiht : List PersistSchreib
  dauerhaft : Nat → UInt8
  /-- Greatest persisted write per byte, to prevent a later drain from rolling the byte back. -/
  letzter : Nat → Option Nat
  next : Nat

def PersistZustand.leer (image : Nat → UInt8) : PersistZustand :=
  ⟨[], [], image, fun _ => none, 0⟩

inductive PersistEreignis where
  | write (addr : Nat) (value : UInt8)
  | flush (range : Strecke)
  | durable (write : PersistSchreib)
  | discard (write : PersistSchreib)
  | fence
  | crash
  deriving DecidableEq, Repr

/-- A byte can reach the medium after a flush, in any order between bytes. A fence returns only
    after the pending history drains. A crash can be taken from every state and loses pending work. -/
inductive persistenz (region : Strecke) :
    PersistZustand → PersistEreignis → PersistZustand → Prop where
  | write {s addr value} (within : region.drin addr) :
      persistenz region s (.write addr value)
        { s with fluechtig := ⟨s.next, addr, value⟩ :: s.fluechtig, next := s.next + 1 }
  | flush {s range} (within : region.enthaelt range) :
      persistenz region s (.flush range)
        { s with
          fluechtig := s.fluechtig.filter (fun w => !(range.von ≤ w.addr && w.addr < range.bis))
          eingereiht := s.fluechtig.filter (fun w => range.von ≤ w.addr && w.addr < range.bis) ++
            s.eingereiht }
  | durable {s w} (queued : w ∈ s.eingereiht)
      (fresh : ∀ i, s.letzter w.addr = some i → i < w.index) :
      persistenz region s (.durable w)
        { s with
          dauerhaft := fun a => if a = w.addr then w.wert else s.dauerhaft a
          letzter := fun a => if a = w.addr then some w.index else s.letzter a
          eingereiht := s.eingereiht.erase w }
  | superseded {s w i} (queued : w ∈ s.eingereiht)
      (persisted : s.letzter w.addr = some i) (old : w.index ≤ i) :
      persistenz region s (.discard w) { s with eingereiht := s.eingereiht.erase w }
  | fence {s} (drained : s.eingereiht = []) : persistenz region s .fence s
  | crash (s) :
      persistenz region s .crash { s with fluechtig := [], eingereiht := [] }

theorem absturz_immer (r : Strecke) (s : PersistZustand) :
    ∃ t, persistenz r s .crash t ∧ t.dauerhaft = s.dauerhaft :=
  ⟨_, .crash s, rfl⟩

/-- The named persistence envelope of one target row: the atomic persistence granule in
    bytes. The model persists one byte per durable step, which matches granule 1; a row
    with a wider granule would need a coarser model step. -/
structure Persistenzhuelle where
  einheit : Nat
  deriving DecidableEq, Repr

/-- The approved persistence envelope per target row (MK-15, planned.persistence.envelope).
    Every current row carries granule 1: single bytes persist atomically. -/
def Plattform.persistenzhuelle : Plattform → Persistenzhuelle
  | .x86_64 => ⟨1⟩
  | .aarch64 => ⟨1⟩
  | .riscv64 => ⟨1⟩

theorem Plattform.persistenzhuelle_einheit (p : Plattform) : p.persistenzhuelle.einheit = 1 := by
  cases p <;> rfl

/-- The half-open atomic flush unit that contains one address. x86 CLWB/CLFLUSHOPT and AArch64
    DC CVAP bring a whole cache line to the persistence domain, so a flush of one byte reaches
    the other bytes of its unit as well. The old row declared a granule but left the `flush`
    event free of any reach, which does not describe either instruction. A row with a wider
    granule must coarsen its flush event to this unit. -/
def Persistenzhuelle.einheitUm (h : Persistenzhuelle) (addr : Nat) : Strecke :=
  ⟨addr - addr % h.einheit, addr - addr % h.einheit + h.einheit⟩

/-- On every approved row the atomic unit is one byte, so the reach of a flush is exactly the
    one-byte extent the `persistenz` step uses. -/
theorem plattform_einheitUm_einByte (p : Plattform) (addr : Nat) :
    p.persistenzhuelle.einheitUm addr = ⟨addr, addr + 1⟩ := by
  cases p <;>
    simp only [Plattform.persistenzhuelle, Persistenzhuelle.einheitUm,
      Nat.mod_one, Nat.sub_zero, Nat.add_one]

/-- The declared granule and the byte-level flush step are jointly satisfiable: flushing the
    atomic unit of one address is an admitted state change on every platform row. -/
theorem plattform_flush_einByte_erfuellbar (p : Plattform) (r : Strecke) (addr : Nat)
    (innen : r.enthaelt (p.persistenzhuelle.einheitUm addr)) :
    ∃ (s t : PersistZustand), persistenz r s (.flush (p.persistenzhuelle.einheitUm addr)) t := by
  let s : PersistZustand := PersistZustand.leer (fun _ => 0)
  exact ⟨s, s, .flush innen⟩

/-- A durable step persists exactly its byte: every other address keeps its durable value.
    This is the model side of the envelope granule. -/
theorem persistenz_dauerhaft_einByte {r : Strecke} {s : PersistZustand} {w : PersistSchreib}
    {t : PersistZustand} (h : persistenz r s (.durable w) t) (a : Nat) (ne : a ≠ w.addr) :
    t.dauerhaft a = s.dauerhaft a := by
  cases h with
  | durable _ _ => exact if_neg ne

/-- A declared durable place (planned.persistence.table, planned.persistence.static):
    the address range whose bytes the program declares persistent. -/
structure DauerhaftObjekt where
  bereich : Strecke
  deriving DecidableEq, Repr

/-- A named cut at which a crash invariant is declared (planned.persistence.cut):
    the program point together with the range it covers. -/
structure Persistenzschnitt where
  name : Nat
  bereich : Strecke
  deriving DecidableEq, Repr

/-- A crash invariant (planned.persistence.invariant): a predicate over the durable image,
    stated over ghost durable state. The function parameter is always bound by a
    holds-before/holds-after premise where it is used. -/
abbrev AbsturzInvariante := (Nat → UInt8) → Prop

end Gabbro.Core.Katalog
