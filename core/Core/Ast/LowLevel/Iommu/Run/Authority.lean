module

public import Core.Ast.LowLevel.Mem.Meaning

/-
  IOMMU authority is a matter of the language: a mapping names only held memory,
  a lent region cannot be mapped while it is lent, and mapped frames stay reserved
  so no region operation hands them out again. The reuse of frames only after a
  completed invalidation needs `unmap`/`flush` forms for DMA spaces, which the
  model does not have yet (see the report): what the current model enforces is
  proved here.
-/

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- A successful `mapIoSpace` maps a held region: the named slot holds a live,
    owned, unreserved region at the mapping cut. -/
def IoMappingHeldOnlyAussage : Prop :=
  ∀ (target : ZielDaten) (s : MemState) (c : Kontext) (domain virt slot : Nat)
    (rights : List Speicherdienst) (next : MemFrame),
    (MemInstruction.mapIoSpace domain virt slot rights).evaluate target s c = some next →
    ∃ region, heldMemRegion target s c slot = some region

theorem ioMapping_heldOnly : IoMappingHeldOnlyAussage := by
  intro target s c domain virt slot rights next evaluated
  cases load : (s.lokal c).ioLoad with
  | none =>
    simp only [MemInstruction.evaluate, load, Option.bind_eq_bind,
      Option.bind_none] at evaluated
    cases evaluated
  | some _ =>
    cases table : (s.lokal c).ioSpaces[domain]? with
    | none =>
      simp only [MemInstruction.evaluate, load, table, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none] at evaluated
      cases evaluated
    | some _ =>
      cases found : heldMemRegion target s c slot with
      | none =>
        simp only [MemInstruction.evaluate, load, table, found, Option.bind_eq_bind,
          Option.bind_some, Option.bind_none] at evaluated
        cases evaluated
      | some grant => exact ⟨grant, rfl⟩

/-- No mapping while lent: a slot whose region is backed by an object the context
    has lent out is not live, hence not held, and `mapIoSpace` refuses it.
    Mapping and lending never overlap on one region. -/
def IoMappingNoLendAussage : Prop :=
  ∀ (target : ZielDaten) (s : MemState) (c : Kontext) (domain virt slot : Nat)
    (rights : List Speicherdienst) (region : MemRegion) (handle : Griff),
    (s.lokal c).regions[slot]? = some (some region) → handle ∈ region.backing →
    s.leihen handle.objekt ≠ .eigen →
    (MemInstruction.mapIoSpace domain virt slot rights).evaluate target s c = none

theorem ioMapping_noLend : IoMappingNoLendAussage := by
  intro target s c domain virt slot rights region handle slotEq backingMem lent
  have notLive : region.live s = false := by
    cases h : region.live s with
    | true =>
      have hbody := h
      simp only [MemRegion.live, Bool.and_eq_true] at hbody
      have got := (List.all_eq_true.mp hbody.2) handle backingMem
      cases hle : s.leihen handle.objekt with
      | eigen => exact (lent hle).elim
      | verliehen _ =>
        simp only [hle, Bool.and_false, reduceCtorEq] at got
    | false => rfl
  have notHeld : heldMemRegion target s c slot = none := by
    have h1 : heldMemRegion target s c slot =
        (if region.live s && (s.lokal c).unreserved target.seitengranule region.extent
         then some region else none) := by
      simp only [heldMemRegion, slotEq, Option.join_some, Option.bind_eq_bind,
        Option.bind_some]
    rw [h1, notLive, Bool.false_and]
    exact if_neg (by decide)
  cases load : (s.lokal c).ioLoad with
  | none =>
    simp only [MemInstruction.evaluate, load, Option.bind_eq_bind, Option.bind_none]
  | some _ =>
    cases table : (s.lokal c).ioSpaces[domain]? with
    | none =>
      simp only [MemInstruction.evaluate, load, table, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none]
    | some _ =>
      simp only [MemInstruction.evaluate, load, table, notHeld, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none]

/-- No reuse while mapped: a physical frame installed in an IOMMU space stays
    reserved. A region overlapping that frame is not unreserved, hence not held,
    so no region operation hands the frame out again while the mapping stands. -/
def IoMappingReserveAussage : Prop :=
  ∀ (target : ZielDaten) (s : MemState) (c : Kontext) (slot : Nat) (region : MemRegion)
    (page : Nat) (entry : Seiteneintrag),
    (s.lokal c).regions[slot]? = some (some region) →
    (∃ space ∈ (s.lokal c).ioSpaces, (page, entry) ∈ space.entries) →
    ¬ region.extent.getrennt
      ⟨entry.frame * target.seitengranule, (entry.frame + 1) * target.seitengranule⟩ →
    heldMemRegion target s c slot ≠ some region

theorem ioMapping_reserve : IoMappingReserveAussage := by
  intro target s c slot region page entry slotEq ⟨space, spaceMem, entryMem⟩ overlap heldEq
  have guardTrue : (region.live s &&
    (s.lokal c).unreserved target.seitengranule region.extent) = true := by
    simp only [heldMemRegion, slotEq, Option.join_some, Option.bind_eq_bind,
      Option.bind_some] at heldEq
    by_cases h : (region.live s &&
      (s.lokal c).unreserved target.seitengranule region.extent)
    · exact h
    · rw [if_neg h] at heldEq
      cases heldEq
  have unreserved : (s.lokal c).unreserved target.seitengranule region.extent = true := by
    simp only [Bool.and_eq_true] at guardTrue
    exact guardTrue.2
  have allIo : ((s.lokal c).ioSpaces.all fun sp =>
    sp.unreserved target.seitengranule region.extent) = true := by
    simp only [MemFrame.unreserved, Bool.and_eq_true] at unreserved
    exact unreserved.2
  have spaceFree : space.unreserved target.seitengranule region.extent = true :=
    (List.all_eq_true.mp allIo) space spaceMem
  simp only [Adressraum.unreserved, Bool.and_eq_true, decide_eq_true_eq] at spaceFree
  obtain ⟨⟨_, hentries⟩, _⟩ := spaceFree
  have sep := List.all_eq_true.mp hentries (page, entry) entryMem
  simp only [decide_eq_true_eq] at sep
  exact overlap sep

def IoMappingAuthorityAussage : Prop :=
  IoMappingHeldOnlyAussage ∧ IoMappingNoLendAussage ∧ IoMappingReserveAussage

theorem ioMapping_authority : IoMappingAuthorityAussage :=
  ⟨ioMapping_heldOnly, ioMapping_noLend, ioMapping_reserve⟩

end Gabbro.Core.Ast.LowLevel
