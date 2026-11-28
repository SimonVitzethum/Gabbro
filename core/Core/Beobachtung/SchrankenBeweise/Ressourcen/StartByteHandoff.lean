module

public import Core.Beobachtung.SchrankenBeweise.Ressourcen.StartHandoff
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Rahmen Zelle)
open Ziel.Korrektheit (einheitVon)

/-- At width one the live cells are exactly a grant slot together with a byte
    offset inside that grant. All granted slots are live after a successful
    load, so the width-one projection is the canonical byte footprint, and its
    `LebendeZellen.encard` is the current counter of logical cells. -/
theorem handoffBooking_byte_encard {L Wert Raum Lok Grund : Type}
    (s : Zustand L Zelle Wert Raum Lok Grund) (regions : List Strecke)
    (live : ∀ i, i < regions.length → s.rechte.lebt i = true) :
    (LebendeZellen { s with buchung := handoffBooking 1 regions s.buchung }).encard =
      handoffByteFootprint regions := by
  let foot : Fin regions.length → Nat := fun i => (regions.get i).bis - (regions.get i).von
  let idx := Sigma (fun i : Fin regions.length => Fin (foot i))
  let code : idx → Nat × Nat := fun p => (p.1.val, p.2.val)
  have code_injective : Function.Injective code := by
    intro p q h
    cases p with
    | mk pi pd =>
      cases q with
      | mk qi qd =>
        have hi : pi = qi := Fin.ext (congrArg Prod.fst h)
        subst qi
        have hd : pd = qd := Fin.ext (congrArg Prod.snd h)
        subst qd
        rfl
  have cells : LebendeZellen { s with buchung := handoffBooking 1 regions s.buchung } =
      Set.range code := by
    ext ⟨slot, offset⟩
    change (s.rechte.lebt slot = true ∧ offset < (handoffCells 1 regions slot).length) ↔
      ∃ p : idx, code p = (slot, offset)
    constructor
    · intro h
      have hslot : slot < regions.length := by
        by_contra hs
        have gnil : regions[slot]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hs)
        have hlen : (handoffCells 1 regions slot).length = 0 := by
          simp only [handoffCells, handoffCellsWith, gnil, List.length_nil]
        omega
      let i : Fin regions.length := ⟨slot, hslot⟩
      have g := List.getElem?_eq_getElem (l := regions) hslot
      have hlen : (handoffCells 1 regions slot).length = foot i := by
        simp only [handoffCells, handoffCellsWith, g, Nat.div_one, List.length_map, List.length_range,
          List.get_eq_getElem, foot, i]
      have hoff : offset < foot i := hlen ▸ h.2
      exact ⟨⟨i, ⟨offset, hoff⟩⟩, rfl⟩
    · rintro ⟨⟨i, d⟩, hp⟩
      have hfst : i.val = slot := congrArg Prod.fst hp
      have hsnd : d.val = offset := congrArg Prod.snd hp
      subst slot
      subst offset
      have hlen : (handoffCells 1 regions i.val).length = foot i := by
        simp only [handoffCells, handoffCellsWith, Fin.is_lt, getElem?_pos, Nat.div_one, List.length_map,
          List.length_range, List.get_eq_getElem, foot]
      exact ⟨live i.val i.isLt, hlen.symm ▸ d.isLt⟩
  have card : Fintype.card idx = handoffByteFootprint regions := by
    dsimp [idx]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    simpa [foot, handoffByteFootprint] using (Fin.sum_univ_fun_getElem regions (fun r : Strecke => r.bis - r.von))
  rw [cells, code_injective.encard_range, ENat.card_eq_coe_fintype_card, card]


/-- The canonical ideal start contains exactly the bytes of the granted extents. -/
theorem fragment_start_bytes (p : Fragment) (P : Plattform)
    (grenzen : Schrankendaten Nat Ast.Semantik.Rahmen) (a : AussenStart) :
    (LebendeZellen (I.startzustand (p.einheit P grenzen) a).2).encard =
      handoffByteFootprint a.regions := by
  let s : Ast.Semantik.Zustand := Ast.Semantik.startzustand p.eingang p.eintritte p.speicher P a
  apply handoffBooking_byte_encard s
  intro i hi
  exact decide_eq_true hi

/-- Canonical accounting at the actual loader cut of an admitted source run,
    for the entire list of handoff grants. -/
theorem quelllauf_start_byte_encard (P : Plattform) (u : UnitMitSchranken)
    (H : Umgebung) (ρ : Lauf (einheitVon P u.baum))
    (lauf : Laeufe (einheitVon P u.baum) H ρ)
    {s : Zustand Nat Zelle Int Nat Rahmen PUnit} (schnitt : ρ.zeit.zustand 0 = some s) :
    (LebendeZellen s).encard = handoffByteFootprint ρ.start.regions := by
  have geladen : (einheitVon P u.baum).laden ρ.start (H.lade (einheitVon P u.baum).bild) = some s :=
    lauf.anfang.symm.trans schnitt
  let p := Ast.Semantik.fragment .unit u.baum
  rw [(p.laden_start P .leer geladen).1]
  exact fragment_start_bytes p P .leer ρ.start

/-- The single byte of physical storage addressed by a canonical cell. -/
def handoffByteCell (extent : Strecke) (offset : Nat) : Strecke :=
  ⟨extent.von + offset, extent.von + offset + 1⟩

/-- Two distinct canonical bytes of a grant never overlap: the physical
    interval of a grant is not charged twice by the width-one projection. -/
theorem handoffByteCell_getrennt (extent : Strecke) {u v : Nat} (uv : u ≠ v) :
    Strecke.getrennt (handoffByteCell extent u) (handoffByteCell extent v) := by
  simp only [Strecke.getrennt, handoffByteCell]
  by_cases h : u < v
  · omega
  · omega

/-- Distinct granted slots never charge the same physical byte: the existing
    disjoint-placement theorem at width one gives separation of the byte cells
    of two grants. Together with `handoffBooking_byte_encard` this makes the
    canonical charge a sum of non-overlapping footprints. -/
theorem handoffByteCell_getrennt_slots {regions : List Strecke}
    (disjoint : regions.Pairwise Strecke.getrennt)
    {booking : Sicherheit.Buchung Zelle} {i j u v : Nat} {left right : Strecke}
    (distinct : i ≠ j) (leftGrant : regions[i]? = some left)
    (rightGrant : regions[j]? = some right)
    (leftCell : ((handoffBooking 1 regions booking).umfang i)[u]? = some (.region i u))
    (rightCell : ((handoffBooking 1 regions booking).umfang j)[v]? = some (.region j v)) :
    Strecke.getrennt (handoffByteCell left u) (handoffByteCell right v) := by
  have sep := handoffBooking_disjoint (by omega) disjoint distinct leftGrant rightGrant
    leftCell rightCell
  simpa [handoffByteCell, Nat.add_assoc] using sep

/-- A physical address lies in a grant exactly when it lies in one of its
    canonical byte cells: those cells cover the grant without gaps. -/
theorem handoffByteCell_uerberdeckt (extent : Strecke) (a : Nat) :
    extent.drin a ↔ ∃ offset, offset < extent.bis - extent.von ∧
      (handoffByteCell extent offset).drin a := by
  constructor
  · intro ha
    simp only [Strecke.drin] at ha
    refine ⟨a - extent.von, by omega, by
      simp only [handoffByteCell, Strecke.drin]
      omega⟩
  · rintro ⟨offset, hoff, ha⟩
    simp only [handoffByteCell, Strecke.drin] at ha
    simp only [Strecke.drin]
    omega

/-- A physical address in the handoff belongs to exactly one booked pair of
    region slot and byte offset when the granted regions are disjoint. -/
theorem handoffBooking_byte_eindeutig {regions : List Strecke}
    (disjoint : regions.Pairwise Strecke.getrennt) (booking : Sicherheit.Buchung Zelle) (a : Nat)
    (inside : ∃ (i : Nat) (extent : Strecke), regions[i]? = some extent ∧ extent.drin a) :
    ∃! cell : Nat × Nat, ∃ extent : Strecke, regions[cell.1]? = some extent ∧
      (handoffByteCell extent cell.2).drin a ∧
      ((handoffBooking 1 regions booking).umfang cell.1)[cell.2]? = some (.region cell.1 cell.2) := by
  obtain ⟨i, extent, grant, inGrant⟩ := inside
  obtain ⟨b, bounded, contains⟩ := (handoffByteCell_uerberdeckt extent a).mp inGrant
  have booked : ((handoffBooking 1 regions booking).umfang i)[b]? = some (.region i b) :=
    (handoffBooking_lookup 1 regions booking grant).mpr (by simpa only [Nat.div_one] using bounded)
  refine ⟨(i, b), ⟨extent, grant, contains, booked⟩, ?_⟩
  rintro ⟨j, offset⟩ ⟨other, otherGrant, otherContains, otherBooked⟩
  by_cases slot : j = i
  · subst j
    have same : other = extent := Option.some.inj (otherGrant.symm.trans grant)
    subst other
    have byte : offset = b := by
      simp only [handoffByteCell, Strecke.drin] at contains otherContains
      omega
    rw [byte]
  · have separated := handoffByteCell_getrennt_slots disjoint slot otherGrant grant otherBooked booked
    simp only [Strecke.getrennt] at separated
    simp only [Strecke.drin] at contains otherContains
    omega

/-- Each byte of a booked view cell has exactly one entry in the canonical
    booking for the same grant, regardless of the width of the view. -/
theorem handoffBooking_view_byte {bytes : Nat} {regions : List Strecke}
    {booking : Sicherheit.Buchung Zelle} {slot offset a : Nat} {extent : Strecke}
    (positive : 0 < bytes) (grant : regions[slot]? = some extent)
    (booked : ((handoffBooking bytes regions booking).umfang slot)[offset]? =
      some (.region slot offset))
    (byte : (⟨extent.von + offset * bytes, extent.von + (offset + 1) * bytes⟩ : Strecke).drin a) :
    ∃! b, (handoffByteCell extent b).drin a ∧
      ((handoffBooking 1 regions booking).umfang slot)[b]? = some (.region slot b) := by
  have within := handoffBooking_inside positive grant booked
  have inside : extent.drin a := by
    simp only [Strecke.enthaelt] at within
    simp only [Strecke.drin] at byte ⊢
    omega
  obtain ⟨b, bounded, contains⟩ := (handoffByteCell_uerberdeckt extent a).mp inside
  have entry : ((handoffBooking 1 regions booking).umfang slot)[b]? = some (.region slot b) :=
    (handoffBooking_lookup 1 regions booking grant).mpr (by simpa only [Nat.div_one] using bounded)
  refine ⟨b, ⟨contains, entry⟩, ?_⟩
  intro other h
  have otherContains := h.1
  simp only [handoffByteCell, Strecke.drin] at contains otherContains
  omega

/-- Every physical byte admitted by a typed view cell lies in a canonical byte
    of the same grant. This holds for every view width, so two admitted views of
    one grant share exactly the same canonical bytes. -/
theorem handoffView_cell_in_kanonisch {bytes : Nat} {extent : Strecke} {offset a : Nat}
    (cell : (⟨extent.von + offset * bytes, extent.von + (offset + 1) * bytes⟩ : Strecke).drin a) :
    ∃ b, b < (offset + 1) * bytes ∧
      (handoffByteCell extent b).drin a := by
  simp only [Strecke.drin] at cell
  refine ⟨a - extent.von, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul] at cell ⊢
    omega
  · simp only [handoffByteCell, Strecke.drin]
    omega

/-- Two admitted typed views of one grant, at possibly different widths, charge
    the same single canonical byte of a shared physical address; by
    `handoffByteCell_getrennt` that byte is counted once, not once per view. -/
theorem handoff_two_views_gleicher_byte {b₁ b₂ : Nat} {extent : Strecke} {o₁ o₂ a : Nat}
    (in₁ : extent.enthaelt ⟨extent.von + o₁ * b₁, extent.von + (o₁ + 1) * b₁⟩)
    (c₁ : (⟨extent.von + o₁ * b₁, extent.von + (o₁ + 1) * b₁⟩ : Strecke).drin a)
    (c₂ : (⟨extent.von + o₂ * b₂, extent.von + (o₂ + 1) * b₂⟩ : Strecke).drin a) :
    ∃ b, b < extent.bis - extent.von ∧ (handoffByteCell extent b).drin a := by
  simp only [Strecke.enthaelt] at in₁
  simp only [Strecke.drin] at c₁ c₂
  refine ⟨a - extent.von, ?_, ?_⟩
  · omega
  · simp only [handoffByteCell, Strecke.drin]
    omega

/-- Exact relation of the canonical byte charge to the B21 logical-cell counter:
    a view of width `bytes` charges `footprint / bytes` cells of `bytes` bytes,
    which never exceeds the footprint and equals it only for a complete view.
    The canonical width-one charge is the footprint itself. -/
theorem handoff_view_count_relation {bytes : Nat} (positive : 0 < bytes) (extent : Strecke) :
    ((extent.bis - extent.von) / bytes) * bytes ≤ extent.bis - extent.von ∧
    (((extent.bis - extent.von) / bytes) * bytes = extent.bis - extent.von ↔
      (extent.bis - extent.von) % bytes = 0) := by
  let footprint := extent.bis - extent.von
  change footprint / bytes * bytes ≤ footprint ∧
    (footprint / bytes * bytes = footprint ↔ footprint % bytes = 0)
  have decomp : footprint = (footprint / bytes) * bytes + footprint % bytes := (Nat.div_add_mod' footprint bytes).symm
  constructor
  · exact Nat.div_mul_le_self footprint bytes
  · constructor <;> intro h <;> omega

end Gabbro.Core.Beobachtung
