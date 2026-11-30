module

public import Core.Linken.Montage.Bruecke

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Band-indexed guard localization: a guard use of a fold belongs either to the accumulator or to
    a module whose layout band contains the acting position. This is the band form of
    `zustandsBedarfBei_foldl_mitBand`; it carries the band membership the segment surgery needs. -/
theorem zustandsBedarfBei_foldl_mitBand' (ms : List Modul) (acc : Fragment) (s : Zustand)
    (c : Kontext) (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei ((bindefragmente ms).foldl Fragment.anhaengen acc) c s op args) :
    zustandsBedarfBei acc c s op args ∨
      ∃ o m, (o, m) ∈ modulBaender ms acc.code.length ∧
        o ≤ (s.lokal c).pc ∧ (s.lokal c).pc < o + m.fragment.code.length ∧
        zustandsBedarfBei m.fragment c (zustandImModul o c s) op args := by
  induction ms generalizing acc s with
  | nil => exact Or.inl need
  | cons m rest ih =>
    let bound := m.bindefragment (hatFortsetzung rest)
    change zustandsBedarfBei ((bindefragmente rest).foldl Fragment.anhaengen (acc.anhaengen bound)) c s op args at need
    rcases ih (acc.anhaengen bound) s need with hacc | hrest
    · by_cases hlt : (s.lokal c).pc < acc.code.length
      · left
        obtain ⟨b, head, guard⟩ := hacc
        refine ⟨b, ?_, guard⟩
        rw [kopf_anhaengen_vorne acc bound s c hlt] at head
        exact head
      · right
        have hge : acc.code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
        obtain ⟨b, head, guard⟩ := hacc
        have head_bound := kopf_anhaengen_hinten acc bound s c b hge head
        have lookup : bound.code[((zustandImModul acc.code.length c s).lokal c).pc]? = some b := kopf_code head_bound
        rcases bindefragment_befehl m rest _ b lookup with input | bridge
        · refine ⟨acc.code.length, m, ?_, hge, ?_, ?_⟩
          · simp only [modulBaender, List.mem_cons]
            exact Or.inl trivial
          · have hpos := (List.getElem?_eq_some_iff.mp input).1
            rw [zustandImModul_lokal_pc] at hpos
            omega
          · refine ⟨b, ?_, ?_⟩
            · rw [kopf_gleich_am_pc m.fragment.code bound.code
                (zustandImModul acc.code.length c s) c (input.trans lookup.symm)]
              exact head_bound
            · rw [zustandImModul_frame, frameZurueck_guard]
              exact guard
        · obtain ⟨rfl, _, _⟩ := bridge
          simp only [Befehl.guard] at guard
          cases guard
    · right
      rcases hrest with ⟨o, m', hmem, hle, hlt, needm'⟩
      have hlenbound : (acc.anhaengen bound).code.length = acc.code.length + m.fragment.code.length := by
        simp only [bound, fragment_anhaengen_code, List.length_append, bindefragment_laenge]
      have hmem' : (o, m') ∈ modulBaender rest (acc.code.length + m.fragment.code.length) := by
        simpa only [hlenbound] using hmem
      refine ⟨o, m', ?_, hle, hlt, needm'⟩
      simp only [modulBaender, List.mem_cons]
      exact Or.inr hmem'

/-- A guard use of a linked whole belongs to a module whose layout band contains the acting
    position, and whose own code carries the relocated guard use. -/
theorem zustandsBedarfBei_band (plan : Bauplan) (s : Zustand) (c : Kontext)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei (verknuepfteFragmente plan) c s op args) :
    ∃ o m, (o, m) ∈ modulBaender plan.module 0 ∧
      o ≤ (s.lokal c).pc ∧ (s.lokal c).pc < o + m.fragment.code.length ∧
      zustandsBedarfBei m.fragment c (zustandImModul o c s) op args := by
  unfold verknuepfteFragmente at need
  rcases zustandsBedarfBei_foldl_mitBand' plan.module Fragment.leer s c op args need with hacc | hmods
  · rcases hacc with ⟨b, head, _⟩
    rw [kopf_leer s c] at head
    cases head
  · simpa only [Fragment.leer, List.length_nil, Nat.zero_add] using hmods

/-- A guard use is never poised at the synthesized library transfer. -/
theorem guard_head_nicht_bruecke (plan : Bauplan) (s : Zustand) (c : Kontext)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei (verknuepfteFragmente plan) c s op args) :
    kopf (verknuepfteFragmente plan).code s c ≠ some (.springe 1) := by
  obtain ⟨b, head, guard⟩ := need
  intro hbr
  rw [hbr] at head
  cases head
  simp only [Befehl.guard] at guard
  cases guard

/-- Head localization inside a layout band: a head of the linked whole at a position strictly
    inside a module's band is the head of that module's standalone code at the relocated state,
    provided the instruction is not the generated library transfer. -/
theorem kopf_foldl_mitBand (ms : List Modul) (acc : Fragment) (s : Zustand) (c : Kontext) (b : Befehl)
    (hleacc : acc.code.length ≤ (s.lokal c).pc)
    (hnotbridge : b ≠ .springe 1)
    (head : kopf ((bindefragmente ms).foldl Fragment.anhaengen acc).code s c = some b) :
    ∃ o m, (o, m) ∈ modulBaender ms acc.code.length ∧
      o ≤ (s.lokal c).pc ∧ (s.lokal c).pc < o + m.fragment.code.length ∧
      kopf m.fragment.code (zustandImModul o c s) c = some b := by
  induction ms generalizing acc s with
  | nil =>
    have hcode := kopf_code head
    change acc.code[(s.lokal c).pc]? = some b at hcode
    rw [List.getElem?_eq_none hleacc] at hcode
    cases hcode
  | cons m rest ih =>
    let bound := m.bindefragment (hatFortsetzung rest)
    change kopf ((bindefragmente rest).foldl Fragment.anhaengen (acc.anhaengen bound)).code s c = some b at head
    by_cases hlt : (s.lokal c).pc < (acc.anhaengen bound).code.length
    · have hbound := kopf_foldl_anhaengen_vorne (bindefragmente rest) (acc.anhaengen bound) s c b hlt head
      by_cases hacc_lt : (s.lokal c).pc < acc.code.length
      · omega
      · have hge : acc.code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hacc_lt
        have head_bound := kopf_anhaengen_hinten acc bound s c b hge hbound
        have lookup : bound.code[((zustandImModul acc.code.length c s).lokal c).pc]? = some b := kopf_code head_bound
        rcases bindefragment_befehl m rest _ b lookup with input | bridge
        · refine ⟨acc.code.length, m, ?_, hge, ?_, ?_⟩
          · simp only [modulBaender, List.mem_cons]
            exact Or.inl trivial
          · have hpos := (List.getElem?_eq_some_iff.mp input).1
            rw [zustandImModul_lokal_pc] at hpos
            omega
          · rw [kopf_gleich_am_pc m.fragment.code bound.code
              (zustandImModul acc.code.length c s) c (input.trans lookup.symm)]
            exact head_bound
        · obtain ⟨rfl, _, _⟩ := bridge
          exact (hnotbridge rfl).elim
    · have hge : (acc.anhaengen bound).code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
      have hlenbound : (acc.anhaengen bound).code.length = acc.code.length + m.fragment.code.length := by
        simp only [bound, fragment_anhaengen_code, List.length_append, bindefragment_laenge]
      rcases ih (acc.anhaengen bound) s hge head with ⟨o, m', hmem, hle', hlt', headm'⟩
      refine ⟨o, m', ?_, hle', hlt', headm'⟩
      have hmem' : (o, m') ∈ modulBaender rest (acc.code.length + m.fragment.code.length) := by
        simpa only [hlenbound] using hmem
      simp only [modulBaender, List.mem_cons]
      exact Or.inr hmem'

/-- The band-indexed form of head localization for the linked whole. -/
theorem kopf_im_band (plan : Bauplan) (s : Zustand) (c : Kontext) (b : Befehl)
    (o : Nat) (m : Modul) (hband : (o, m) ∈ modulBaender plan.module 0)
    (hle : o ≤ (s.lokal c).pc) (hlt : (s.lokal c).pc < o + m.fragment.code.length)
    (hnotbridge : b ≠ .springe 1)
    (head : kopf (verknuepfteFragmente plan).code s c = some b) :
    kopf m.fragment.code (zustandImModul o c s) c = some b := by
  unfold verknuepfteFragmente at head
  rcases kopf_foldl_mitBand plan.module Fragment.leer s c b
      (by simp only [Fragment.leer, List.length_nil, Nat.zero_le]) hnotbridge head with
    ⟨o', m', hband', hle', hlt', head'⟩
  have heq := modulBaender_eindeutig plan.module 0 (s.lokal c).pc o m hband ⟨hle, hlt⟩
    o' m' hband' ⟨hle', hlt'⟩
  cases heq
  exact head'

/-- Head localization with the generated bridge excluded only at the last slot of its own band.
    A user instruction `springe 1` inside a band is admitted; the premise rules out exactly the
    synthesized transfer, which `bindefragment` places at the band's last slot. -/
theorem kopf_foldl_mitBand' (ms : List Modul) (acc : Fragment) (s : Zustand) (c : Kontext) (b : Befehl)
    (hleacc : acc.code.length ≤ (s.lokal c).pc)
    (hnotbridge : ∀ o m, (o, m) ∈ modulBaender ms acc.code.length →
      o ≤ (s.lokal c).pc → (s.lokal c).pc < o + m.fragment.code.length →
      ¬ ((s.lokal c).pc = o + m.fragment.code.length - 1 ∧ b = .springe 1))
    (head : kopf ((bindefragmente ms).foldl Fragment.anhaengen acc).code s c = some b) :
    ∃ o m, (o, m) ∈ modulBaender ms acc.code.length ∧
      o ≤ (s.lokal c).pc ∧ (s.lokal c).pc < o + m.fragment.code.length ∧
      kopf m.fragment.code (zustandImModul o c s) c = some b := by
  induction ms generalizing acc s with
  | nil =>
      have hcode := kopf_code head
      change acc.code[(s.lokal c).pc]? = some b at hcode
      rw [List.getElem?_eq_none hleacc] at hcode
      cases hcode
  | cons m rest ih =>
      let bound := m.bindefragment (hatFortsetzung rest)
      have hlenbound : (acc.anhaengen bound).code.length =
          acc.code.length + m.fragment.code.length := by
        simp only [bound, fragment_anhaengen_code, List.length_append, bindefragment_laenge]
      change kopf ((bindefragmente rest).foldl Fragment.anhaengen (acc.anhaengen bound)).code s c = some b at head
      by_cases hlt : (s.lokal c).pc < (acc.anhaengen bound).code.length
      · have hbound := kopf_foldl_anhaengen_vorne (bindefragmente rest) (acc.anhaengen bound) s c b hlt head
        by_cases hacc_lt : (s.lokal c).pc < acc.code.length
        · omega
        · have hge : acc.code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hacc_lt
          have head_bound := kopf_anhaengen_hinten acc bound s c b hge hbound
          have lookup : bound.code[((zustandImModul acc.code.length c s).lokal c).pc]? = some b := kopf_code head_bound
          rcases bindefragment_befehl m rest _ b lookup with input | bridge
          · refine ⟨acc.code.length, m, ?_, hge, ?_, ?_⟩
            · simp only [modulBaender, List.mem_cons]
              exact Or.inl trivial
            · have hpos := (List.getElem?_eq_some_iff.mp input).1
              rw [zustandImModul_lokal_pc] at hpos
              omega
            · rw [kopf_gleich_am_pc m.fragment.code bound.code
                (zustandImModul acc.code.length c s) c (input.trans lookup.symm)]
              exact head_bound
          · obtain ⟨hbeq, hposlen, _⟩ := bridge
            have hrelpos : ((zustandImModul acc.code.length c s).lokal c).pc =
                (s.lokal c).pc - acc.code.length := by
              rw [zustandImModul_lokal_pc]
            rw [hrelpos] at hposlen
            have hltmod : (s.lokal c).pc < acc.code.length + m.fragment.code.length := by omega
            exfalso
            exact (hnotbridge acc.code.length m (by
                simp only [modulBaender, List.mem_cons]
                exact Or.inl trivial) hge hltmod ⟨by omega, hbeq⟩)
      · have hge : (acc.anhaengen bound).code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
        rcases ih (acc.anhaengen bound) s hge (fun o m' hmem' ho hl' => by
            intro hb
            apply hnotbridge o m'
            · simp only [modulBaender, List.mem_cons]
              exact Or.inr (by simpa only [hlenbound] using hmem')
            · exact ho
            · exact hl'
            · exact hb) head with ⟨o, m', hmem, hle', hlt', headm'⟩
        refine ⟨o, m', ?_, hle', hlt', headm'⟩
        simp only [modulBaender, List.mem_cons]
        exact Or.inr (by simpa only [hlenbound] using hmem)

/-- The band-indexed head localization whose bridge premise holds only at the band's last slot.
    This is the form used by the surgery: the segment predicate excludes the generated transfer
    only at that slot. -/
theorem kopf_im_band' (plan : Bauplan) (s : Zustand) (c : Kontext) (b : Befehl)
    (o : Nat) (m : Modul) (hband : (o, m) ∈ modulBaender plan.module 0)
    (hle : o ≤ (s.lokal c).pc) (hlt : (s.lokal c).pc < o + m.fragment.code.length)
    (hnotbridge : ¬ ((s.lokal c).pc = o + m.fragment.code.length - 1 ∧ b = .springe 1))
    (head : kopf (verknuepfteFragmente plan).code s c = some b) :
    kopf m.fragment.code (zustandImModul o c s) c = some b := by
  unfold verknuepfteFragmente at head
  rcases kopf_foldl_mitBand' plan.module Fragment.leer s c b
      (by simp only [Fragment.leer, List.length_nil, Nat.zero_le])
      (fun o' m' hband' hle' hlt' => by
        intro hb
        have heq := modulBaender_eindeutig plan.module 0 (s.lokal c).pc o m hband ⟨hle, hlt⟩
          o' m' hband' ⟨hle', hlt'⟩
        cases heq
        exact hnotbridge hb)
      head with ⟨o', m', hband', hle', hlt', head'⟩
  have heq := modulBaender_eindeutig plan.module 0 (s.lokal c).pc o m hband ⟨hle, hlt⟩
    o' m' hband' ⟨hle', hlt'⟩
  cases heq
  exact head'

end Gabbro.Core.Linken
