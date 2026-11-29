module

public import Core.Linken.Chirurgie.Segment
public import Core.Linken.Abgeschottet

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A head strictly inside the accumulator survives any number of appended fragments. -/
theorem kopf_foldl_anhaengen_vorne (fs : List Fragment) (acc : Fragment) (s : Zustand)
    (c : Kontext) (b : Befehl) (h : (s.lokal c).pc < acc.code.length)
    (head : kopf (fs.foldl Fragment.anhaengen acc).code s c = some b) :
    kopf acc.code s c = some b := by
  induction fs generalizing acc with
  | nil => simpa only [List.foldl_nil] using head
  | cons f fs ih =>
    change kopf (fs.foldl Fragment.anhaengen (acc.anhaengen f)).code s c = some b at head
    have h' : (s.lokal c).pc < (acc.anhaengen f).code.length := by
      rw [Fragment.anhaengen_code, List.length_append]
      exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    have hf := ih (acc.anhaengen f) h' head
    rw [Fragment.anhaengen_code, kopf_anhaengen_vorne acc f s c h] at hf
    exact hf

/-- A head past the accumulator belongs to one of the appended fragments, and its position lies
    in that fragment's own segment at the state relocated by the cumulative offset. -/
theorem kopf_foldl_anhaengen_imSegment (fs : List Fragment) (acc : Fragment) (s : Zustand)
    (c : Kontext) (b : Befehl) (hle : acc.code.length ≤ (s.lokal c).pc)
    (head : kopf (fs.foldl Fragment.anhaengen acc).code s c = some b) :
    ∃ f ∈ fs, ∃ o : Nat,
      acc.code.length + o ≤ (s.lokal c).pc ∧
      (s.lokal c).pc < acc.code.length + o + f.code.length ∧
      kopf f.code (zustandImModul (acc.code.length + o) c s) c = some b := by
  induction fs generalizing acc with
  | nil =>
    have hcode : acc.code[(s.lokal c).pc]? = some b := kopf_code head
    rw [List.getElem?_eq_none hle] at hcode
    cases hcode
  | cons f fs ih =>
    change kopf (fs.foldl Fragment.anhaengen (acc.anhaengen f)).code s c = some b at head
    by_cases hlt : (s.lokal c).pc < (acc.anhaengen f).code.length
    · have hf_head := kopf_foldl_anhaengen_vorne fs (acc.anhaengen f) s c b hlt head
      have head_f := kopf_anhaengen_hinten acc f s c b hle hf_head
      refine ⟨f, List.mem_cons_self, 0, ?_, ?_, ?_⟩
      · simpa only [Nat.add_zero] using hle
      · simpa only [Nat.add_zero, Fragment.anhaengen_code, List.length_append] using hlt
      · simpa only [Nat.add_zero] using head_f
    · have hge : (acc.anhaengen f).code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
      rcases ih (acc.anhaengen f) hge head with ⟨f', hf', o, hle', hlt', ho⟩
      refine ⟨f', List.mem_cons_of_mem _ hf', f.code.length + o, ?_, ?_, ?_⟩
      · rw [Fragment.anhaengen_code, List.length_append]
        omega
      · rw [Fragment.anhaengen_code, List.length_append]
        omega
      · convert ho using 2
        rw [Fragment.anhaengen_code, List.length_append]
        omega

/-- Every bound fragment of a concatenated plan is the binding of one of its modules. -/
theorem mem_bindefragmente (ms : List Modul) (f : Fragment) (h : f ∈ bindefragmente ms) :
    ∃ m ∈ ms, ∃ rest : List Modul, f = m.bindefragment (hatFortsetzung rest) := by
  induction ms with
  | nil => simp only [bindefragmente, List.not_mem_nil] at h
  | cons m rest ih =>
    simp only [bindefragmente, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨m, List.mem_cons_self, rest, h.symm⟩
    · rcases ih h with ⟨m', hm', rest', hf⟩
      exact ⟨m', List.mem_cons_of_mem _ hm', rest', hf⟩

/-- A guard use of the linked whole belongs to a module whose segment contains the acting
    position. This strengthens `zustandsBedarfBei_hat_modul_mitOff` by the layout band, which is
    what the segment surgery needs to keep the acting context inside one module. -/
theorem zustandsBedarfBei_foldl_mitBand (ms : List Modul) (acc : Fragment) (s : Zustand)
    (c : Kontext) (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei ((bindefragmente ms).foldl Fragment.anhaengen acc) c s op args) :
    zustandsBedarfBei acc c s op args ∨
      ∃ m ∈ ms, ∃ o : Nat, acc.code.length + o ≤ (s.lokal c).pc ∧
        (s.lokal c).pc < acc.code.length + o + m.fragment.code.length ∧
        zustandsBedarfBei m.fragment c (zustandImModul (acc.code.length + o) c s) op args := by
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
        rw [Fragment.anhaengen_code, kopf_anhaengen_vorne acc bound s c hlt] at head
        exact head
      · right
        have hge : acc.code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
        obtain ⟨b, head, guard⟩ := hacc
        have head_bound := kopf_anhaengen_hinten acc bound s c b hge head
        have lookup : bound.code[((zustandImModul acc.code.length c s).lokal c).pc]? = some b := kopf_code head_bound
        rcases bindefragment_befehl m rest _ b lookup with input | bridge
        · refine ⟨m, List.mem_cons_self, acc.code.length, le_rfl, ?_, ?_⟩
          · have hpos := (List.getElem?_eq_some_iff.mp input).1
            rw [zustandImModul_lokal_pc] at hpos
            omega
          · refine ⟨b, ?_, ?_⟩
            · apply kopf_gleich_am_pc
              rw [zustandImModul_lokal_pc]
              exact input
            · rw [zustandImModul_frame, frameZurueck_guard]
              exact guard
        · obtain ⟨rfl, _, _⟩ := bridge
          simp only [Befehl.guard] at guard
    · rcases hrest with ⟨m', hm', o, hle, hlt, needm'⟩
      exact Or.inr ⟨m', List.mem_cons_of_mem _ hm', o, hle, hlt, needm'⟩

/-- A guard use of the whole at a linked run cut belongs to a module whose segment contains the
    acting position, with the module-local guard use at the relocated state. -/
theorem zustandsBedarfBei_hat_modul_mitBand (plan : Bauplan) (s : Zustand) (c : Kontext)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei (verknuepfteFragmente plan) c s op args) :
    ∃ m ∈ plan.module, ∃ off : Nat, off ≤ (s.lokal c).pc ∧
      (s.lokal c).pc < off + m.fragment.code.length ∧
      zustandsBedarfBei m.fragment c (zustandImModul off c s) op args := by
  unfold verknuepfteFragmente at need
  rcases zustandsBedarfBei_foldl_mitBand plan.module Fragment.leer s c op args need with hacc | hmods
  · rcases hacc with ⟨b, head, _⟩
    rw [kopf_leer] at head
    cases head
  · rcases hmods with ⟨m, hm, off, hle, hlt, needm⟩
    simpa only [Fragment.leer, List.length_nil, Nat.zero_add] using ⟨m, hm, off, hle, hlt, needm⟩

/-- The forward half of head localization: a head of the linked whole at a position inside the
    segment of a bound fragment is the head of that bound fragment at the relocated state. -/
theorem kopf_im_fragment_foldl (pre : List Fragment) (f : Fragment) (post : List Fragment)
    (acc : Fragment) (s : Zustand) (c : Kontext) (b : Befehl)
    (hle : acc.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length ≤ (s.lokal c).pc)
    (hlt : (s.lokal c).pc < acc.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length + f.code.length)
    (head : kopf ((pre ++ f :: post).foldl Fragment.anhaengen acc).code s c = some b) :
    kopf f.code (zustandImModul (acc.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length) c s) c = some b := by
  induction pre generalizing acc with
  | nil =>
    change kopf ((f :: post).foldl Fragment.anhaengen acc).code s c = some b at head
    have hle' : acc.code.length ≤ (s.lokal c).pc := by
      simpa only [List.foldl_nil, Fragment.leer, List.length_nil, Nat.zero_add] using hle
    have hlt' : (s.lokal c).pc < (acc.anhaengen f).code.length := by
      simpa only [List.foldl_nil, Fragment.leer, List.length_nil, Nat.zero_add,
        Fragment.anhaengen_code, List.length_append] using hlt
    have hacc := kopf_foldl_anhaengen_vorne post (acc.anhaengen f) s c b hlt' head
    simpa only [List.foldl_nil, Fragment.leer, List.length_nil, Nat.add_zero] using
      kopf_anhaengen_hinten acc f s c b hle' hacc
  | cons g pre ih =>
    simp only [List.cons_append, List.foldl_cons] at head
    let acc' := acc.anhaengen g
    have hacc' : acc'.code.length = acc.code.length + g.code.length := by
      simp only [acc', Fragment.anhaengen_code, List.length_append]
    have hpre : ((g :: pre).foldl Fragment.anhaengen Fragment.leer).code.length =
        g.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length := by
      rw [List.foldl_cons, Fragment.anhaengen_code, List.length_append]
      simp only [Fragment.leer, List.length_nil, Nat.zero_add]
    have hle' : acc'.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length ≤ (s.lokal c).pc := by
      rw [hacc', ← hpre]
      exact hle
    have hlt' : (s.lokal c).pc < acc'.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length + f.code.length := by
      rw [hacc', ← hpre]
      exact hlt
    have ihres := ih acc' s b hle' hlt' head
    have hoff : acc'.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length =
        acc.code.length + ((g :: pre).foldl Fragment.anhaengen Fragment.leer).code.length := by
      rw [hacc', hpre]
    rw [← hoff] at ihres
    exact ihres

end Gabbro.Core.Linken
