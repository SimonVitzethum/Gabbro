module

public import Core.Linken.Chirurgie.Satz.KontextGleich
public import Core.Linken.Abgeschottet

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The code of an appended fragment is the concatenation of the two code lists. -/
theorem fragment_anhaengen_code (a b : Fragment) : (a.anhaengen b).code = a.code ++ b.code := rfl

/-- Folding with a nonempty accumulator appends exactly the folded code to its length. -/
theorem foldl_anhaengen_laenge (fs : List Fragment) (acc : Fragment) :
    (fs.foldl Fragment.anhaengen acc).code.length =
      acc.code.length + (fs.foldl Fragment.anhaengen Fragment.leer).code.length := by
  induction fs generalizing acc with
  | nil =>
    simp only [List.foldl_nil, Fragment.leer, List.length_nil, Nat.add_zero]
  | cons f fs ih =>
    simp only [List.foldl_cons]
    rw [ih (acc.anhaengen f), ih (Fragment.leer.anhaengen f)]
    simp only [fragment_anhaengen_code, List.length_append, Fragment.leer, List.length_nil, Nat.zero_add]
    omega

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
      rw [fragment_anhaengen_code, List.length_append]
      exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    have hf := ih (acc.anhaengen f) h' head
    rw [kopf_anhaengen_vorne acc f s c h] at hf
    exact hf

/-- A head past the accumulator belongs to one of the appended fragments, and its position lies
    in that fragment's own segment at the state relocated by the cumulative offset. -/
theorem kopf_foldl_anhaengen_imSegment (fs : List Fragment) (acc : Fragment) (s : Zustand)
    (c : Kontext) (b : Befehl) (hle : acc.code.length ≤ (s.lokal c).pc)
    (head : kopf (fs.foldl Fragment.anhaengen acc).code s c = some b) :
    ∃ f ∈ fs, ∃ o : Nat,
      o ≤ (s.lokal c).pc ∧ (s.lokal c).pc < o + f.code.length ∧
      kopf f.code (zustandImModul o c s) c = some b := by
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
      refine ⟨f, List.mem_cons_self, acc.code.length, hle, ?_, head_f⟩
      simpa only [fragment_anhaengen_code, List.length_append] using hlt
    · have hge : (acc.anhaengen f).code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
      rcases ih (acc.anhaengen f) hge head with ⟨f', hf', o, hle', hlt', ho⟩
      refine ⟨f', List.mem_cons_of_mem _ hf', o, hle', hlt', ho⟩

/-- Every bound fragment of a concatenated plan is the binding of one of its modules. -/
theorem mem_bindefragmente (ms : List Modul) (f : Fragment) (h : f ∈ bindefragmente ms) :
    ∃ m ∈ ms, ∃ rest : List Modul, f = m.bindefragment (hatFortsetzung rest) := by
  induction ms with
  | nil => simp only [bindefragmente, List.not_mem_nil] at h
  | cons m rest ih =>
    simp only [bindefragmente, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨m, List.mem_cons_self, rest, h⟩
    · rcases ih h with ⟨m', hm', rest', hf⟩
      exact ⟨m', List.mem_cons_of_mem _ hm', rest', hf⟩

/-- A guard use of the linked whole belongs to a module whose segment contains the acting
    position. This strengthens `zustandsBedarfBei_hat_modul_mitOff` by the layout band, which is
    what the segment surgery needs to keep the acting context inside one module. -/
theorem zustandsBedarfBei_foldl_mitBand (ms : List Modul) (acc : Fragment) (s : Zustand)
    (c : Kontext) (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei ((bindefragmente ms).foldl Fragment.anhaengen acc) c s op args) :
    zustandsBedarfBei acc c s op args ∨
      ∃ m ∈ ms, ∃ o : Nat, o ≤ (s.lokal c).pc ∧
        (s.lokal c).pc < o + m.fragment.code.length ∧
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
        · refine ⟨m, List.mem_cons_self, acc.code.length, hge, ?_, ?_⟩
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
  · simpa only [Fragment.leer, List.length_nil, Nat.zero_add] using hmods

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
      simpa only [List.foldl_nil, Fragment.leer, List.length_nil, Nat.add_zero] using hle
    have hlt' : (s.lokal c).pc < (acc.anhaengen f).code.length := by
      simpa only [List.foldl_nil, Fragment.leer, List.length_nil, Nat.add_zero,
        fragment_anhaengen_code, List.length_append] using hlt
    have hacc := kopf_foldl_anhaengen_vorne post (acc.anhaengen f) s c b hlt' head
    simpa only [List.foldl_nil, Fragment.leer, List.length_nil, Nat.add_zero] using
      kopf_anhaengen_hinten acc f s c b hle' hacc
  | cons g pre ih =>
    simp only [List.cons_append, List.foldl_cons] at head
    let acc' := acc.anhaengen g
    have hacc' : acc'.code.length = acc.code.length + g.code.length := by
      simp only [acc', fragment_anhaengen_code, List.length_append]
    have hpre : ((g :: pre).foldl Fragment.anhaengen Fragment.leer).code.length =
        g.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length := by
      rw [List.foldl_cons, foldl_anhaengen_laenge]
      simp only [fragment_anhaengen_code, List.length_append, Fragment.leer, List.length_nil, Nat.zero_add]
    rw [hpre] at hle hlt
    have hle' : acc'.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length ≤ (s.lokal c).pc := by
      rw [hacc']
      omega
    have hlt' : (s.lokal c).pc < acc'.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length + f.code.length := by
      rw [hacc']
      omega
    have ihres := ih acc' hle' hlt' head
    have hoff2 : acc'.code.length + (pre.foldl Fragment.anhaengen Fragment.leer).code.length =
        acc.code.length + ((g :: pre).foldl Fragment.anhaengen Fragment.leer).code.length := by
      rw [hacc', hpre]
      omega
    rw [hoff2] at ihres
    exact ihres

end Gabbro.Core.Linken
