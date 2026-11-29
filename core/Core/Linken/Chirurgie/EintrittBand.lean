module

public import Core.Linken.Chirurgie.BandZuordnung

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A slot strictly inside the accumulator survives any number of appended fragments. -/
theorem code_foldl_anhaengen_vorne (fs : List Fragment) (acc : Fragment) (p : Nat)
    (h : p < acc.code.length) :
    (fs.foldl Fragment.anhaengen acc).code[p]? = acc.code[p]? := by
  induction fs generalizing acc with
  | nil => simp only [List.foldl_nil]
  | cons f fs ih =>
    change (fs.foldl Fragment.anhaengen (acc.anhaengen f)).code[p]? = acc.code[p]?
    have h' : p < (acc.anhaengen f).code.length := by
      rw [fragment_anhaengen_code, List.length_append]
      exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    rw [ih (acc.anhaengen f) h']
    rw [fragment_anhaengen_code, List.getElem?_append_left h]

/-- A slot past the accumulator belongs to one of the appended fragments, with its position in
    that fragment's own segment. -/
theorem code_foldl_anhaengen_imSegment (fs : List Fragment) (acc : Fragment) (p : Nat)
    (hle : acc.code.length ≤ p)
    (hp : p < (fs.foldl Fragment.anhaengen acc).code.length) :
    ∃ f ∈ fs, ∃ o : Nat, o ≤ p ∧ p < o + f.code.length ∧
      f.code[p - o]? = (fs.foldl Fragment.anhaengen acc).code[p]? := by
  induction fs generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at hp
    omega
  | cons f fs ih =>
    change p < (fs.foldl Fragment.anhaengen (acc.anhaengen f)).code.length at hp
    by_cases hlt : p < (acc.anhaengen f).code.length
    · have hres := code_foldl_anhaengen_vorne fs (acc.anhaengen f) p hlt
      have hf : f.code[p - acc.code.length]? = (acc.anhaengen f).code[p]? := by
        rw [fragment_anhaengen_code, List.getElem?_append_right hle]
      refine ⟨f, List.mem_cons_self, acc.code.length, hle, ?_, ?_⟩
      · simpa only [fragment_anhaengen_code, List.length_append] using hlt
      · change f.code[p - acc.code.length]? =
          (fs.foldl Fragment.anhaengen (acc.anhaengen f)).code[p]?
        rw [hres, hf]
    · have hge : (acc.anhaengen f).code.length ≤ p := Nat.le_of_not_gt hlt
      rcases ih (acc.anhaengen f) hge hp with ⟨f', hf', o, hle', hlt', hres⟩
      exact ⟨f', List.mem_cons_of_mem _ hf', o, hle', hlt', hres⟩

/-- A slot of the linked whole inside a band belongs to that band's module. The generated library
    transfer is not a definition and does not install a continuation, so for definition and
    continuation targets it never applies. -/
theorem code_imBand (plan : Bauplan) (p : Nat)
    (hp : p < (verknuepfteFragmente plan).code.length) (b : Befehl)
    (hslot : (verknuepfteFragmente plan).code[p]? = some b)
    (hnotbridge : b ≠ .springe 1) :
    ∃ m ∈ plan.module, ∃ o : Nat, o ≤ p ∧ p < o + m.fragment.code.length ∧
      m.fragment.code[p - o]? = some b := by
  unfold verknuepfteFragmente at hp hslot
  have hle : Fragment.leer.code.length ≤ p := by simp only [Fragment.leer, List.length_nil, Nat.zero_le]
  rcases code_foldl_anhaengen_imSegment (bindefragmente plan.module) Fragment.leer p hle hp with
    ⟨f, hfmem, o, hle', hlt', hlocal⟩
  rcases mem_bindefragmente plan.module f hfmem with ⟨m, hm, rest, rfl⟩
  have lookup : (m.bindefragment (hatFortsetzung rest)).code[p - o]? = some b := by
    rw [hlocal, hslot]
  rcases bindefragment_befehl m rest (p - o) b lookup with input | bridge
  · exact ⟨m, hm, o, hle', by simpa only [bindefragment_laenge] using hlt', input⟩
  · rcases bridge with ⟨rfl, _, _⟩
    exact (hnotbridge rfl).elim

end Gabbro.Core.Linken
