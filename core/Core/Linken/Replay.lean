module

public import Core.Linken.SchrittProjektion

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A head of a concatenation belongs to the first fragment or to the second fragment at the
    relocated state. The head part of `zustandsBedarf_anhaengen`, without a guard premise. -/
theorem kopf_anhaengen_zerlegt (a b : Fragment) (s : Zustand) (c : Kontext) (cmd : Befehl)
    (h : kopf (a.anhaengen b).code s c = some cmd) :
    kopf a.code s c = some cmd ∨ ∃ s' : Zustand, kopf b.code s' c = some cmd := by
  by_cases hlt : (s.lokal c).pc < a.code.length
  · left
    rw [kopf_anhaengen_vorne a b s c hlt] at h
    exact h
  · right
    have hle : a.code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
    refine ⟨zustandImModul a.code.length c s, ?_⟩
    exact kopf_anhaengen_hinten a b s c cmd hle h

/-- Iterating over modules: a head of the linked code belongs either to the empty accumulator
    (impossible) or to one module at a state relocated by that module's concatenation offset. -/
theorem kopf_foldl_hat_modul (ms : List Modul) (acc : Fragment) (off : Nat) (s : Zustand)
    (c : Kontext) (cmd : Befehl)
    (h : kopf ((bindefragmente ms).foldl Fragment.anhaengen acc).code s c = some cmd) :
    kopf acc.code s c = some cmd ∨
      ∃ m ∈ ms, ∃ o, kopf m.fragment.code (zustandImModul (off + o) c s) c = some cmd := by
  induction ms generalizing acc off s with
  | nil => exact Or.inl h
  | cons m rest ih =>
    let bound := m.bindefragment (hatFortsetzung rest)
    change kopf ((bindefragmente rest).foldl Fragment.anhaengen (acc.anhaengen bound)).code s c =
      some cmd at h
    rcases ih (acc.anhaengen bound) off s h with hacc | hrest
    · rcases kopf_anhaengen_zerlegt acc bound s c cmd hacc with hacc' | hm
      · exact Or.inl hacc'
      · rcases hm with ⟨s', headm⟩
        refine Or.inr ⟨m, List.mem_cons_self, off + acc.code.length, ?_⟩
        have hlen : bound.code.length = m.fragment.code.length := bindefragment_laenge m (hatFortsetzung rest)
        rw [hlen]
        exact headm
    · rcases hrest with ⟨m', hm', o, headm'⟩
      exact Or.inr ⟨m', List.mem_cons_of_mem _ hm', o, headm'⟩

/-- A head of the linked code belongs to some module at the state relocated by that module's
    cumulative concatenation offset. -/
theorem kopf_hat_modul_mitOff (plan : Bauplan) (s : Zustand) (c : Kontext) (cmd : Befehl)
    (h : kopf (verknuepfteFragmente plan).code s c = some cmd) :
    ∃ m ∈ plan.module, ∃ off, kopf m.fragment.code (zustandImModul off c s) c = some cmd := by
  unfold verknuepfteFragmente at h
  rcases kopf_foldl_hat_modul plan.module Fragment.leer 0 s c cmd h with hacc | hmods
  · rw [kopf_leer] at hacc
    cases hacc
  · exact hmods

end Gabbro.Core.Linken
