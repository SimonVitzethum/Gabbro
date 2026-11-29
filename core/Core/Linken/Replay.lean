module

public import Core.Linken.SchrittProjektion

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A guard use of a concatenation at a fixed context belongs to the first fragment or to the
    second fragment at the relocated state. -/
theorem zustandsBedarfBei_anhaengen (a b : Fragment) (s : Zustand) (c : Kontext)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei (a.anhaengen b) c s op args) :
    zustandsBedarfBei a c s op args ∨
      zustandsBedarfBei b c (zustandImModul a.code.length c s) op args := by
  rcases need with ⟨cmd, head, guard⟩
  by_cases hlt : (s.lokal c).pc < a.code.length
  · left
    refine ⟨cmd, ?_, guard⟩
    rw [kopf_anhaengen_vorne a b s c hlt] at head
    exact head
  · right
    have hle : a.code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
    refine ⟨cmd, ?_, ?_⟩
    · exact kopf_anhaengen_hinten a b s c cmd hle head
    · exact guard_zustandImModul a.code.length c s cmd op args guard

/-- The synthesized bridge instruction carries no guard, so a guard use at a bound fragment at a
    fixed context is a guard use of the standalone fragment. -/
theorem zustandsBedarfBei_bindefragment (m : Modul) (rest : List Modul) (s : Zustand)
    (c : Kontext) (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei (m.bindefragment (hatFortsetzung rest)) c s op args) :
    zustandsBedarfBei m.fragment c s op args := by
  obtain ⟨b, head, guard⟩ := need
  have lookup : (m.bindefragment (hatFortsetzung rest)).code[(s.lokal c).pc]? = some b := by
    unfold kopf at head
    split at head <;> try contradiction
    split at head <;> try contradiction
    split at head <;> first | exact head | contradiction
  rcases bindefragment_befehl m rest (s.lokal c).pc b lookup with input | ⟨rfl, _, _⟩
  · rw [kopf_gleich_am_pc _ _ s c (lookup.trans input.symm)] at head
    exact ⟨b, head, guard⟩
  · cases guard

/-- Iterating over modules: a guard use of the linked code at a fixed context belongs either to
    the accumulator or to one module at a state relocated by that module's cumulative offset. -/
theorem zustandsBedarfBei_foldl (ms : List Modul) (acc : Fragment) (s : Zustand) (c : Kontext)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei ((bindefragmente ms).foldl Fragment.anhaengen acc) c s op args) :
    zustandsBedarfBei acc c s op args ∨
      ∃ m ∈ ms, ∃ o, zustandsBedarfBei m.fragment c (zustandImModul o c s) op args := by
  induction ms generalizing acc s with
  | nil => exact Or.inl need
  | cons m rest ih =>
    let bound := m.bindefragment (hatFortsetzung rest)
    change zustandsBedarfBei ((bindefragmente rest).foldl Fragment.anhaengen
      (acc.anhaengen bound)) c s op args at need
    rcases ih (acc.anhaengen bound) s need with hacc | hrest
    · rcases zustandsBedarfBei_anhaengen acc bound s c op args hacc with hacc' | hm
      · exact Or.inl hacc'
      · refine Or.inr ⟨m, List.mem_cons_self, acc.code.length, ?_⟩
        exact zustandsBedarfBei_bindefragment m rest (zustandImModul acc.code.length c s) c
          op args hm
    · rcases hrest with ⟨m', hm', o, needm'⟩
      exact Or.inr ⟨m', List.mem_cons_of_mem _ hm', o, needm'⟩

/-- A guard use of the whole at a fixed context belongs to some module at the state relocated by
    that module's cumulative concatenation offset. -/
theorem zustandsBedarfBei_hat_modul_mitOff (plan : Bauplan) (s : Zustand) (c : Kontext)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei (verknuepfteFragmente plan) c s op args) :
    ∃ m ∈ plan.module, ∃ off, zustandsBedarfBei m.fragment c (zustandImModul off c s) op args := by
  unfold verknuepfteFragmente at need
  rcases zustandsBedarfBei_foldl plan.module Fragment.leer s c op args need with hacc | hmods
  · rcases hacc with ⟨b, head, _⟩
    rw [kopf_leer] at head
    cases head
  · exact hmods

end Gabbro.Core.Linken
