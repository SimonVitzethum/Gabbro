module

public import Core.Linken.OffenSchluss
public import Core.Linken.SchrittProjektion
public import Core.Linken.Replay

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A recorded context entry, moved to a module's segment by its concatenation offset, is an entry
    state of that module: relocation leaves status, return value and stop reason untouched and shifts
    only the acting position back. -/
theorem eintrittszustand_bei_eintrag (m : Modul) (off p : Nat) (c : Kontext) (s : Zustand)
    (heintrag : m.fragment.eintritte c = some p)
    (hpc : (s.lokal c).pc = off + p)
    (hstatus : s.status c = .laeuft)
    (hrueck : (s.lokal c).rueckgabe = none)
    (hstopp : (s.lokal c).stopp = none) :
    Eintrittszustand m (zustandImModul off c s) := by
  refine ⟨c, p, Or.inl ⟨c, heintrag⟩, hstatus, ?_, ?_, ?_⟩
  · rw [zustandImModul_lokal_pc, hpc]
    omega
  · rw [zustandImModul_lokal_rueckgabe, hrueck]
  · rw [zustandImModul_lokal_stopp, hstopp]

/-- A call landing right behind a function definition in a module's segment is an entry state of
    that module. The definition is the source of the function address, so its successor is exactly
    the position the call transfers to. -/
theorem eintrittszustand_nach_definiere (m : Modul) (off i : Nat) (c : Kontext) (s : Zustand)
    (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value)) (globals skip : Nat)
    (measure : Bool) (calls : List Rufstelle) (effects : Option (List CarrierEffect))
    (hcode : m.fragment.code[i]? = some (Befehl.definiere name ps res globals skip measure calls effects))
    (hpc : (s.lokal c).pc = off + i + 1)
    (hstatus : s.status c = .laeuft)
    (hrueck : (s.lokal c).rueckgabe = none)
    (hstopp : (s.lokal c).stopp = none) :
    Eintrittszustand m (zustandImModul off c s) := by
  refine ⟨c, i + 1, Or.inr ⟨i, name, ps, res, globals, skip, measure, calls, effects,
    hcode, rfl⟩, hstatus, ?_, ?_, ?_⟩
  · rw [zustandImModul_lokal_pc, hpc]
    omega
  · rw [zustandImModul_lokal_rueckgabe, hrueck]
  · rw [zustandImModul_lokal_stopp, hstopp]

/-- A context with a head at a cut runs, has no return value and has not stopped. These are exactly
    the frame conditions an entry state asks for at an entry position. -/
theorem kopf_aktiv (code : List Befehl) (s : Zustand) (c : Kontext) (b : Befehl)
    (head : kopf code s c = some b) :
    s.status c = .laeuft ∧ (s.lokal c).rueckgabe = none ∧ (s.lokal c).stopp = none := by
  unfold kopf at head
  cases hstatus : s.status c with
  | ruht => cases head
  | beendet _ => cases head
  | laeuft =>
    cases hr : (s.lokal c).rueckgabe with
    | some _ => cases head
    | none =>
      by_cases hs : (s.lokal c).stopp.isNone
      · exact ⟨hstatus, hr, Option.isNone_iff_eq_none.mp hs⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at head
        cases head

/-- The first index at which an acting position lies in a segment exists and is minimal. This is
    the purely arithmetic half of the entry claim; the step that crosses the segment boundary is
    the part that still needs a run analysis. -/
theorem erstes_segment_vorkommen (pc : Nat → Nat) (off len t : Nat)
    (ht : off ≤ pc t ∧ pc t < off + len) :
    ∃ i₀, i₀ ≤ t ∧ (off ≤ pc i₀ ∧ pc i₀ < off + len) ∧
      ∀ j, j < i₀ → ¬ (off ≤ pc j ∧ pc j < off + len) := by
  let P : Nat → Prop := fun i => off ≤ pc i ∧ pc i < off + len
  have hex : ∃ i, P i := ⟨t, ht⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ht, Nat.find_spec hex, ?_⟩
  intro j hj
  exact Nat.find_min hex hj

end Gabbro.Core.Linken
