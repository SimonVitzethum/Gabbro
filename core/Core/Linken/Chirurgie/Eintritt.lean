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
  refine ⟨c, i + 1, Or.inr (Or.inl ⟨i, name, ps, res, globals, skip, measure, calls, effects,
    hcode, rfl⟩), hstatus, ?_, ?_, ?_⟩
  · rw [zustandImModul_lokal_pc, hpc]
    omega
  · rw [zustandImModul_lokal_rueckgabe, hrueck]
  · rw [zustandImModul_lokal_stopp, hstopp]

/-- The start of a module's segment is an entry state: the whole starts there, or a previous module
    falls through into it. -/
theorem eintrittszustand_bei_null (m : Modul) (off : Nat) (c : Kontext) (s : Zustand)
    (hpc : (s.lokal c).pc = off)
    (hstatus : s.status c = .laeuft)
    (hrueck : (s.lokal c).rueckgabe = none)
    (hstopp : (s.lokal c).stopp = none) :
    Eintrittszustand m (zustandImModul off c s) := by
  refine ⟨c, 0, Or.inr (Or.inr (Or.inl rfl)), hstatus, ?_, ?_, ?_⟩
  · rw [zustandImModul_lokal_pc, hpc]
    omega
  · rw [zustandImModul_lokal_rueckgabe, hrueck]
  · rw [zustandImModul_lokal_stopp, hstopp]

/-- Returning to a successor of a slot that stored a continuation is an entry state of the module:
    a foreign call resumes there with a foreign-computed frame. -/
theorem eintrittszustand_nach_fortsetzung (m : Modul) (off i : Nat) (c : Kontext) (s : Zustand)
    (b : Befehl)
    (hcode : m.fragment.code[i]? = some b)
    (hleg : b.legtFortsetzungAn = true)
    (hpc : (s.lokal c).pc = off + i + 1)
    (hstatus : s.status c = .laeuft)
    (hrueck : (s.lokal c).rueckgabe = none)
    (hstopp : (s.lokal c).stopp = none) :
    Eintrittszustand m (zustandImModul off c s) := by
  refine ⟨c, i + 1, Or.inr (Or.inr (Or.inr ⟨i, b, hcode, hleg, rfl⟩)),
    hstatus, ?_, ?_, ?_⟩
  · rw [zustandImModul_lokal_pc, hpc]
    omega
  · rw [zustandImModul_lokal_rueckgabe, hrueck]
  · rw [zustandImModul_lokal_stopp, hstopp]

/-- A context with a head at a cut runs, has no return value and has not stopped. These are exactly
    the frame conditions an entry state asks for at an entry position. -/
theorem kopf_aktiv (code : List Befehl) (s : Zustand) (c : Kontext) (b : Befehl)
    (head : kopf code s c = some b) :
    s.status c = .laeuft ∧ (s.lokal c).rueckgabe = none ∧ (s.lokal c).stopp = none := by
  have hs : s.status c = .laeuft := by
    cases hst : s.status c with
    | laeuft => rfl
    | ruht => simp only [kopf, hst] at head; cases head
    | beendet _ => simp only [kopf, hst] at head; cases head
  have hr : (s.lokal c).rueckgabe = none := by
    cases hrueck : (s.lokal c).rueckgabe with
    | none => rfl
    | some _ => simp only [kopf, hs, hrueck] at head; cases head
  have hsi : (s.lokal c).stopp.isNone = true := by
    by_cases h : (s.lokal c).stopp.isNone = true
    · exact h
    · simp only [kopf, hs, hr, h, ↓reduceIte] at head
      cases head
  exact ⟨hs, hr, Option.isNone_iff_eq_none.mp hsi⟩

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

/-- The first index whose acting position lies in a segment can be taken at a cut: every index is
    covered by an earlier cut with the same state. This is the first-cut half of the entry claim
    over a whole run; the entry state at that cut is the part that needs the boundary-step analysis. -/
theorem erster_schnitt_im_segment (E : Einheit) (ρ : I.Lauf E) (off len : Nat) (c : Kontext)
    (t : Nat)
    (ht : off ≤ ((ρ.zeit.zustand t).lokal c).pc ∧
      ((ρ.zeit.zustand t).lokal c).pc < off + len) :
    ∃ i₀ : I.Schnitt E ρ, i₀.val ≤ t ∧
      (off ≤ ((ρ.zeit.zustand i₀.val).lokal c).pc ∧
        ((ρ.zeit.zustand i₀.val).lokal c).pc < off + len) ∧
      ∀ (u : I.Schnitt E ρ), u.val < i₀.val →
        ¬ (off ≤ ((ρ.zeit.zustand u.val).lokal c).pc ∧
          ((ρ.zeit.zustand u.val).lokal c).pc < off + len) := by
  let pc : Nat → Nat := fun i => ((ρ.zeit.zustand i).lokal c).pc
  have ht' : off ≤ pc t ∧ pc t < off + len := ht
  obtain ⟨i₀, hle, hseg, hmin⟩ := erstes_segment_vorkommen pc off len t ht'
  obtain ⟨k, hk_le, hk_eq⟩ := Zeitlauf.schnitt_deckt ρ.zeit i₀
  refine ⟨k, Nat.le_trans hk_le hle, ?_, ?_⟩
  · dsimp only [pc] at hseg
    rw [hk_eq]
    exact hseg
  · intro u hu hseg_u
    have hui : u.val < i₀ := Nat.lt_of_lt_of_le hu hk_le
    apply hmin u.val hui
    dsimp only [pc]
    exact hseg_u

end Gabbro.Core.Linken
