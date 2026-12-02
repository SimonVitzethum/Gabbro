/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotBelege.lean
  Subject:   EXHIBITS FOR SLOTS, FRAMES AND SCOPES (PERFECT-MODEL §8.3 item 10, §8.4).

  The `_erfuellbar` side (the discipline is satisfiable: free, reallocate and reuse a slot
  cell with a memory-safe image) and the `_nichtTrivial` side (the model exhibits the stale
  use too — only the checker excludes it), at `Ref` level over `SlotZellen` traces and at
  machine level over `Speichersicher` runs built with `Laufkonstruktion`.
-/
module

public import Core.Ast.Aggregate.Carrier.SlotObjekte
public import Core.Sicherheit.Laufkonstruktion
public import Core.Sicherheit.Praefix
public import Core.Maschine.Zeitlauf

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref
open Gabbro.Core.Sicherheit
open Gabbro.Core.Sicherheit.Laufkonstruktion

/-- Object `100` backs the demo slot. -/
def demoObj : Nat := 100

/-- Handles of generation `0` and `1` for slot `0` of carrier `0`. -/
def demoH0 : SlotHandle := ⟨0, 0, 0⟩
def demoH1 : SlotHandle := ⟨0, 0, 1⟩

def demoCap0 : Cap := { loc := demoObj, gen := 0, write := true }
def demoCap1 : Cap := { loc := demoObj, gen := 1, write := true }

def demoCell0 : Cell :=
  { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live }
def demoCellF : Cell :=
  { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .freed }
def demoCell1 : Cell :=
  { size := 1, owner := 0, gen := 1, label := 0, kind := .data, purpose := 0, state := .live }

/-- A concrete read event at the demo object. -/
def demoLesen : Event := ⟨0, .read, demoObj, .na, 0, none⟩

def imgA0 : Step := .alloc 0 demoObj 1 0 .data 0 0
def imgR0 : Step := .access 0 demoCap0 demoLesen none 0
def imgF0 : Step := .free 0 demoCap0 0
def imgA1 : Step := .alloc 0 demoObj 1 0 .data 0 0
def imgR1 : Step := .access 0 demoCap1 demoLesen none 0

/-- Open demo carrier. -/
def demoStand : SlotStand :=
  ⟨0, ⟨0, 0, true, [], []⟩, fun _ => 0, fun _ => false⟩

/-- Allocate slot `0`, read it, free it. -/
def demoSpurA : List SlotEreignis :=
  [.alloc 0 demoObj 0, .zugriff 0 demoH0 demoObj demoLesen 0, .free 0 demoH0 demoObj 0]

/-- After the invisible counter reset: reallocate slot `0` (fresh generation) and read it. -/
def demoSpurB : List SlotEreignis :=
  [.alloc 0 demoObj 0, .zugriff 0 demoH1 demoObj demoLesen 0]

def stA : SlotStand :=
  { demoStand with arena := ⟨0, 1, true, [], []⟩,
    gen := Function.update (fun _ => 0) 0 1,
    lebend := Function.update (Function.update (fun _ => false) 0 true) 0 false }

def stR : SlotStand := stA.beendeReset

def stB : SlotStand :=
  { stR with arena := ⟨0, 1, true, [], []⟩,
    gen := Function.update (Function.update (fun _ => 0) 0 1) 0 2,
    lebend := Function.update (fun _ => false) 0 true }

theorem laufA : demoStand.lauf demoSpurA = some (stA, [imgA0, imgR0, imgF0]) := rfl

theorem laufB : stR.lauf demoSpurB = some (stB, [imgA1, imgR1]) := rfl

def s0 : State := State.empty fun _ => 0
def s1 : State := Step.apply s0 imgA0
def s2 : State := Step.apply s1 imgR0
def s3 : State := Step.apply s2 imgF0
def s4 : State := Step.apply s3 imgA1

theorem hc1 : s1.cells demoObj = some demoCell0 := rfl

theorem hm1 : demoCap0 ∈ s1.held 0 := by
  show demoCap0 ∈ demoCap0 :: s0.held 0
  exact List.mem_cons_self _

theorem hc2 : s2.cells demoObj = some demoCell0 := rfl

theorem hm2 : demoCap0 ∈ s2.held 0 := by
  show demoCap0 ∈ demoCap0 :: s0.held 0
  exact List.mem_cons_self _

theorem hc3 : s3.cells demoObj = some demoCellF := rfl

theorem hm3 : demoCap0 ∈ s3.held 0 := by
  show demoCap0 ∈ demoCap0 :: s0.held 0
  exact List.mem_cons_self _

theorem hm4 : demoCap1 ∈ s4.held 0 := by
  show demoCap1 ∈ demoCap1 :: s3.held 0
  exact List.mem_cons_self _

theorem hc4 : s4.cells demoObj = some demoCell1 := rfl

theorem eSafe0 : memorySafeAt s0 imgA0 := by
  simp only [imgA0, memorySafeAt]
  intro b cell hcell hne
  have hempty : s0.cells b = none := rfl
  rw [hempty] at hcell
  cases hcell

theorem eSafe1 : memorySafeAt s1 imgR0 := by
  simp only [imgR0, memorySafeAt, Usable]
  refine ⟨?_, demoCell0, ?_, ?_, ?_, demoCell0, ?_, ?_, ?_, ?_⟩
  · exact hm1
  · exact hc1
  · rfl
  · rfl
  · exact hc1
  · exact Nat.le_refl _
  · exact Nat.lt_succ_self _
  · intro _
    rfl

theorem eSafe2 : memorySafeAt s2 imgF0 := by
  simp only [imgF0, memorySafeAt, Usable]
  refine ⟨?_, demoCell0, ?_, ?_, ?_, ?_⟩
  · exact hm2
  · exact hc2
  · rfl
  · rfl
  · rfl

theorem eSafe3 : memorySafeAt s3 imgA1 := by
  simp only [imgA1, memorySafeAt]
  intro b cell hcell hne
  by_cases heq : b = demoObj
  · subst heq
    have hceq : cell = demoCellF := Option.some.inj (hcell.symm.trans hc3)
    subst hceq
    exact (hne rfl).elim
  · have hnone : s3.cells b = none := by
      simp only [s3, s2, s1, s0, Step.apply, Ref.upd, State.empty, if_neg heq]
    rw [hnone] at hcell
    cases hcell

theorem eSafe4 : memorySafeAt s4 imgR1 := by
  simp only [imgR1, memorySafeAt, Usable]
  refine ⟨?_, demoCell1, ?_, ?_, ?_, demoCell1, ?_, ?_, ?_, ?_⟩
  · exact hm4
  · exact hc4
  · rfl
  · rfl
  · exact hc4
  · exact Nat.le_refl _
  · exact Nat.lt_succ_self _
  · intro _
    rfl

/-- Jointly satisfiable: free slot `0`, reallocate it after the counter reset and reuse the
    cell — every image step is memory-safe. -/
theorem slotFreiNeu_erfuellbar :
    ∃ (s : State) (rs : List Step),
      demoStand.lauf demoSpurA = some (stA, [imgA0, imgR0, imgF0]) ∧
      (stA.beendeReset).lauf demoSpurB = some (stB, [imgA1, imgR1]) ∧
      MemorySafe s [imgA0, imgR0, imgF0, imgA1, imgR1] := by
  refine ⟨s0, [imgA0, imgR0, imgF0, imgA1, imgR1], rfl, rfl, ?_⟩
  intro k st hk
  by_cases hk5 : k < 5
  · interval_cases k
    · have hst : st = imgA0 := by
        simp only [List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t0 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 0 = [] := rfl
      rw [t0]
      show memorySafeAt s0 imgA0
      exact eSafe0
    · have hst : st = imgR0 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t1 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 1 = [imgA0] := rfl
      rw [t1]
      show memorySafeAt s1 imgR0
      exact eSafe1
    · have hst : st = imgF0 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t2 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 2 =
          [imgA0, imgR0] := rfl
      rw [t2]
      show memorySafeAt s2 imgF0
      exact eSafe2
    · have hst : st = imgA1 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t3 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 3 =
          [imgA0, imgR0, imgF0] := rfl
      rw [t3]
      show memorySafeAt s3 imgA1
      exact eSafe3
    · have hst : st = imgR1 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hk
        exact (Option.some.inj hk).symm
      subst hst
      have t4 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take 4 =
          [imgA0, imgR0, imgF0, imgA1] := rfl
      rw [t4]
      show memorySafeAt s4 imgR1
      exact eSafe4
  · have h5 : ([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).length = 5 := rfl
    have hlen : (([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take k).length ≤ k := by
      simp only [List.length_take, h5]
      omega
    have hnone : (([imgA0, imgR0, imgF0, imgA1, imgR1] : List Step).take k)[k]? = none :=
      List.getElem?_eq_none_iff.mpr hlen
    rw [hnone] at hk
    cases hk

/-- The model exhibits the error too: a read through the freed generation `0` violates
    `MemorySafe` — only the checker excludes it. -/
theorem slotVeraltet_nichtTrivial :
    ∃ (init : State) (steps : Run), ¬ MemorySafe init steps := by
  refine ⟨s3, [imgR0], fun h => ?_⟩
  have h0 := h 0 _ rfl
  simp only [imgR0, memorySafeAt, Usable] at h0
  obtain ⟨hmem, cell, hcell, hlive, hgen⟩ := h0
  have hfr : s3.cells demoObj = some demoCellF := hc3
  have hceq : cell = demoCellF := Option.some.inj (hcell.symm.trans hfr)
  subst hceq
  cases hlive

end Gabbro.Core.Ast.Semantik
