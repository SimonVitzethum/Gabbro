module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-
  Independence of guarantee 1 of machine B (`NonVacuous.GuaranteeList`): spatial
  safety. The witness allocates one cell of size 1, protects its handle read-only
  and writes through that handle; every other guarantee holds.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used by the spatial run, of the cell at word `0`. -/
def hS : Handle := ⟨0, 0, true⟩

/-- The handle of the spatial run after it was protected: read-only, at word `0`. -/
def hSread : Handle := ⟨0, 0, false⟩

/-- The write through the protected handle, at word `0` with a slot of width one: the access is typed, but a
    write needs the write right its handle no longer has. -/
def eOut : Event := ⟨0, .write, 0, .na, 0, none, 1, 0, 0⟩

/-- The event list for spatial independence: allocation, protection, write through the protected handle. -/
def evsS : List Ev := [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .protect 0 hS 0, .access hSread eOut none 0]

/-- The run for spatial independence. -/
def xSpatial : Execution := Execution.ofList evsS (fun _ => 0)

/-- Every event of the spatial run is one of its three list entries. -/
theorem xSpatial_cases : ∀ i (e : Ev), xSpatial.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨ (i = 1 ∧ e = .protect 0 hS 0) ∨
      (i = 2 ∧ e = .access hSread eOut none 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .protect 0 hS 0, .access hSread eOut none 0] : List Ev)[i]? = some e := h
  have hlt : i < 3 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inl ⟨rfl, h'.symm⟩)
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inr ⟨rfl, h'.symm⟩)

/-- Membership in the spatial list is one of the three entries. -/
theorem xSpatial_mem_cases : ∀ {e : Ev}, e ∈ evsS →
    e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0 ∨ e = .protect 0 hS 0 ∨ e = .access hSread eOut none 0 := by
  intro e he
  simp only [evsS, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the spatial run lies in its list. -/
theorem xSpatial_mem_of {l : Nat} {e : Ev} (h : xSpatial.event l = some e) : e ∈ evsS :=
  List.mem_of_getElem? h

/-- The spatial run has no synchronisation. -/
theorem xSpatial_noSw : ∀ i j, ¬ Sw xSpatial i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · obtain ⟨hr1, _, _⟩ := hw2
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, he⟩
    · cases heq
    · cases heq
    · cases he
      cases hr1
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals (try rcases hi with hi | hi) <;> have hc := xSpatial_cases _ _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases j _ hj
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases i _ hp.1
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the spatial run goes forward. -/
theorem xSpatial_hb : ∀ a b, Hb xSpatial a b → a < b := ofList_hb_lt xSpatial_noSw

/-- The spatial run is well formed. -/
theorem xSpatial_wf : xSpatial.WellFormed := ofList_wellFormed _ _ xSpatial_noSw

/-- Program order links allocation to the write. -/
theorem xSpatial_po01 : xSpatial.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The spatial run ends no cell. -/
theorem xSpatial_noEnds : ∀ f base gen, ¬ xSpatial.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
    rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h | h <;> cases h

/-- The spatial run loses the protected handle at no event but its protection: a protect of the same cell
    (same base and generation) loses the read-only copy too, and the protection is event `1`. -/
theorem xSpatial_noLoses : ∀ l, l ≠ 1 → ¬ xSpatial.Loses 0 hSread l := by
  intro l hl hL
  simp only [Execution.Loses] at hL
  rcases hL with ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩
  · rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h | h <;> cases h
  · rcases xSpatial_cases l _ heq with ⟨-, h⟩ | ⟨h1, -⟩ | ⟨-, h⟩
    · cases h
    · exact absurd h1 hl
    · cases h
  · rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h | h <;> cases h
  · rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h | h <;> cases h
  · rcases xSpatial_cases l _ heq with ⟨-, he⟩ | ⟨h1, he⟩ | ⟨-, he⟩
    · cases he
    · subst h1
      exact absurd rfl hl
    · cases he
  · rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h | h <;> cases h
  · rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h | h <;> cases h
  · rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h | h <;> cases h
  · rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h | h <;> cases h
  · rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h | h <;> cases h
  · rcases xSpatial_cases l _ heq with ⟨h1, he⟩ | ⟨h1, he⟩ | ⟨h1, he⟩
    · subst h1
      cases he
    · subst h1
      exact absurd rfl hl
    · subst h1
      cases he

/-- The spatial run gives the handle by allocation. -/
theorem xSpatial_gives : xSpatial.Gives 0 hS 0 :=
  Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩

/-- The spatial run holds the handle at its protection. -/
theorem xSpatial_holds : xSpatial.Holds 0 hS 1 :=
  ⟨0, Hb.po xSpatial_po01, xSpatial_gives, fun l h1 h2 => by
    have hlt1 := xSpatial_hb 0 l h1
    have hlt2 := xSpatial_hb l 1 h2
    omega⟩

/-- The spatial run gives the protected handle by its protection. -/
theorem xSpatial_givesRead : xSpatial.Gives 0 hSread 1 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hS, 0, rfl, rfl, rfl, rfl⟩))))

/-- Program order links the protection to the write. -/
theorem xSpatial_po12 : xSpatial.po 1 2 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The spatial run holds the protected handle at the write. -/
theorem xSpatial_holdsRead : xSpatial.Holds 0 hSread 2 :=
  ⟨1, Hb.po xSpatial_po12, xSpatial_givesRead, fun l h1 _ => by
    have hlt1 := xSpatial_hb 1 l h1
    exact xSpatial_noLoses l (by omega)⟩

/-- The spatial run keeps the cell live at the write. -/
theorem xSpatial_live2 : xSpatial.LiveAt 2 0 0 :=
  ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩,
    noCrashBetween_ofList rfl, fun f hf => (xSpatial_noEnds f 0 0 hf).elim⟩

/-- The spatial run keeps the cell live at the write. -/
theorem xSpatial_live : xSpatial.LiveAt 1 0 0 :=
  ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xSpatial_po01, noCrashBetween_ofList rfl,
    fun f hf => (xSpatial_noEnds f 0 0 hf).elim⟩

/-- The spatial run is temporally safe. -/
theorem xSpatial_temporal : Temporal xSpatial := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hi hu
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact (hu : False).elim
    · cases he
      obtain ⟨h1, h2⟩ := hu
      subst h1
      subst h2
      exact Or.inl ⟨xSpatial_holds, xSpatial_live⟩
    · cases he
      have hu' : h = hSread ∧ eOut.ctx = c := hu
      obtain ⟨hHh, hctx⟩ := hu'
      subst hHh
      subst hctx
      exact Or.inl ⟨xSpatial_holdsRead, xSpatial_live2⟩
  · intro i c key dest hev
    rcases xSpatial_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xSpatial_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact (xSpatial_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, ly, _, heq⟩ | ⟨c, dur, ly, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        have hc := xSpatial_cases a _ heq
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · cases heq2
      have hb0 : b = 0 := by
        have hc := xSpatial_cases b _ heq'
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · cases heq2
      exact ha0.trans hb0.symm
  · intro i l w h e hi _
    rcases xSpatial_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases xSpatial_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases xSpatial_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases xSpatial_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The spatial run is disjoint and race free. -/
theorem xSpatial_disjointRace : Disjoint xSpatial ∧ RaceFree xSpatial := by
  have hsize : ∀ a b s g o l k p, xSpatial.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xSpatial_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
    · cases heq2
      exact ⟨by omega, by omega⟩
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
  refine ⟨?_, ?_⟩
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        have hc := xSpatial_cases a _ heq
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · cases heq2
      have hb0 : b = 0 := by
        have hc := xSpatial_cases b _ heq'
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · cases heq2
      exact absurd (ha0.trans hb0.symm) hne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hi1 : i = 2 := by
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨h, _⟩
      · cases heq
      · cases heq
      · exact h
    have hj1 : j = 2 := by
      have hc := xSpatial_cases j _ hj
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨h, _⟩
      · cases heq
      · cases heq
      · exact h
    subst hi1
    subst hj1
    rw [hj] at hi
    simp only [Option.some.injEq, Ev.access.injEq] at hi
    have he12 : e2 = e1 := hi.2.1
    rw [he12] at hctx
    exact (hctx rfl).elim

    · intro i j h e a d l w hh ee _ hdrain _ _ _
      have hc := xSpatial_cases j _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      have hc := xSpatial_cases i _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w hi hj _ _ _
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨h2, heq⟩
      · cases heq
      · cases heq
      · cases heq
        rcases xSpatial_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hi _ _ _ _
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The spatial run has no pending effects, leaks or grants. -/
theorem xSpatial_noEffectLeak : Current xSpatial ∧ NoLeak xSpatial ∧ Confined xSpatial := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
      · rw [Ev.access.injEq] at heq
        cases heq.2.2.1
    · intro i c m ch r a hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xSpatial_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xSpatial_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi hh
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xSpatial_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xSpatial_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xSpatial_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xSpatial_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The spatial run keeps locks, provenance, phases, time, barriers, jumps and flows. -/
theorem xSpatial_controlFlow :
    LockDiscipline xSpatial ∧ AskProvenance xSpatial ∧ ConstTime xSpatial (some 0) ∧ NoDownFlow xSpatial (fun ch => ch) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur _ _ _ _ hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The spatial run keeps hygiene, erasure, take-back order and budgets. -/
theorem xSpatial_rest :
    CryptoHygiene xSpatial ∧ Erasure xSpatial (fun _ => false) ∧ BudgetsMet xSpatial (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      rcases hc with ⟨c, dur, ly, _, heq⟩ | ⟨c, dur, ly, _, _, heq⟩ <;>
        have hcases := xSpatial_cases n _ heq <;>
        rcases hcases with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
      · cases heq2
      · cases heq2
      · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
      · cases heq2
      · cases heq2
    · intro i c key nonce purpose algo d nf hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c a b dur fa fb told hct
      constructor <;> intro n size owner label purpose hc
      · have hc := xSpatial_cases i _ hct
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · have hc := xSpatial_cases i _ hct
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
    · have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
      all_goals
        have hc := xSpatial_cases i _ he
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
      all_goals
        have hc := xSpatial_cases i _ he
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 8
      (by intro e he
          rcases xSpatial_mem_cases he with rfl | rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 8; omega)

/-- The spatial run violates spatial safety: the write goes through a handle without the write right. -/
theorem xSpatial_viol : ¬ Spatial xSpatial := by
  intro h
  obtain ⟨hw, _⟩ := h.1.1 2 hSread eOut none 0 rfl
  have hcontra := hw rfl
  cases hcontra

/-- Spatial safety is independent: the spatial run satisfies every other guarantee. -/
theorem spatial_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 1 → (GuaranteeList xSpatial (fun ch => ch) (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList xSpatial (fun ch => ch) (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[1]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xSpatial.WellFormed; exact xSpatial_wf
    · exact (hne rfl).elim
    · show Temporal xSpatial; exact xSpatial_temporal
    · show Disjoint xSpatial; exact xSpatial_disjointRace.1
    · show RaceFree xSpatial; exact xSpatial_disjointRace.2
    · show Current xSpatial; exact xSpatial_noEffectLeak.1
    · show NoLeak xSpatial; exact xSpatial_noEffectLeak.2.1
    · show Confined xSpatial; exact xSpatial_noEffectLeak.2.2
    · show LockDiscipline xSpatial; exact xSpatial_controlFlow.1
    · show AskProvenance xSpatial; exact xSpatial_controlFlow.2.1
    · show ConstTime xSpatial (some 0); exact xSpatial_controlFlow.2.2.1
    · show NoDownFlow xSpatial (fun ch => ch); exact xSpatial_controlFlow.2.2.2
    · show CryptoHygiene xSpatial; exact xSpatial_rest.1
    · show Erasure xSpatial (fun _ => false); exact xSpatial_rest.2.1
    · show BudgetsMet xSpatial (fun _ => some 8); exact xSpatial_rest.2.2
    · show Required xSpatial; exact required_ofList _ _ rfl
    · show CrashConsistent xSpatial (fun _ => true) true; exact crash_ofList _ _ rfl
    · show LockExclusive xSpatial; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xSpatial; exact readsFromReal_ofList _ _ rfl
  · show ¬ Spatial xSpatial; exact xSpatial_viol

theorem spatial_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 1 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
    ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[1]! :=
  ⟨xSpatial, some 0, fun _ => some 8, fun _ => true, fun _ => false, spatial_independent_core⟩

end Gabbro.Core.Axiomatic
