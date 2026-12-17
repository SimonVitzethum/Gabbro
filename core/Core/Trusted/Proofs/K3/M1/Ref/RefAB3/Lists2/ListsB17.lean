module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB16
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on a text that allocates a label-`0` cell with
  `allocS`, reads the clock into register `2` under the taken branch, then
  stores register `2` through the allocated handle (`StoresWithinLabel`,
  index `20`). The clock value carries the top label bit, which the
  allocated cell (label `0`) may not receive.
-/

/-- The body of the stores refuter: allocate 512 words at label `0` into
    register `0` with status register `4`, branch on the status to the
    clock read, read the clock into register `2`, then store register `2`
    through handle register `0`. -/
def rB7S : List Stmt := [.const (.num 3) 512, .allocS (.num 0) (.num 4) (.num 3) 0 0 0 false,
  .branch (.num 4) 4, .jump 6, .clock (.num 2),
  .store (.num 0) (.num 0) (.num 2) .sc 0 1 none, .stop]

/-- The stores refuter text. -/
def rB7 : String := printTextOf [] rB7S

theorem rB7_ne : ([] : List DeclLine).length + rB7S.length ≠ 0 := by
  simp only [rB7S, List.length_cons, List.length_nil]; omega

theorem stmtTextOk_clockB7 : StmtTextOk (.clock (.num 2)) := by
  refine ⟨True.intro, ?_⟩
  intro w hw
  simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact wordOk_clock_word
  · exact wordOk_numWord 2

theorem rB7_textOk : ∀ s ∈ rB7S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_allocS
    · have h4 := List.mem_cons.mp h
      rcases h4 with h | h
      · subst h
        exact stmtTextOk_branch
      · have h5 := List.mem_cons.mp h
        rcases h5 with h | h
        · subst h
          exact stmtTextOk_jump
        · have h6 := List.mem_cons.mp h
          rcases h6 with h | h
          · subst h
            exact stmtTextOk_clockB7
          · have h7 := List.mem_cons.mp h
            rcases h7 with h | h
            · subst h
              exact stmtTextOk_store
            · have h8 := List.mem_singleton.mp h
              subst h8
              exact stmtTextOk_stop

theorem rB7_wellFormed : WellFormedText rB7 :=
  wellFormed_printNil rB7_textOk rB7_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with h | h
      · subst h
        rcases hst with h | ⟨r, h⟩ <;> cases h
      · have h4 := List.mem_cons.mp h
        rcases h4 with h | h
        · subst h
          rcases hst with h | ⟨r, h⟩
          · cases h
          · cases h
            left
            simp only [rB7S, List.length_cons, List.length_nil]
            omega
        · have h5 := List.mem_cons.mp h
          rcases h5 with h | h
          · subst h
            rcases hst with h | ⟨r, h⟩
            · cases h
              left
              simp only [rB7S, List.length_cons, List.length_nil]
              omega
            · cases h
          · have h6 := List.mem_cons.mp h
            rcases h6 with h | h
            · subst h
              rcases hst with h | ⟨r, h⟩ <;> cases h
            · have h7 := List.mem_cons.mp h
              rcases h7 with h | h
              · subst h
                rcases hst with h | ⟨r, h⟩ <;> cases h
              · have h8 := List.mem_singleton.mp h
                subst h8
                rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- Runtime consistency when the only allocation stands at index
    `k0` with positive size inside the address word, every access
    is a write with `rf = none`, and there is no crash, lock wait,
    join or lock acquisition. -/
theorem runtime_alloc_access_b7 {x : Execution} {k0 : Nat} (hx : x.WellFormed)
    (hnoCrash : ∀ {k : Nat}, x.event k = some .crash → False)
    (hnoWait : ∀ {k c l : Nat}, x.event k = some (.lockWait c l) → False)
    (hnoJoin : ∀ {k c c' : Nat}, x.event k = some (.join c c') → False)
    (hnoAcq : ∀ {k c l r : Nat}, x.event k = some (.lockAcquire c l r) → False)
    (halloc : ∀ {k c base size gen owner label purpose du shp : Nat}
      {kind : CellKind} {ly : Nat → Option (Nat × Nat)},
      x.event k = some (.alloc c base size gen owner label kind purpose du ly shp) →
        k = k0 ∧ 0 < size ∧ base + size ≤ 2 ^ 64)
    (hacc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      x.event k = some (.access hh e a d) → e.rf = none ∧ e.kind = .write) :
    Runtime x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b s g o l kd p hc
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact ⟨(halloc ha).2.1, (halloc ha).2.2⟩
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 hc2 hne _ _
      obtain ⟨c, du, ly, _, ha1⟩ := hc1
      obtain ⟨c', du', ly', _, ha2⟩ := hc2
      exact (hne ((halloc ha1).1.trans (halloc ha2).1.symm)).elim
  · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ hne ha hb
    exact hne ((halloc ha).1.trans (halloc hb).1.symm)
  · intro j hh e a d w hj hw
    have hrf := (hacc hj).1
    rw [hrf] at hw
    cases hw
  · intro j hh e a d w hj hw
    have hrf := (hacc hj).1
    rw [hrf] at hw
    cases hw
  · intro i j c c' l r r' hi
    exact (hnoAcq hi).elim
  · intro j hh e a d hj hk _ _ _
    exact (hk (hacc hj).2).elim
  · intro k i hk
    exact (hnoCrash hk).elim
  · intro i j c c' l hi
    exact (hnoWait hi).elim
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ hw1
    exact (hnoWait hw1).elim
  · refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
      fun i j k h1 h2 => Nat.lt_trans h1 h2, ?_,
      fun i j _ _ hb => hx.hbForward i j hb, ?_⟩
    · intro i j _ _ hij
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact Or.inl h
      · exact absurd h hij
      · exact Or.inr h
    · intro j hh e a d w v hj _ hk hw
      have hrf := (hacc hj).1
      rw [hrf] at hw
      cases hw
  · intro j c c' hj
    exact (hnoJoin hj).elim
  · intro a c l r ha
    exact (hnoAcq ha).elim
  · intro w₁ w₂ c l hw1
    exact (hnoWait hw1).elim

/-- The allocation event of the stores refuter: `512` words at base
    `0`, label `0`, generation `0`. -/
def allocEvB7 : Ev := .alloc 0 0 512 0 0 0 .data 0 1 (fun _ => some (0, 1)) 0

/-- The clock event of the stores refuter: value `3`, the three
    ticks before it. -/
def clockEvB7 : Ev := .clockRead 0 3

/-- The store event of the stores refuter: a sequentially consistent
    write of the clock value `3` through the allocated handle at the
    top label, duration `1`, citing no answer. -/
def storeEvB7 : Ev :=
  .access ⟨0, 0, true⟩ ⟨0, .write, 0, .sc, 3, none, 1, 0, 1 <<< 64⟩ none 1

/-- The events of the stores refuter: constant, allocation, branch,
    clock and store, each with tick and touch. -/
def evsClkB7 : List Ev :=
  [tickEvN, touchEvN, allocEvB7, tickEvN, touchEvN, tickEvN, touchEvN, clockEvB7, tickEvN,
    touchEvN, storeEvB7, tickEvN, touchEvN]

/-- The execution of `rB7`. -/
def xClkB7 : Execution := Execution.ofList evsClkB7 (fun _ => 0) none

/-- Every event of the stores list, with its index. -/
theorem evsClkB7_cases {i : Nat} {e : Ev} (h : evsClkB7[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨
    (i = 2 ∧ e = allocEvB7) ∨ (i = 3 ∧ e = tickEvN) ∨
    (i = 4 ∧ e = touchEvN) ∨ (i = 5 ∧ e = tickEvN) ∨
    (i = 6 ∧ e = touchEvN) ∨ (i = 7 ∧ e = clockEvB7) ∨
    (i = 8 ∧ e = tickEvN) ∨ (i = 9 ∧ e = touchEvN) ∨
    (i = 10 ∧ e = storeEvB7) ∨ (i = 11 ∧ e = tickEvN) ∨
    (i = 12 ∧ e = touchEvN) := by
  have hi : i < 13 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsClkB7, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h <;>
    first
      | exact Or.inl ⟨rfl, h.symm⟩
      | exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          Or.inl ⟨rfl, h.symm⟩))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          Or.inl ⟨rfl, h.symm⟩)))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          ⟨rfl, h.symm⟩))))))))))))

/-- The branch at address `2` of the stores text joins at the stop
    address `6`: the taken body runs through the clock and the store
    to the stop, and the fall-through jump goes straight to the stop. -/
theorem rB7_joinAt2 : (elaborateText rB7).joinAt 2 = some 6 := by
  have hi2 : (elaborateText rB7).instr 2 = some (.branch 4 4) := by
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 2)
      (s := .branch (.num 4) 4)
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 2 = 2 from rfl] using h0
  have hi3 : (elaborateText rB7).instr 3 = some (.jump 6) := by
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 3) (s := .jump 6)
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 3 = 3 from rfl] using h0
  have hi4 : (elaborateText rB7).instr 4 = some (.clock 2) := by
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 4) (s := .clock (.num 2))
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 4 = 4 from rfl] using h0
  have hi5 : (elaborateText rB7).instr 5 = some (.store 0 0 2 .sc 0 1 none) := by
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 5)
      (s := .store (.num 0) (.num 0) (.num 2) .sc 0 1 none)
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none,
      show (0 : Nat) + 5 = 5 from rfl] using h0
  have hi6 : (elaborateText rB7).instr 6 = some .stop := by
    have h0 := elaborateText_printTextOf_instr rB7_textOk rB7_ne (i := 6) (s := .stop)
      (by simp only [rB7S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB7, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 6 = 6 from rfl] using h0
  have hr5 : (elaborateText rB7).AllReach 6 5 :=
    Code.AllReach.step (by omega) hi5 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hr4 : (elaborateText rB7).AllReach 6 4 :=
    Code.AllReach.step (by omega) hi4 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr5)
  have hr3 : (elaborateText rB7).AllReach 6 3 :=
    Code.AllReach.step (by omega) hi3 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hchain : ∀ j, (elaborateText rB7).AllReach j 4 →
      j = 4 ∨ j = 5 ∨ j = 6 := by
    intro j hj
    rcases allReach_next hj hi4 (List.mem_singleton_self 5) with h | h
    · exact Or.inl h.symm
    · rcases allReach_next h hi5 (List.mem_singleton_self 6) with h | h
      · exact Or.inr (Or.inl h.symm)
      · cases h with
        | here => exact Or.inr (Or.inr rfl)
        | step _ his hs _ =>
          rw [hi6] at his
          cases his
          exact (hs rfl).elim
  refine code_joinAt_of_isJoin (b := 2) (j := 6) ⟨⟨?_, .branch 4 4, hi2, ?_⟩, ?_⟩
  · omega
  · intro q hq
    simp only [Instr.succs, List.mem_cons, List.mem_singleton] at hq
    rcases hq with rfl | rfl | hq
    · exact hr4
    · exact hr3
    · exact absurd hq List.not_mem_nil
  · intro j' hj'
    obtain ⟨-, i, hi, hall⟩ := hj'
    rw [hi2] at hi
    cases hi
    have h4 := hall 4 List.mem_cons_self
    have h3 := hall 3 (List.mem_cons_of_mem 4 (List.mem_singleton_self 3))
    have hj3 : j' = 3 ∨ j' = 6 := by
      rcases allReach_next h3 hi3 (List.mem_singleton_self 6) with h | h
      · exact Or.inl h.symm
      · cases h with
        | here => exact Or.inr rfl
        | step _ his hs _ =>
          rw [hi6] at his
          cases his
          exact (hs rfl).elim
    rcases hj3 with rfl | rfl
    · have hc := hchain 3 h4
      rcases hc with h | h | h <;> omega
    · exact le_refl 6


end Gabbro.Core.Goal.M1.RefAB3
