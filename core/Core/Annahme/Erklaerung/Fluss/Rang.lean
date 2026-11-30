/-
  File:      core/Core/Annahme/Erklaerung/Fluss/Rang.lean
  Subject:   A rank/wait refusal carries a concrete cycle of wait edges.

  PERFECT-MODEL §3.2 names a cycle of lock or wait ranks as one of the refusals a checker must
  explain. This module models those ranks as a finite functional wait graph (each waiting node
  has one successor), defines the cycle witness as the walk that closes on itself, and gives a
  decision procedure that is proved sound and complete: `hasCycle ↔ ∃ witness found`. The
  cross-waiting unit of `Annahme` is the concrete instance whose closed waiting set induces such
  a cycle.
-/
module

public import Core.Annahme.Annahme

@[expose] public section

namespace Gabbro.Core.Annahme.Erklaerung.Fluss

open Gabbro.Core.Maschine

/-- A finite wait graph: node `a` waits on `succ a`, and every successor of a node below the
    bound stays below the bound. This is the rank abstraction of a closed waiting set. -/
structure WaitGraph where
  n : Nat
  succ : Nat → Option Nat
  closed : ∀ a, a < n → succ a = none ∨ ∃ b, succ a = some b ∧ b < n

namespace WaitGraph

/-- Iterate the wait successor `k` times; `none` means the chain ends at a node that waits on
    nobody. -/
def iterate : WaitGraph → Nat → Nat → Option Nat
  | g, 0, a => some a
  | g, k + 1, a => match g.succ a with
      | none => none
      | some b => iterate g k b

/-- The concrete walk of `k` wait steps from `a`, recorded as the list of visited nodes. -/
def walk : WaitGraph → Nat → Nat → List Nat
  | g, 0, a => [a]
  | g, k + 1, a => match g.succ a with
      | none => [a]
      | some b => a :: walk g k b

end WaitGraph

/-- A returning wait chain: start below the bound, take a positive number of steps no larger
    than the number of nodes, and come back to the start. A bound of `n` suffices because a
    functional graph on `n` nodes has a simple cycle of length at most `n`. -/
def RankCycleReturn (g : WaitGraph) (a k : Nat) : Prop :=
  a < g.n ∧ 0 < k ∧ k ≤ g.n ∧ WaitGraph.iterate g k a = some a

/-- The Bool form used by the decision procedure; it computes by kernel reduction. -/
def rankCycleReturnBool (g : WaitGraph) (a k : Nat) : Bool :=
  decide (a < g.n) && decide (0 < k) && decide (k ≤ g.n) &&
    (WaitGraph.iterate g k a == some a)

/-- The decision predicate and the statement agree. -/
theorem rankCycleReturnBool_iff (g : WaitGraph) (a k : Nat) :
    rankCycleReturnBool g a k = true ↔ RankCycleReturn g a k := by
  simp only [rankCycleReturnBool, RankCycleReturn, Bool.and_eq_true_iff,
    decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- The witness is the closed walk itself: the checker prints the nodes of the cycle, not just
    the fact that one exists. -/
def ExplainsRankCycle (g : WaitGraph) (w : List Nat) : Prop :=
  ∃ a k, RankCycleReturn g a k ∧ w = WaitGraph.walk g k a

/-- A wait graph has a cycle exactly when one such witness exists. -/
def WaitGraphHasCycle (g : WaitGraph) : Prop := ∃ w, ExplainsRankCycle g w

/-- Every candidate pair (start, positive step count bounded by `n`) in enumeration order. -/
def waitPairs (g : WaitGraph) : List (Nat × Nat) :=
  (List.range g.n).flatMap fun a => (List.range (g.n + 1)).map fun k => (a, k)

/-- Scan the candidates and return the first closed walk. -/
def findCycleIn (g : WaitGraph) : List (Nat × Nat) → Option (List Nat)
  | [] => none
  | (a, k) :: rest =>
      if rankCycleReturnBool g a k then some (WaitGraph.walk g k a) else findCycleIn g rest

/-- The cycle decision procedure over the whole finite graph. -/
def findCycle (g : WaitGraph) : Option (List Nat) := findCycleIn g (waitPairs g)

/-- The scan never invents a cycle: a returned walk comes from a returning candidate. -/
theorem findCycleIn_sound (g : WaitGraph) : ∀ cs : List (Nat × Nat),
    findCycleIn g cs = some w →
      ∃ p ∈ cs, RankCycleReturn g p.1 p.2 ∧ w = WaitGraph.walk g p.2 p.1 := by
  intro cs
  induction cs with
  | nil =>
      intro h
      simp only [findCycleIn] at h
      cases h
  | cons p ps ih =>
      intro h
      by_cases hp : rankCycleReturnBool g p.1 p.2 = true
      · simp only [findCycleIn, hp, if_true] at h
        cases h
        exact ⟨p, List.mem_cons_self, (rankCycleReturnBool_iff g p.1 p.2).mp hp, rfl⟩
      · simp only [findCycleIn, hp, if_false] at h
        rcases ih h with ⟨q, mem, hq, hw⟩
        exact ⟨q, List.mem_cons_of_mem p mem, hq, hw⟩

/-- If a returning candidate is listed, the scan finds a closed walk. -/
theorem findCycleIn_complete (g : WaitGraph) : ∀ cs : List (Nat × Nat),
    (∃ p ∈ cs, RankCycleReturn g p.1 p.2) → ∃ w, findCycleIn g cs = some w := by
  intro cs
  induction cs with
  | nil =>
      intro h
      rcases h with ⟨p, hmem, _⟩
      simp only [List.not_mem_nil] at hmem
  | cons p ps ih =>
      intro h
      by_cases hp : rankCycleReturnBool g p.1 p.2 = true
      · exact ⟨WaitGraph.walk g p.2 p.1, by simp only [findCycleIn, hp, if_true]⟩
      · simp only [findCycleIn, hp, if_false]
        apply ih
        rcases h with ⟨q, hmem, hq⟩
        have hqb : rankCycleReturnBool g q.1 q.2 = true :=
          (rankCycleReturnBool_iff g q.1 q.2).mpr hq
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact (hp hqb).elim
        · exact ⟨q, hmem, hq⟩

/-- Soundness of the packaged cycle search. -/
theorem findCycle_sound (g : WaitGraph) {w : List Nat} :
    findCycle g = some w → ExplainsRankCycle g w := by
  intro h
  rcases findCycleIn_sound g (waitPairs g) h with ⟨p, _, hr, hw⟩
  exact ⟨p.1, p.2, hr, hw⟩

/-- Completeness of the packaged cycle search. -/
theorem findCycle_complete (g : WaitGraph) :
    WaitGraphHasCycle g → ∃ w, findCycle g = some w := by
  intro h
  rcases h with ⟨w, a, k, hr, hw⟩
  have hp : (a, k) ∈ waitPairs g := by
    simp only [waitPairs, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨a, hr.1, k, ?_, rfl⟩
    exact Nat.lt_succ_of_le hr.2.2.1
  rcases findCycleIn_complete g (waitPairs g) ⟨(a, k), hp, hr⟩ with ⟨w', hfind⟩
  exact ⟨w', hfind⟩

/-- A cycle refusal is explained exactly when the graph has a cycle: the checker prints a closed
    walk, and every closed walk it prints is genuine. -/
def RankCycleExplainsAussage : Prop :=
  ∀ (g : WaitGraph), (∃ w, findCycle g = some w ∧ ExplainsRankCycle g w) ↔ WaitGraphHasCycle g

theorem explains_rank_cycle : RankCycleExplainsAussage := by
  intro g
  constructor
  · rintro ⟨w, _, hex⟩
    exact ⟨w, hex⟩
  · intro h
    rcases findCycle_complete g h with ⟨w, hw⟩
    exact ⟨w, hw, findCycle_sound g hw⟩

/-- The wait graph of the cross-waiting instance: context 0 waits on the lock held by context 1
    and context 1 waits on the lock held by context 0. -/
def kreuzWaitGraph : WaitGraph where
  n := 2
  succ := fun a => if a = 0 then some 1 else if a = 1 then some 0 else none
  closed := by
    intro a ha
    by_cases h0 : a = 0
    · subst a
      exact Or.inr ⟨1, rfl, by decide⟩
    · have h1 : a = 1 := by omega
      subst a
      exact Or.inr ⟨0, rfl, by decide⟩

/-- The rejected premise bundle is not vacuous: the cross-waiting unit has a closed waiting set,
    and the induced finite wait graph has a cycle the procedure prints. -/
def RankCycleErfuellbarAussage : Prop :=
  ∃ (E : Einheit Bool Unit Unit Unit Unit Unit Unit Unit Unit)
    (s : Zustand Bool Unit Unit Unit Unit Unit) (C : Kontext → Prop),
    GeschlossenWartend E s C ∧
      ∃ w, findCycle kreuzWaitGraph = some w ∧ ExplainsRankCycle kreuzWaitGraph w

theorem rankCycle_erfuellbar : RankCycleErfuellbarAussage := by
  rcases geschlossen_erfuellbar with ⟨E, s, C, hC⟩
  refine ⟨E, s, C, hC, ?_⟩
  have hcyc : WaitGraphHasCycle kreuzWaitGraph := by
    refine ⟨[0, 1, 0], 0, 2, ?_, rfl⟩
    exact (rankCycleReturnBool_iff kreuzWaitGraph 0 2).mp rfl
  rcases findCycle_complete kreuzWaitGraph hcyc with ⟨w, hw⟩
  exact ⟨w, hw, findCycle_sound kreuzWaitGraph hw⟩

/-- The accepted side of the rank abstraction is inhabited: a functional graph with no cycle. -/
def RankCycleAcceptedErfuellbarAussage : Prop :=
  ∃ (g : WaitGraph), findCycle g = none ∧ ¬ WaitGraphHasCycle g

theorem rankCycle_accepted_erfuellbar : RankCycleAcceptedErfuellbarAussage := by
  let g : WaitGraph :=
    { n := 2
      succ := fun a => if a = 0 then some 1 else none
      closed := by
        intro a ha
        by_cases h0 : a = 0
        · subst a
          exact Or.inr ⟨1, rfl, by decide⟩
        · have h1 : a = 1 := by omega
          subst a
          exact Or.inl rfl }
  refine ⟨g, ?_, ?_⟩
  · rfl
  · intro hcyc
    rcases hcyc with ⟨_, a, k, hr, _⟩
    have hale : a < 2 := by simpa only [g] using hr.1
    have hkle : k ≤ 2 := by simpa only [g] using hr.2.2.1
    have ha : a = 0 ∨ a = 1 := by omega
    have hkpos : 0 < k := hr.2.1
    have hk : k = 1 ∨ k = 2 := by omega
    have iter10 : WaitGraph.iterate g 1 0 = some 1 := by rfl
    have iter20 : WaitGraph.iterate g 2 0 = none := by rfl
    have iter11 : WaitGraph.iterate g 1 1 = none := by rfl
    have iter21 : WaitGraph.iterate g 2 1 = none := by rfl
    rcases ha with rfl | rfl
    · rcases hk with rfl | rfl
      · have heq := hr.2.2.2
        rw [iter10] at heq
        cases heq
      · have heq := hr.2.2.2
        rw [iter20] at heq
        cases heq
    · rcases hk with rfl | rfl
      · have heq := hr.2.2.2
        rw [iter11] at heq
        cases heq
      · have heq := hr.2.2.2
        rw [iter21] at heq
        cases heq

end Gabbro.Core.Annahme.Erklaerung.Fluss
