module

public import Core.Trusted.Proofs.Memory.Order.Parts
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs
public import Core.Trusted.Proofs.Axiomatic.Extra.ChecksBase

/- Checks of an event list that give the legs of B beyond the nineteen guarantees for the execution read from it: each check is a computation over the list, so a small execution keeps the leg
  by evaluation.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {evs : List Ev} {dom : Ctx → Nat} {outside : Ctx → Bool}

/-- Two asks of one question. -/
def askClash : Ev → Ev → Bool
  | .ask _ q, .ask _ q' => decide (q = q')
  | _, _ => false

theorem askOnce_of (h : noClash askClash evs = true) : AskOnce (Execution.ofList evs dom) := by
  intro j c q hj
  have hz : (Execution.ofList evs dom).askCount j c q = 0 := by
    unfold Execution.askCount
    rw [List.countP_eq_zero]
    intro k hk htrue
    have hklt : k < j := List.mem_range.mp hk
    cases hek : (Execution.ofList evs dom).event k with
    | none => simp only [hek, reduceCtorEq] at htrue
    | some e =>
      cases e with
      | ask c' q' =>
        have hcc : c' = c ∧ q' = q := by
          have h2 := htrue
          simp only [hek, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
          exact h2.1
        obtain ⟨rfl, rfl⟩ := hcc
        have hclash := noClash_spec h hek hj (by omega)
        simp only [askClash, decide_true, Bool.true_eq_false] at hclash
      | _ => simp only [hek, reduceCtorEq] at htrue
  rw [hz]
  exact Nat.zero_le _

/-- Two spawns of one context. -/
def spawnClash : Ev → Ev → Bool
  | .spawn _ c _, .spawn _ c' _ => decide (c = c')
  | _, _ => false

/-- No spawn of context `0`. -/
def noSpawnZero (evs : List Ev) : Bool := evs.all fun e => match e with
  | .spawn _ c _ => !decide (c = 0)
  | _ => true

/-- No forced exit. -/
def noPreemptEv (evs : List Ev) : Bool := evs.all fun e => match e with
  | .preempt .. => false
  | _ => true

/-- The spawns of the list are spawned once per start, context `0` never. -/
theorem spawnOnce_base (h0 : noSpawnZero evs = true) (h : noClash spawnClash evs = true) :
    (∀ i c d, (Execution.ofList evs dom).event i ≠ some (.spawn c 0 d)) ∧
    ∀ i j c₁ c₂ c' d₁ d₂, (Execution.ofList evs dom).event i = some (.spawn c₁ c' d₁) →
      (Execution.ofList evs dom).event j = some (.spawn c₂ c' d₂) → i ≠ j →
      (Execution.ofList evs dom).CrashBetween i j ∨ (Execution.ofList evs dom).CrashBetween j i := by
  refine ⟨fun i c d he => ?_, fun i j c₁ c₂ c' d₁ d₂ hi hj hne => ?_⟩
  · have := List.all_eq_true.mp h0 _ (mem_of_event he)
    simp only [decide_true, Bool.not_true, Bool.false_eq_true] at this
  · have := noClash_spec h hi hj hne
    simp only [spawnClash, decide_true, Bool.true_eq_false] at this

theorem spawnOnce_of {dev : Ctx → Bool} (h0 : noSpawnZero evs = true) (h : noClash spawnClash evs = true)
    (hp : noPreemptEv evs = true) : SpawnsConfined (Execution.ofList evs dom) dev := by
  refine ⟨(spawnOnce_base h0 h).1, (spawnOnce_base h0 h).2, fun j c c' hs shp he => ?_⟩
  have := List.all_eq_true.mp hp _ (mem_of_event he)
  cases this

/-- Every spawn goes into the domain the start map gives the spawned context. -/
def spawnsHome (dom : Ctx → Nat) (evs : List Ev) : Bool := evs.all fun e => match e with
  | .spawn _ c d => decide (d = dom c)
  | _ => true

theorem switchesDeclared_of (h : spawnsHome dom evs = true) :
    (Execution.ofList evs dom).SwitchesDeclared (fun _ _ => true) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ he => by
    have := List.all_eq_true.mp h _ (mem_of_event he)
    simp only [decide_eq_true_eq] at this
    exact this⟩

/-- Two acquisitions of one lock at different ranks. -/
def rankClash : Ev → Ev → Bool
  | .lockAcquire _ l r, .lockAcquire _ l' r' => decide (l = l') && !decide (r = r')
  | _, _ => false

theorem lockRanked_of (h : noClash rankClash evs = true) : LockRanked (Execution.ofList evs dom) := by
  intro i j c c' l r r' hi hj
  by_cases hne : i = j
  · subst hne
    rw [hi] at hj
    cases hj
    rfl
  · have := noClash_spec h hi hj hne
    change (decide (l = l) && !decide (r = r')) = false at this
    rw [decide_eq_true rfl, Bool.true_and] at this
    by_cases hr : r = r'
    · exact hr
    · rw [decide_eq_false hr] at this
      cases this

/-- Every access of the list is a write of a whole word naming no source. -/
def faithfulOk (evs : List Ev) : Bool := evs.all fun e => match e with
  | .access _ ev _ _ => decide (ev.kind = .write ∧ ev.rf = none ∧ ev.part = {} ∧ ev.base = none)
  | _ => true

/-- A list whose accesses are all writes naming no source keeps `FaithfulB` trivially. -/
theorem faithfulB_of (h : faithfulOk evs = true) : FaithfulB (Execution.ofList evs dom) := by
  refine ⟨fun j hh e a d hj hk _ => ?_, fun j hh e a d w hj hw => ?_, partsInLine_whole fun j hh e a d hj => ?_⟩
  · have hmem := List.all_eq_true.mp h _ (mem_of_event hj)
    simp only [faithfulOk] at hmem
    rw [decide_eq_true_eq] at hmem
    rw [hk] at hmem
    cases hmem.1
  · have hmem := List.all_eq_true.mp h _ (mem_of_event hj)
    simp only [faithfulOk] at hmem
    rw [decide_eq_true_eq] at hmem
    rw [hmem.2.1] at hw
    cases hw
  · have hmem := List.all_eq_true.mp h _ (mem_of_event hj)
    simp only [faithfulOk] at hmem
    rw [decide_eq_true_eq] at hmem
    exact hmem.2.2

/-- No join in the list. -/
def noJoinEv (evs : List Ev) : Bool := evs.all fun e => match e with
  | .join .. => false
  | _ => true

/-- A list with no join keeps `JoinEnded` trivially. -/
theorem joinEnded_of (h : noJoinEv evs = true) : JoinEnded (Execution.ofList evs dom) := by
  intro j c c' hj
  have hmem := List.all_eq_true.mp h _ (mem_of_event hj)
  simp only [noJoinEv] at hmem
  cases hmem

/-- No wait or acquisition in the list. -/
def noLockEv (evs : List Ev) : Bool := evs.all fun e => match e with
  | .lockWait .. | .lockAcquire .. => false
  | _ => true

/-- A list with no lock wait or acquisition keeps `LockFifo` trivially. -/
theorem lockFifo_of (h : noLockEv evs = true) : LockFifo (Execution.ofList evs dom) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j c c' l hi
    have hmem := List.all_eq_true.mp h _ (mem_of_event hi)
    simp only [noLockEv] at hmem
    cases hmem
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ h1
    have hmem := List.all_eq_true.mp h _ (mem_of_event h1)
    simp only [noLockEv] at hmem
    cases hmem
  · intro a c l r ha
    have hmem := List.all_eq_true.mp h _ (mem_of_event ha)
    simp only [noLockEv] at hmem
    cases hmem
  · intro w₁ w₂ c l h1
    have hmem := List.all_eq_true.mp h _ (mem_of_event h1)
    simp only [noLockEv] at hmem
    cases hmem

end Gabbro.Core.Axiomatic
