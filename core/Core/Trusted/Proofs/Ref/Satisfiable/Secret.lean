module

public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Ref.Satisfiable.Base
import Mathlib.Tactic.IntervalCases

/-
  Secrets, erasure and the end of a context can be kept together: a context allocates a secret cell, writes
  secret data into it, erases it, leaves its domain, frees the cell and ends; the run keeps every guarantee
  of A, so the erasure of every secret write before a change of domain and the end of a context only after
  the end of its cells can be met.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The handle of the secret cell. -/
def secretCap : Cap := { loc := 1, gen := 0, write := true }

/-- One word of type `0`. -/
def secretLayout : Nat → Option (Nat × Nat) := fun off => if off < 1 then some (0, 1) else none

/-- A write of secret data of label `1` into the secret cell. -/
def secretEv : Event :=
  { ctx := 0, kind := .write, loc := 1, order := .na, value := 5, rf := none, width := 1, ty := 0, label := 1 }

/-- Allocate a secret cell, write a secret, erase it, free the cell, leave the domain, end. -/
def secretRun : Run :=
  [.alloc 0 1 1 1 .data 0 0 secretLayout false 0, .access 0 secretCap secretEv none 0, .erase 0 secretCap,
   .free 0 secretCap 0 0, .switchDomain 0 1 0, .endCtx 0 0]

theorem secretLayout_fits : ∀ off ty w, secretLayout off = some (ty, w) → off + w ≤ 1 := by
  intro off ty w hl
  simp only [secretLayout] at hl
  split at hl
  · cases hl
    omega
  · cases hl

theorem secretLayout_pos : ∀ off ty w, secretLayout off = some (ty, w) → 0 < w := by
  intro off ty w hl
  simp only [secretLayout] at hl
  split at hl
  · cases hl
    omega
  · cases hl

theorem secretRun_memorySafe : MemorySafe (State.empty fun _ => 0) secretRun := by
  have hres : ∀ snap : Snap, .restore snap ∉ secretRun := fun snap hmem => by
    simp only [secretRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hmem
  unfold MemorySafe secretRun
  exact allSteps_step ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), by omega,
    by show (1 : Nat) + 1 ≤ 2 ^ 64; omega, fun off ty w _ hl => ⟨secretLayout_pos off ty w hl, secretLayout_fits off ty w hl⟩,
    fun _ _ hd => (by first | cases hd | (rw [durRegion_after _ _ hres] at hd; cases hd))⟩
    (allSteps_step ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl,
      rfl, fun _ => rfl, Nat.le_refl 1, ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩
    (allSteps_step ⟨.inl ⟨List.Mem.head _, _, rfl, rfl, rfl⟩, rfl⟩
    (allSteps_step (Or.inl ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, Or.inl rfl⟩)
    (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_done _))))))

theorem secretRun_noDownFlow {chan : Nat → Nat} : NoDownFlow chan (State.empty fun _ => 0) secretRun := by
  unfold NoDownFlow secretRun
  exact allSteps_step True.intro (allSteps_step (fun _ => rfl) (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))))

theorem secretRun_stores : StoresWithinLabelRun (State.empty fun _ => 0) secretRun := by
  unfold StoresWithinLabelRun secretRun
  exact allSteps_step True.intro (allSteps_step (fun _ => rfl) (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))))

theorem secretRun_crypto : CryptoHygienic (State.empty fun _ => 0) secretRun := by
  unfold CryptoHygienic secretRun
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact allSteps_step True.intro (allSteps_step (fun _ h => by cases h; exact fun hk => by cases hk)
      (allSteps_step True.intro (allSteps_step True.intro
      (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))))
  · intro i j _ _ dest _ _ ev _ _ hi
    have hlt : i < 6 := (List.getElem?_eq_some_iff.mp hi).1
    interval_cases i <;> cases hi
  · intro i j _ _ dest _ a b _ _ hi
    have hlt : i < 6 := (List.getElem?_eq_some_iff.mp hi).1
    interval_cases i <;> cases hi
  · intro i j _ _ dest _ via hi
    have hlt : i < 6 := (List.getElem?_eq_some_iff.mp hi).1
    interval_cases i <;> cases hi

theorem secretRun_erasure : Erasure trivialDecl.outside (State.empty fun _ => 0) secretRun := by
  have hw0 : (Step.apply (Step.apply (Step.apply (State.empty fun _ => 0)
      (.alloc 0 1 1 1 .data 0 0 secretLayout false 0))
      (.access 0 secretCap secretEv none 0)) (.erase 0 secretCap)).written = [] := rfl
  have hs0 : (Step.apply (Step.apply (Step.apply (State.empty fun _ => 0)
      (.alloc 0 1 1 1 .data 0 0 secretLayout false 0))
      (.access 0 secretCap secretEv none 0)) (.erase 0 secretCap)).secretWrites = [] := rfl
  unfold Erasure secretRun
  exact allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step ⟨(by intro _ _ _ _ _ _ hw; rw [hw0] at hw; cases hw),
      (by intro _ hw; rw [hs0] at hw; cases hw)⟩
    (allSteps_step ⟨fun _ _ _ _ _ _ _ _ _ _ hw => (by cases hw), fun _ hw _ => by cases hw⟩
    (allSteps_step True.intro (allSteps_done _))))))

theorem secretRun_leakFree : LeakFree (State.empty fun _ => 0) secretRun := by
  refine leakFree_of_all ?_
  unfold secretRun
  refine allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step ?_ (allSteps_step ?_ (allSteps_done _))))))
  · simp only [leakFreeAtAll, leakFreeAt]
    refine ⟨?_, ?_, ?_⟩
    · intro cap hc
      simp only [Step.apply, State.empty, upd, decide_true, ↓reduceIte, List.mem_filter,
        List.mem_singleton] at hc
      obtain ⟨h1, h2⟩ := hc
      exact ((decide_eq_true_eq.mp h2) h1).elim
    · intro l r hl
      cases hl
    · intro l
      rfl
  · simp only [leakFreeAtAll, leakFreeAt]
    refine ⟨?_, ?_, ?_⟩
    · intro cap hc
      simp only [Step.apply, State.empty, upd, decide_true, ↓reduceIte, List.not_mem_nil] at hc
    · intro l r hl
      cases hl
    · intro l
      rfl

theorem secretRun_faithful : Faithful (State.empty fun _ => 0) secretRun := by
  unfold Faithful secretRun
  exact allSteps_step True.intro (allSteps_step ⟨rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ => rfl⟩
    (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))))

theorem secretRun_typed : TypedRun (State.empty fun _ => 0) secretRun :=
  typedRun_of_memorySafe secretRun_memorySafe (by intro snap hmem; simp only [secretRun, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, reduceCtorEq] at hmem)

theorem secretRun_reads : ReadsFromRealRun (State.empty fun _ => 0) secretRun := by
  unfold ReadsFromRealRun secretRun
  exact allSteps_step True.intro (allSteps_step (fun _ h => by cases h)
    (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))))

/-- The secret run keeps every guarantee of A. -/
theorem secretRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) secretRun := by
  have hctx : ∀ r ∈ secretRun, r.ctx = 0 := oneCtx_of_all rfl
  refine ⟨⟨secretRun_memorySafe, ?_, secretRun_leakFree, secretRun_noDownFlow, secretRun_crypto, secretRun_erasure,
      ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none, ⟨?_, requiredOrdered_of_all rfl⟩, ?_, crashImages_of_noCrash (noCrash_of_all rfl),
      ?_, boundsMet_trivial, fun _ => secretRun_faithful, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      secretRun_typed, ?_, ?_, secretRun_stores, ?_, secretRun_reads⟩, ?_, protocolsKept_none, ?_⟩
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first | exact True.intro | exact releasesDeclared_of_quiet rfl

/-- The handle of the cell of the total-layout run. -/
def totalCap : Cap := { loc := 10, gen := 0, write := true }

/-- The write of the second word of the total-layout run. -/
def totalEv : Event :=
  { ctx := 0, kind := .write, loc := 11, order := .na, value := 7, rf := none, width := 1, ty := 0, label := 0 }

/-- A cell of two words under the total layout, written at offset one word. -/
def totalRun : Run :=
  [.alloc 0 10 2 0 .data 0 0 (fun _ => some (0, 1)) false 0, .access 0 totalCap totalEv none 0]

/-- Satisfiable: a two-word cell under the total layout, written at offset one, is memory-safe on A. -/
theorem totalLayoutRun_memorySafe_erfuellbar :
    MemorySafe (State.empty fun _ => 0) totalRun ∧ totalEv.loc = 11 ∧ totalEv.width = 1 ∧ totalEv.ty = 0 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold MemorySafe totalRun
  exact allSteps_step ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), by omega,
      by show (10 : Nat) + 2 ≤ 2 ^ 64; omega,
      (by intro off ty w hoff hl; simp only [Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨-, hw⟩ := hl; omega),
      fun _ _ hd => (by cases hd)⟩
    (allSteps_step ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (11 : Nat) < 2 ^ 64; omega, _, rfl, by show (10 : Nat) ≤ 11; omega,
      by show (11 : Nat) < 10 + 2; omega, fun _ => rfl,
      rfl, fun _ => rfl, by show (11 - 10 + 1 : Nat) ≤ 2; omega,
      ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩ (allSteps_done _))

end Gabbro.Core.Ref
