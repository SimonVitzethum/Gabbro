module

public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Ref.Satisfiable.Secret
import Mathlib.Tactic.IntervalCases

/-
  Crash images can be kept with a recovery invariant that is not trivial: a context allocates a cell,
  writes `5` into it, persists the cell, and the machine crashes; the program declares that after a crash the
  word holds `5`. Every durable contents the crash may fall back to, in every order of the run's unordered
  steps, satisfies it, and so does every contents a cache may have written back.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A public write of `5`. -/
def crashEv : Event :=
  { ctx := 0, kind := .write, loc := 1, order := .na, value := 5, rf := none, width := 1, ty := 0 }

/-- Allocate a cell, write `5`, persist the cell, crash. -/
def crashRun : Run :=
  [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .access 0 secretCap crashEv none 0, .persist 0 secretCap, .crash]

/-- After a crash the word `1` holds `5`. -/
def crashDecl : Decl := { trivialDecl with recover := fun img => img 1 == 5 }

theorem crashRun_memorySafe : MemorySafe (State.empty fun _ => 0) crashRun := by
  have hres : ∀ snap : Snap, .restore snap ∉ crashRun := fun snap hmem => by
    simp only [crashRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hmem
  unfold MemorySafe crashRun
  exact allSteps_step ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), by omega, by show (1 : Nat) + 1 ≤ 2 ^ 64; omega, fun off ty w _ hl => ⟨secretLayout_pos off ty w hl, secretLayout_fits off ty w hl⟩, fun _ _ hd => (by first | cases hd | (rw [durRegion_after _ _ hres] at hd; cases hd))⟩
    (allSteps_step ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl,
      rfl, fun _ => rfl, Nat.le_refl 1, ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩
    (allSteps_step ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
    (allSteps_step True.intro (allSteps_done _))))

theorem crashRun_crypto : CryptoHygienic (State.empty fun _ => 0) crashRun := by
  unfold CryptoHygienic crashRun
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact allSteps_step True.intro (allSteps_step (fun _ h => by cases h; exact fun hk => by cases hk)
      (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))
  · intro i j _ _ dest _ _ ev _ _ hi
    have hlt : i < 4 := (List.getElem?_eq_some_iff.mp hi).1
    interval_cases i <;> cases hi
  · intro i j _ _ dest _ a b _ _ hi
    have hlt : i < 4 := (List.getElem?_eq_some_iff.mp hi).1
    interval_cases i <;> cases hi
  · intro i j _ _ dest _ via hi
    have hlt : i < 4 := (List.getElem?_eq_some_iff.mp hi).1
    interval_cases i <;> cases hi

theorem crashRun_faithful : Faithful (State.empty fun _ => 0) crashRun := by
  unfold Faithful crashRun
  exact allSteps_step True.intro (allSteps_step ⟨rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ => rfl⟩
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))

theorem crashRun_typed : TypedRun (State.empty fun _ => 0) crashRun :=
  typedRun_of_memorySafe crashRun_memorySafe (by intro snap hmem; simp only [crashRun, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, reduceCtorEq] at hmem)

theorem crashRun_reads : ReadsFromRealRun (State.empty fun _ => 0) crashRun := by
  unfold ReadsFromRealRun crashRun
  exact allSteps_step True.intro (allSteps_step (fun _ h => by cases h)
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))

/-- The contents the crash falls back to, with every value a cache may have written back, hold `5`. -/
theorem crashRun_consistent : CrashConsistent crashDecl (State.empty fun _ => 0) crashRun true := by
  unfold CrashConsistent crashRun
  refine allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step (fun img h => ?_) (allSteps_done _))))
  show (img 1 == 5) = true
  rcases h 1 with h1 | h1
  · rw [h1]
    rfl
  · cases h1

/-- Every durable contents the crash may fall back to holds `5`: the write is persisted after it in program
    order, so the allocation's zero can no longer be the last durable value. -/
theorem crashRun_images : CrashImages crashDecl (State.empty fun _ => 0) crashRun true := by
  intro k hk img himg
  have hctx : ∀ r ∈ crashRun, r.ctx = 0 := oneCtx_of_all rfl
  have hk3 : k = 3 := by
    rcases k with _ | _ | _ | _ | k
    all_goals first | rfl | (rcases hk with hk | hk <;> cases hk)
  subst hk3
  have h5 : img 1 = 5 := by
    rcases himg 1 with ⟨u, r, hu, _, hv, hlt, _, hno⟩ | ⟨_, hno⟩ | ⟨p, hp, hpk, hcrash, -, hnoup, -⟩
    · rcases u with _ | _ | _ | u
      · exfalso
        exact hno 1 ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩ (stepHb_of_oneCtx hctx (by omega) rfl rfl rfl rfl) (by omega)
          ⟨2, ⟨_, rfl, _, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩, stepHb_of_oneCtx hctx (by omega) rfl rfl rfl rfl,
            by omega, fun _ _ h1 h2 => by omega⟩
      · cases hu
        exact hv.symm
      · cases hu
        exact False.elim hv
      · omega
    · exfalso
      exact hno 0 ⟨_, rfl, Or.inr ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _⟩⟩ (by omega)
        ⟨2, ⟨_, rfl, _, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩, stepHb_of_oneCtx hctx (by omega) rfl rfl rfl rfl,
          by omega, fun k hk h1 h2 => by interval_cases k <;> (rcases hk with hk | hk <;> cases hk)⟩
    · exfalso
      rcases p with _ | _ | _ | _ | p
      · obtain ⟨r, hr, hpw⟩ := hp
        cases hr
        cases hpw
      · obtain ⟨r, hr, hpw⟩ := hp
        cases hr
        cases hpw
      · exact hnoup 1 ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩ (stepHb_of_oneCtx hctx (by omega) rfl rfl rfl rfl)
      · obtain ⟨r, hr, hpw⟩ := hp
        cases hr
        cases hpw
      · omega
  show (img 1 == 5) = true
  rw [h5]
  rfl

/-- The crash run keeps every guarantee of A. -/
theorem crashRun_erfuellbar : ABundle crashDecl { hwZero with persistAtomic8 := true } (State.empty fun _ => 0) crashRun := by
  have hctx : ∀ r ∈ crashRun, r.ctx = 0 := oneCtx_of_all rfl
  refine ⟨⟨crashRun_memorySafe, ?_, ?_, ?_, crashRun_crypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl),
      budgetsMet_none, ⟨?_, requiredOrdered_of_all rfl⟩, crashRun_consistent, crashRun_images, ?_,
      boundsMet_of_total (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by cases h) rfl
        (fun snap hmem => by
          simp only [crashRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hmem),
        fun _ => crashRun_faithful, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      crashRun_typed, ?_, ?_, ?_, ?_, crashRun_reads⟩, ?_, protocolsKept_none, ?_⟩
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first | exact True.intro | exact releasesDeclared_of_quiet rfl | exact fun _ => rfl

/-- A proper tear exists: 256 takes its first byte from 0 and its second from 258. -/
theorem tornOf_erfuellbar : ∃ v, TornOf (fun a => a = 0 ∨ a = 258) v ∧ v ≠ 0 ∧ v ≠ 258 := by
  refine ⟨256, fun i => ?_, by omega, by omega⟩
  rcases i with _ | _ | i
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨258, Or.inr rfl, rfl⟩
  · exact ⟨0, Or.inl rfl, by
      rw [Nat.div_eq_of_lt (lt_self_pow₀ (by omega) (by omega)), Nat.zero_div]⟩

/-- Without word atomicity a crash may leave a torn word: from the durable contents `0` and the
    dirty write `258` at word `1`, the crash image `256` at word `1` is torn, so a recovery
    invariant over whole words (`img 1 = 5`) is refutable at `atomic = false`. -/
theorem not_crashConsistent_torn :
    ¬ CrashConsistent crashDecl { (State.empty fun _ => 0) with dirty := [(1, 258)] } [.crash] false := by
  intro h
  have himg := h 0 _ rfl (fun l => if l = 1 then 256 else 0) (fun l => ?_)
  · change (false = true) at himg
    cases himg
  · intro i
    by_cases hl : l = 1
    · subst hl
      dsimp only []
      rw [if_pos rfl]
      rcases i with _ | _ | i
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨258, Or.inr (List.Mem.head _), rfl⟩
      · exact ⟨0, Or.inl rfl, by
          rw [Nat.div_eq_of_lt (lt_self_pow₀ (by omega) (by omega)), Nat.zero_div]⟩
    · dsimp only []
      rw [if_neg hl]
      exact ⟨0, Or.inl rfl, rfl⟩

end Gabbro.Core.Ref
