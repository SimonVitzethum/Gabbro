module

public import Core.Trusted.Proofs.Ref.Satisfiable.Lock
public import Core.Trusted.Proofs.Ref.Satisfiable.Crash
public import Core.Trusted.Proofs.Ref.Satisfiable.Cells
import Mathlib.Tactic.IntervalCases

/-
  The guarantees of A leave room for every kind of step except the six steps of rows 24–27,
  each of which breaks a guarantee of A by design (`memorySafeAt` is `False` for
  `undRead`/`undWrite`/`undReg`/`copyOut`/`physObs`, `cryptoHygienicAt` is `False` for
  `restore`): questions, answers and effects resting on them,
  marks and clauses, fences, clock readings, waits, timing steps, spawns, joins and faults of memory and of
  registers are taken
  in a run that keeps every guarantee; together with the runs of locks, secrets, crashes, keys and cells,
  every kind of step except those six occurs in a run that keeps the whole bundle the goal states of a run of A.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A public answer to the question `1`. -/
def miscMsg : Msg := { qid := 1, label := 0, payload := 4 }

/-- A question asked and answered, a send resting on the answer, a point marked and required, a clause, a
    fence, a clock reading, a wait for a lock, timing steps, a spawn, a forced exit by the spawner ending
    the spawned context and a join of it, a fault of memory, a write-back of the cache, a fault of a
    register and an allocation no base admits. -/
def miscRun : Run :=
  [.ask 0 1, .recv 0 miscMsg, .send 0 miscMsg 0 false (some miscMsg), .mark 0 1, .require 0 1, .clause 0 true,
   .fence 0 .sc, .clockRead 0 0, .lockWait 0 1, .touch 0 0 0, .spec 0 0 0 0 0 [] 5, .noise 0 0, .spawn 0 1 0,
   .preempt 0 1, .join 0 1, .fault 9 0, .writeBack 1, .glitch 0 0 0 0 { loc := 0, gen := 0, write := false },
   .allocFail 0 1 0 .data 0 0 (fun _ => none) false]

/-- The one requirement of the run follows its mark in program order. -/
theorem miscRun_requiredOrdered : RequiredOrdered miscRun := by
  intro i c p hi
  rcases i with _ | _ | _ | _ | _ | i
  · cases hi
  · cases hi
  · cases hi
  · cases hi
  · cases hi
    exact ⟨3, 0, rfl, StepHb.po (by omega) rfl rfl rfl rfl rfl, fun k h1 h2 => absurd h2 (by omega)⟩
  · have hm : Step.require c p ∈ miscRun.drop 5 :=
      List.mem_of_getElem? (by rw [List.getElem?_drop, show 5 + i = i + 1 + 1 + 1 + 1 + 1 by omega]; exact hi)
    have := List.all_eq_true.mp (show (miscRun.drop 5).all (fun st => !st.isRequire) = true from rfl) _ hm
    cases this

theorem miscRun_leakFree : LeakFree (State.empty fun _ => 0) miscRun := by
  unfold LeakFree miscRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro
    | (simp only [leakFreeAt]
       refine ⟨?_, ?_⟩
       · intro l r hl
         cases hl
       · intro l
         rfl)

/-- The run of the other kinds of step keeps every guarantee of A. -/
theorem miscRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) miscRun := by
  have hctx : ∀ r ∈ miscRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) miscRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 19 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [miscRun] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 19 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [miscRun] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 19 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [miscRun] at hi <;> cases hi
  refine ⟨⟨?_, ?_, miscRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx, budgetsMet_none, ⟨?_, miscRun_requiredOrdered⟩, ?_,
      crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, protocolsKept_none, ?_⟩
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first
    | exact True.intro
    | rfl
    | exact ⟨rfl, List.Mem.head _⟩
    | exact List.Mem.head _
    | exact Or.inr rfl
    | exact Nat.zero_le _
    | (intro _ h; cases h; done)
    | (intro h; cases h; done)

/-- A device write at word `0` with value `0` under no handle, its drain and a flush of the
    translation cache at word `0`, generation `0`. -/
def devRun : Run :=
  [.devWrite 0 noCap ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩, .drainDev 0, .flushDev 0 0 0]

/-- The device run contains no requirement. -/
theorem devRun_requiredOrdered : RequiredOrdered devRun := by
  intro i c p hi
  rcases i with _ | _ | _ | _ | i <;> simp only [devRun] at hi <;> cases hi

/-- The device run is leak-free from the empty start. -/
theorem devRun_leakFree : LeakFree (State.empty fun _ => 0) devRun := by
  unfold LeakFree devRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro
    | (simp only [leakFreeAt]
       refine ⟨?_, ?_⟩
       · intro l r hl
         cases hl
       · intro l
         rfl)

/-- The device steps keep every guarantee of A: the queued write is no access, the drain reads
    the queued word it drains, and the flush only drops a cache entry. -/
theorem devRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) devRun := by
  have hctx : ∀ r ∈ devRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) devRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [devRun] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [devRun] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [devRun] at hi <;> cases hi
  refine ⟨⟨?_, ?_, devRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx, budgetsMet_none, ⟨?_, devRun_requiredOrdered⟩, ?_,
      crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, protocolsKept_none, ?_⟩
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first
    | exact True.intro
    | rfl
    | exact ⟨rfl, List.Mem.head _⟩
    | exact List.Mem.head _
    | exact Or.inr rfl
    | exact Nat.zero_le _
    | exact ⟨0, _, List.Mem.head _, rfl⟩
    | exact ⟨rfl, rfl⟩
    | (intro _ h; cases h; done)
    | (intro h; cases h; done)

theorem covers {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} {i : Nat} {r r' : Step}
    (h : ABundle decl hw (State.empty dom) run) (hi : run[i]? = some r') (hc : r'.ctorIdx = r.ctorIdx) :
    ∃ decl hw dom run, (∃ r' ∈ run, r'.ctorIdx = r.ctorIdx) ∧ ABundle decl hw (State.empty dom) run :=
  ⟨decl, hw, dom, run, ⟨r', List.mem_of_getElem? hi, hc⟩, h⟩

/-- A run whose only step is an undeclared read is not memory-safe: `memorySafeAt` is
    `False` on that step. -/
theorem not_memorySafe_undRead {dom : Ctx → Domain} {l : Loc} :
    ¬ MemorySafe (State.empty dom dR) [.undRead l] :=
  fun h => (allSteps_at h (show (0 : Nat) < 1 by omega) : False)

/-- A run whose only step is an undeclared write is not memory-safe. -/
theorem not_memorySafe_undWrite {dom : Ctx → Domain} {l : Loc} {v : Nat} :
    ¬ MemorySafe (State.empty dom dR) [.undWrite l v] :=
  fun h => (allSteps_at h (show (0 : Nat) < 1 by omega) : False)

/-- A run whose only step is an undeclared register setting is not memory-safe. -/
theorem not_memorySafe_undReg {dom : Ctx → Domain} :
    ¬ MemorySafe (State.empty dom dR) [.undReg 0 0 0 0 ⟨0, 0, false⟩ 0] :=
  fun h => (allSteps_at h (show (0 : Nat) < 1 by omega) : False)

/-- A run whose only step is a copy out is not memory-safe. -/
theorem not_memorySafe_copyOut {dom : Ctx → Domain} {l : Loc} :
    ¬ MemorySafe (State.empty dom dR) [.copyOut l] :=
  fun h => (allSteps_at h (show (0 : Nat) < 1 by omega) : False)

/-- A run whose only step is a physical observation is not memory-safe. -/
theorem not_memorySafe_physObs {dom : Ctx → Domain} {l : Loc} :
    ¬ MemorySafe (State.empty dom dR) [.physObs l] :=
  fun h => (allSteps_at h (show (0 : Nat) < 1 by omega) : False)

/-- A run whose only step is a restore is not cryptographically hygienic. -/
theorem not_cryptoHygienic_restore {dom : Ctx → Domain} {snap : Snap} :
    ¬ CryptoHygienic (State.empty dom dR) [.restore snap] :=
  fun h => (allSteps_at h.1 (show (0 : Nat) < 1 by omega) : False)

/-- Every kind of step of A except the six steps of rows 24–27, each of which breaks a
    guarantee of A by design, is taken in a list of steps that keeps every guarantee of A: the
    guarantees, as predicates on step lists, are consistent with each other and leave room for
    every remaining kind of step. Their refuters are `not_memorySafe_undRead`,
    `not_memorySafe_undWrite`, `not_memorySafe_undReg`, `not_memorySafe_copyOut`,
    `not_memorySafe_physObs` and `not_cryptoHygienic_restore` below. That the
    runs of A of accepted programs keep them is the goal, not this lemma. -/
theorem aBundle_erfuellbar (r : Step)
    (hr0 : ∀ (l : Nat), r ≠ .undRead l) (hr1 : ∀ l v : Nat, r ≠ .undWrite l v)
    (hr2 : ∀ (c pc r' v : Nat) (cap : Cap) (npc : Nat), r ≠ .undReg c pc r' v cap npc)
    (hr3 : ∀ (l : Nat), r ≠ .copyOut l) (hr4 : ∀ (l : Nat), r ≠ .physObs l)
    (hr5 : ∀ snap : Snap, r ≠ .restore snap) :
    ∃ decl hw dom run, (∃ r' ∈ run, r'.ctorIdx = r.ctorIdx) ∧ ABundle decl hw (State.empty dom) run := by
  cases r
  · exact covers secretRun_erfuellbar (i := 0) rfl rfl
  · exact covers secretRun_erfuellbar (i := 3) rfl rfl
  · exact covers secretRun_erfuellbar (i := 1) rfl rfl
  · exact covers miscRun_erfuellbar (i := 2) rfl rfl
  · exact covers miscRun_erfuellbar (i := 1) rfl rfl
  · exact covers cellRun_erfuellbar (i := 9) rfl rfl
  · exact covers cellRun_erfuellbar (i := 2) rfl rfl
  · exact covers secretRun_erfuellbar (i := 5) rfl rfl
  · exact covers miscRun_erfuellbar (i := 12) rfl rfl
  · exact covers miscRun_erfuellbar (i := 14) rfl rfl
  · exact covers secretRun_erfuellbar (i := 4) rfl rfl
  · exact covers miscRun_erfuellbar (i := 7) rfl rfl
  · exact covers cryptoRun_erfuellbar (i := 2) rfl rfl
  · exact covers cryptoRun_erfuellbar (i := 4) rfl rfl
  · exact covers lockRun_erfuellbar (i := 1) rfl rfl
  · exact covers lockRun_erfuellbar (i := 5) rfl rfl
  · exact covers miscRun_erfuellbar (i := 0) rfl rfl
  · exact covers cryptoRun_erfuellbar (i := 5) rfl rfl
  · exact covers cellRun_erfuellbar (i := 1) rfl rfl
  · exact covers miscRun_erfuellbar (i := 6) rfl rfl
  · exact covers cellRun_erfuellbar (i := 4) rfl rfl
  · exact covers secretRun_erfuellbar (i := 2) rfl rfl
  · exact covers miscRun_erfuellbar (i := 3) rfl rfl
  · exact covers miscRun_erfuellbar (i := 4) rfl rfl
  · exact covers crashRun_erfuellbar (i := 2) rfl rfl
  · exact covers crashRun_erfuellbar (i := 3) rfl rfl
  · exact covers miscRun_erfuellbar (i := 5) rfl rfl
  · exact covers cellRun_erfuellbar (i := 7) rfl rfl
  · exact covers miscRun_erfuellbar (i := 15) rfl rfl
  · exact covers miscRun_erfuellbar (i := 8) rfl rfl
  · exact covers lockRun_erfuellbar (i := 4) rfl rfl
  · exact covers miscRun_erfuellbar (i := 9) rfl rfl
  · exact covers miscRun_erfuellbar (i := 10) rfl rfl
  · exact covers miscRun_erfuellbar (i := 11) rfl rfl
  · exact covers miscRun_erfuellbar (i := 16) rfl rfl
  · exact covers miscRun_erfuellbar (i := 17) rfl rfl
  · exact covers miscRun_erfuellbar (i := 13) rfl rfl
  · exact covers miscRun_erfuellbar (i := 18) rfl rfl
  · exact covers devRun_erfuellbar (i := 0) rfl rfl
  · exact covers devRun_erfuellbar (i := 1) rfl rfl
  · exact covers devRun_erfuellbar (i := 2) rfl rfl
  · exact absurd rfl (hr0 _)
  · exact absurd rfl (hr1 _ _)
  · exact absurd rfl (hr2 _ _ _ _ _ _)
  · exact absurd rfl (hr3 _)
  · exact absurd rfl (hr4 _)
  · exact absurd rfl (hr5 _)

end Gabbro.Core.Ref
