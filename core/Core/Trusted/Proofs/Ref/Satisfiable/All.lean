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
   .preempt 0 1 0, .join 0 1, .fault 9 0, .writeBack 1, .glitch 0 0 0 0 { loc := 0, gen := 0, write := false },
   .allocFail 0 1 0 .data 0 0 (fun _ => none) false 0 0]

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
  refine ⟨⟨?_, ?_, miscRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl), budgetsMet_none, ⟨?_, miscRun_requiredOrdered⟩, ?_,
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

/-- An allocation of the word-`0` cell, a device write at word `0` with value `0` through its
    handle, its drain and a flush of the translation cache at word `0`, generation `0`. -/
def devRun : Run :=
  [.alloc 0 0 1 0 .data 0 0 secretLayout false 0,
    .devWrite 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩, .drainDev 0, .flushDev 0 0 0]

/-- The device run contains no requirement. -/
theorem devRun_requiredOrdered : RequiredOrdered devRun := by
  intro i c p hi
  rcases i with _ | _ | _ | _ | _ | i <;> simp only [devRun] at hi <;> cases hi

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

/-- The device run is race-free: every race pattern needs an access, an erasure, a wrap, a comparison or a
    cryptographic step, none of which the run has (its drain is the completion of its own queued write). -/
theorem devRun_raceFree : RaceFree (State.empty fun _ => 0) devRun := by
  have h : ∀ r ∈ devRun, r.ctx = 0 := oneCtx_of_all rfl
  refine ⟨fun i j hr => ?_, fun i f c' cap e shp hi _ he _ _ hfi => ?_, fun i c' d' z cz e shp hi hz hzi _ =>
    stepHb_of_oneCtx h hzi hz hi rfl rfl, fun w z c' v ev a d cz e hw _ hz hwz _ _ _ =>
    stepHb_of_oneCtx h hwz hw hz rfl rfl, fun i f c' d' cap e shp hi _ he _ _ hfi => ?_⟩
  · rcases hr with ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hi, hj, hc, _, hn1, hn2⟩ |
      ⟨u, e, hu, he, _, _, hij, hn⟩ | ⟨c', key, dest, e, hi', he, _, hij, hn⟩ |
      ⟨c', v, ev, a, d, c'', e, hi4, hj, _, _, hn1, hn2⟩ |
      ⟨ri, l, c2, v2, e2, a2, d2, hri, htouch, hj5, _, _, hn1, hn2⟩ |
      ⟨ri, rj, l, hri, hrj, hw6, ht6, hne6, hn1, hn2⟩ |
      ⟨c', a, b, d, e, hi7, he, _, hij, hn⟩ |
      ⟨c', key, n, p, al, d, e, hi8, he, _, hij, hn⟩ |
      ⟨ri9, l9, c9, e9, hri9, ht9, hj9, _, _, hn1, hn2⟩ |
      ⟨c10, v10, ev10, a10, d10, l10, cw10, vw10, ew10, hi10, hj10, _, _, _, _, hn1, hn2⟩ |
      ⟨l11, cw11, vw11, ew11, c11, v11, ev11, a11, d11, hi11, hj11, _, _, _, _, hn1, hn2⟩ |
      ⟨c12, v12, ev12, c12', e12, hi12, hj12, _, _, hn1, hn2⟩ |
      ⟨l13, cw13, vw13, ew13, c13, e13, hi13, hj13, _, _, _, _, hn1, hn2⟩
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hi hj rfl rfl)
      · subst heq
        rw [hi] at hj
        cases hj
        exact hc.2.1 rfl
      · exact hn2 (stepHb_of_oneCtx h hgt hj hi rfl rfl)
    · rcases some_of_bind_some hu with ⟨a, ha⟩
      rcases some_of_bind_some he with ⟨b, hb⟩
      rw [ha] at hu
      rw [hb] at he
      exact hn (stepHb_of_oneCtx h hij ha hb (ofHw_of_capUsed hu) (ofHw_of_capEnded he))
    · rcases some_of_bind_some he with ⟨b, hb⟩
      rw [hb] at he
      exact hn (stepHb_of_oneCtx h hij hi' hb rfl (ofHw_of_capEnded he))
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hi4 hj rfl rfl)
      · subst heq
        rw [hi4] at hj
        cases hj
      · exact hn2 (stepHb_of_oneCtx h hgt hj hi4 rfl rfl)
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hri hj5 (ofHw_of_touchStep htouch) rfl)
      · subst heq
        rw [hri] at hj5
        cases hj5
        rcases htouch with ht | ht <;> cases ht
      · exact hn2 (stepHb_of_oneCtx h hgt hj5 hri rfl (ofHw_of_touchStep htouch))
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hri hrj (ofHw_of_touchStep (Or.inr hw6)) (ofHw_of_touchStep ht6))
      · exact absurd heq hne6
      · exact hn2 (stepHb_of_oneCtx h hgt hrj hri (ofHw_of_touchStep ht6) (ofHw_of_touchStep (Or.inr hw6)))
    · rcases some_of_bind_some he with ⟨b', hb'⟩
      rw [hb'] at he
      exact hn (stepHb_of_oneCtx h hij hi7 hb' rfl (ofHw_of_capEnded he))
    · rcases some_of_bind_some he with ⟨b', hb'⟩
      rw [hb'] at he
      exact hn (stepHb_of_oneCtx h hij hi8 hb' rfl (ofHw_of_capEnded he))
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hri9 hj9 (ofHw_of_touchStep ht9) rfl)
      · subst heq
        rw [hri9] at hj9
        cases hj9
        rcases ht9 with ht | ht <;> cases ht
      · exact hn2 (stepHb_of_oneCtx h hgt hj9 hri9 rfl (ofHw_of_touchStep ht9))
    · have hi3 : i < 4 := (List.getElem?_eq_some_iff.mp hi10).1
      interval_cases i <;> simp only [devRun, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hi10
    · have hj3 : j < 4 := (List.getElem?_eq_some_iff.mp hj11).1
      interval_cases j <;> simp only [devRun, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hj11
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hi12 hj12 rfl rfl)
      · subst heq
        rw [hi12] at hj12
        cases hj12
      · exact hn2 (stepHb_of_oneCtx h hgt hj12 hi12 rfl rfl)
    · have hj3 : j < 4 := (List.getElem?_eq_some_iff.mp hj13).1
      interval_cases j <;> simp only [devRun, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hj13
  · rcases some_of_bind_some he with ⟨b, hb⟩
    rw [hb] at he
    exact stepHb_of_oneCtx h hfi hb hi (ofHw_of_capEnded he) rfl
  · rcases some_of_bind_some he with ⟨b, hb⟩
    rw [hb] at he
    exact stepHb_of_oneCtx h hfi hb hi (ofHw_of_capEnded he) rfl

/-- The device run is memory-safe: the allocation creates the cell the device write and its drain use. -/
theorem devRun_memorySafe : MemorySafe (State.empty fun _ => 0) devRun := by
  unfold MemorySafe devRun
  refine allSteps_step ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), by omega,
    by omega, fun off ty w _ hl => ⟨secretLayout_pos off ty w hl, secretLayout_fits off ty w hl⟩,
    fun _ _ hd => (by cases hd)⟩ ?_
  refine allSteps_step ⟨rfl, ⟨List.Mem.head _, ⟨_, rfl, rfl, rfl⟩⟩,
    by show (0 : Nat) < 2 ^ 64; omega,
    ⟨_, rfl, by exact Nat.le_refl _, by show (0 : Nat) < 0 + 1; omega, rfl, rfl, rfl,
      by show (0 : Nat) - 0 + 1 ≤ 1; omega⟩⟩ ?_
  refine allSteps_step ⟨0, ⟨0, 0, true⟩, _, rfl, rfl, ⟨List.Mem.head _, ⟨_, rfl, rfl, rfl⟩⟩, rfl,
    ⟨_, rfl, by exact Nat.le_refl _, by show (0 : Nat) < 0 + 1; omega, rfl, rfl,
      by show (0 : Nat) - 0 + 1 ≤ 1; omega⟩⟩ ?_
  exact allSteps_step True.intro (allSteps_done _)

/-- The device run stores nothing above its cell's label (label `0` throughout). -/
theorem devRun_noDownFlow : NoDownFlow (State.empty fun _ => 0) devRun := by
  unfold NoDownFlow devRun
  refine allSteps_step True.intro (allSteps_step (fun _ => rfl)
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))

/-- Every access of the device run is typed: the device write hits the slot its cell declares. -/
theorem devRun_typed : TypedRun (State.empty fun _ => 0) devRun := by
  unfold TypedRun devRun
  refine allSteps_step True.intro (allSteps_step ⟨_, rfl, by exact Nat.le_refl _, rfl, fun _ => rfl,
    by show (0 : Nat) < 1; omega, by show (0 : Nat) - 0 + 1 ≤ 1; omega⟩
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))

/-- The device write stores data within its cell's label. -/
theorem devRun_storesLabel : StoresWithinLabelRun (State.empty fun _ => 0) devRun := by
  unfold StoresWithinLabelRun devRun
  refine allSteps_step True.intro (allSteps_step (fun _ => rfl)
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))

/-- The device steps keep every guarantee of A: the queued write is no access, the drain reads
    the queued word it drains, and the flush only drops a cache entry. -/
theorem devRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) devRun := by
  have hctx : ∀ r ∈ devRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) devRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 4 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [devRun] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 4 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [devRun] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 4 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [devRun] at hi <;> cases hi
  refine ⟨⟨devRun_memorySafe, ?_, devRun_leakFree, devRun_noDownFlow, hcrypto, ?_, ?_, ?_, ?_, ?_, devRun_raceFree, budgetsMet_none, ⟨?_, devRun_requiredOrdered⟩, ?_,
      crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      devRun_typed, ?_, ?_, devRun_storesLabel, ?_, ?_⟩, ?_, protocolsKept_none, ?_⟩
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
    (h : ABundle decl hw (State.empty dom) run) (hi : run[i]? = some r') (hc : r'.ctorIdx = r.ctorIdx)
    (h0 : hw.noUndeclaredAccess = true) (h1 : hw.residentPrivate = true)
    (h2 : hw.noPhysicalObservation = true) (h3 : hw.noRestore = true) :
    ∃ decl hw dom run, (∃ r' ∈ run, r'.ctorIdx = r.ctorIdx) ∧ ABundle decl hw (State.empty dom) run ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true :=
  ⟨decl, hw, dom, run, ⟨r', List.mem_of_getElem? hi, hc⟩, h, h0, h1, h2, h3⟩

def clockRun : Run := [.clockJump 0 0]

theorem clockRun_requiredOrdered : RequiredOrdered clockRun := by
  intro i c p hi
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
  interval_cases i <;> cases hi

theorem clockRun_leakFree : LeakFree (State.empty fun _ => 0) clockRun := by
  unfold LeakFree clockRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro
    | (simp only [leakFreeAt]
       refine ⟨?_, ?_⟩
       · intro l r hl
         cases hl
       · intro l
         rfl)

theorem clockRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) clockRun := by
  have hctx : ∀ r ∈ clockRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) clockRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
  refine ⟨⟨?_, ?_, clockRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl), budgetsMet_none, ⟨?_, clockRun_requiredOrdered⟩, ?_,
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

def resetRun : Run := [.resetDev 0]

theorem resetRun_requiredOrdered : RequiredOrdered resetRun := by
  intro i c p hi
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
  interval_cases i <;> cases hi

theorem resetRun_leakFree : LeakFree (State.empty fun _ => 0) resetRun := by
  unfold LeakFree resetRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro
    | (simp only [leakFreeAt]
       refine ⟨?_, ?_⟩
       · intro l r hl
         cases hl
       · intro l
         rfl)

theorem resetRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) resetRun := by
  have hctx : ∀ r ∈ resetRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) resetRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
  refine ⟨⟨?_, ?_, resetRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl), budgetsMet_none, ⟨?_, resetRun_requiredOrdered⟩, ?_,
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
    | (intro _ _ _ h; cases h)

def freshRun : Run := [.allocFresh 0 0 1 0 .data 0 0 (fun _ => none) false 0 (fun _ => 0)]

theorem freshRun_requiredOrdered : RequiredOrdered freshRun := by
  intro i c p hi
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
  interval_cases i <;> cases hi

theorem freshRun_leakFree : LeakFree (State.empty fun _ => 0) freshRun := by
  unfold LeakFree freshRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro
    | (simp only [leakFreeAt]
       refine ⟨?_, ?_⟩
       · intro l r hl
         cases hl
       · intro l
         rfl)

theorem freshRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) freshRun := by
  have hctx : ∀ r ∈ freshRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) freshRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
  refine ⟨⟨?_, ?_, freshRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl), budgetsMet_none, ⟨?_, freshRun_requiredOrdered⟩, ?_,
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
    | (intro _ _ _ _ h; exact Option.noConfusion h)
    | (intro h; exact Option.noConfusion h)
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | (intro _ _ h; cases h)
          | (intro _ h; cases h)
          | (intro h; cases h)
          | omega
          | (intro _ _ h; cases h)
          | (intro _ _ _ _ h; cases h)
          | (intro _ _ h; cases h))

def warmRun : Run := [.crashWarm]

theorem warmRun_requiredOrdered : RequiredOrdered warmRun := by
  intro i c p hi
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
  interval_cases i <;> cases hi

theorem warmRun_leakFree : LeakFree (State.empty fun _ => 0) warmRun := by
  unfold LeakFree warmRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro
    | (simp only [leakFreeAt]
       refine ⟨?_, ?_⟩
       · intro l r hl
         cases hl
       · intro l
         rfl)

theorem warmRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) warmRun := by
  have hctx : ∀ r ∈ warmRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) warmRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
  have warmRun_images : CrashImages trivialDecl (State.empty fun _ => 0) warmRun false := by
    intro k _ img _
    rfl
  refine ⟨⟨?_, ?_, warmRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl), budgetsMet_none, ⟨?_, warmRun_requiredOrdered⟩, ?_,
      warmRun_images, ?_, boundsMet_trivial, ?_, ?_⟩,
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
    | (intro img _; rfl)
    | (intro _ h; cases h; done)
    | (intro h; cases h; done)
    | (intro _ _ _ h; cases h)

/-- A run whose only step is an undeclared read is not memory-safe: `memorySafeAt` is
    `False` on that step. -/
theorem not_memorySafe_undRead {dom : Ctx → Domain} {l : Loc} :
    ¬ MemorySafe (State.empty dom dR) [.undRead l] :=
  fun h => (h 0 _ rfl : False)

/-- A run whose only step is an undeclared write is not memory-safe. -/
theorem not_memorySafe_undWrite {dom : Ctx → Domain} {l : Loc} {v : Nat} :
    ¬ MemorySafe (State.empty dom dR) [.undWrite l v] :=
  fun h => (h 0 _ rfl : False)

/-- A run whose only step is an undeclared register setting is not memory-safe. -/
theorem not_memorySafe_undReg {dom : Ctx → Domain} :
    ¬ MemorySafe (State.empty dom dR) [.undReg 0 0 0 0 ⟨0, 0, false⟩ 0] :=
  fun h => (h 0 _ rfl : False)

/-- A run whose only step is a copy out is not memory-safe. -/
theorem not_memorySafe_copyOut {dom : Ctx → Domain} {l : Loc} :
    ¬ MemorySafe (State.empty dom dR) [.copyOut l] :=
  fun h => (h 0 _ rfl : False)

/-- A run whose only step is a physical observation is not memory-safe. -/
theorem not_memorySafe_physObs {dom : Ctx → Domain} {l : Loc} :
    ¬ MemorySafe (State.empty dom dR) [.physObs l] :=
  fun h => (h 0 _ rfl : False)

/-- A run whose only step is a restore is not cryptographically hygienic. -/
theorem not_cryptoHygienic_restore {dom : Ctx → Domain} {snap : Snap} :
    ¬ CryptoHygienic (State.empty dom dR) [.restore snap] :=
  fun h => (h.1 0 _ rfl : False)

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
    ∃ decl hw dom run, (∃ r' ∈ run, r'.ctorIdx = r.ctorIdx) ∧ ABundle decl hw (State.empty dom) run ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true := by
  cases r
  · exact covers secretRun_erfuellbar (i := 0) rfl rfl rfl rfl rfl rfl
  · exact covers secretRun_erfuellbar (i := 3) rfl rfl rfl rfl rfl rfl
  · exact covers secretRun_erfuellbar (i := 1) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 2) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 1) rfl rfl rfl rfl rfl rfl
  · exact covers cellRun_erfuellbar (i := 9) rfl rfl rfl rfl rfl rfl
  · exact covers cellRun_erfuellbar (i := 2) rfl rfl rfl rfl rfl rfl
  · exact covers secretRun_erfuellbar (i := 5) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 12) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 14) rfl rfl rfl rfl rfl rfl
  · exact covers secretRun_erfuellbar (i := 4) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 7) rfl rfl rfl rfl rfl rfl
  · exact covers cryptoRun_erfuellbar (i := 2) rfl rfl rfl rfl rfl rfl
  · exact covers cryptoRun_erfuellbar (i := 4) rfl rfl rfl rfl rfl rfl
  · exact covers lockRun_erfuellbar (i := 1) rfl rfl rfl rfl rfl rfl
  · exact covers lockRun_erfuellbar (i := 5) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 0) rfl rfl rfl rfl rfl rfl
  · exact covers cryptoRun_erfuellbar (i := 5) rfl rfl rfl rfl rfl rfl
  · exact covers cellRun_erfuellbar (i := 1) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 6) rfl rfl rfl rfl rfl rfl
  · exact covers cellRun_erfuellbar (i := 4) rfl rfl rfl rfl rfl rfl
  · exact covers secretRun_erfuellbar (i := 2) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 3) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 4) rfl rfl rfl rfl rfl rfl
  · exact covers crashRun_erfuellbar (i := 2) rfl rfl rfl rfl rfl rfl
  · exact covers crashRun_erfuellbar (i := 3) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 5) rfl rfl rfl rfl rfl rfl
  · exact covers cellRun_erfuellbar (i := 7) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 15) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 8) rfl rfl rfl rfl rfl rfl
  · exact covers lockRun_erfuellbar (i := 4) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 9) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 10) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 11) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 16) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 17) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 13) rfl rfl rfl rfl rfl rfl
  · exact covers miscRun_erfuellbar (i := 18) rfl rfl rfl rfl rfl rfl
  · exact covers devRun_erfuellbar (i := 1) rfl rfl rfl rfl rfl rfl
  · exact covers devRun_erfuellbar (i := 2) rfl rfl rfl rfl rfl rfl
  · exact covers devRun_erfuellbar (i := 3) rfl rfl rfl rfl rfl rfl
  · exact absurd rfl (hr0 _)
  · exact absurd rfl (hr1 _ _)
  · exact absurd rfl (hr2 _ _ _ _ _ _)
  · exact absurd rfl (hr3 _)
  · exact absurd rfl (hr4 _)
  · exact absurd rfl (hr5 _)
  · exact covers clockRun_erfuellbar (i := 0) rfl rfl rfl rfl rfl rfl
  · exact covers resetRun_erfuellbar (i := 0) rfl rfl rfl rfl rfl rfl
  · exact covers freshRun_erfuellbar (i := 0) rfl rfl rfl rfl rfl rfl
  · exact covers warmRun_erfuellbar (i := 0) rfl rfl rfl rfl rfl rfl

end Gabbro.Core.Ref
