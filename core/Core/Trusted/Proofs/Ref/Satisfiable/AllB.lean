module

public import Core.Trusted.Proofs.Ref.Satisfiable.Lock
public import Core.Trusted.Proofs.Ref.Satisfiable.Crash
public import Core.Trusted.Proofs.Ref.Satisfiable.Cells
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Ref.Satisfiable.AllA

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
  refine ⟨⟨?_, ?_, clockRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none, ⟨?_, clockRun_requiredOrdered⟩, ?_,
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
  refine ⟨⟨?_, ?_, resetRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none, ⟨?_, resetRun_requiredOrdered⟩, ?_,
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
  refine ⟨⟨?_, ?_, freshRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none, ⟨?_, freshRun_requiredOrdered⟩, ?_,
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
          | (intro _ _ _ _ h; cases h)
          | (intro _ _ h; cases h)
          | (intro _ h; cases h)
          | (intro h; cases h)
          | omega)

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
  refine ⟨⟨?_, ?_, warmRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none, ⟨?_, warmRun_requiredOrdered⟩, ?_,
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

/-- A glitch followed by an access through a handle naming no live cell is not memory-safe: the
    reference state does not change at the glitch, and the empty start has no cell. -/
theorem not_memorySafe_glitchAccess {dom : Ctx → Domain} {c pc r v : Nat} {cap via : Cap}
    {ev : Event} :
    ¬ MemorySafe (State.empty dom dR) [.glitch c pc r v cap, .access c via ev none 0] := by
  intro h
  have h1 := h 1 _ rfl
  simp only [memorySafeAt] at h1
  exact h1.2.2.elim (fun cl hcl => by
    have hcell' : (none : Option Cell) = some cl := hcl.1
    cases hcell')

/-- A partial reset followed by an access through a pre-reset handle is not memory-safe: the
    reset forgets every handle of the reset context. -/
theorem not_memorySafe_resetAccess {dom : Ctx → Domain} {via : Cap} {ev : Event} :
    ¬ MemorySafe (State.empty dom dR) [.resetDev 0, .access 0 via ev none 0] := by
  intro h
  have h1 := h 1 _ rfl
  obtain ⟨hu, -⟩ := h1
  obtain ⟨hheld, -⟩ := hu
  change via ∈ ([] : List Cap) at hheld
  simp only [List.not_mem_nil] at hheld

/-- A queued device write drained after a warm restart is not memory-safe: the restart drops
    every handle (`held := fun _ => []`) but keeps the queued write, so the drain's handle is
    unusable. -/
theorem not_memorySafe_warmDrain {dom : Ctx → Domain} {via : Cap} {ev : Event} :
    ¬ MemorySafe (State.empty dom dR) [.devWrite 0 via ev, .crashWarm, .drainDev ev.loc] := by
  intro h
  have h2 := h 2 _ rfl
  obtain ⟨_, via', _, _, _, hu, -⟩ := h2
  obtain ⟨hheld, -⟩ := hu
  change via' ∈ ([] : List Cap) at hheld
  simp only [List.not_mem_nil] at hheld

/-- An unzeroed fresh allocation, a read, and a send at the top label into channel `0` is not
    downward-flow free: the send step's label is top, and top does not flow to `0`. -/
theorem not_noDownFlow_freshSend {dom : Ctx → Domain} {via : Cap} {ev : Event} :
    ¬ NoDownFlow (State.empty dom dR)
      [.allocFresh 0 0 1 0 .data 0 0 (fun _ => none) false 0 (fun _ => 0),
       .access 0 via ev none 0,
       .send 0 ⟨0, 1 <<< 64, 0⟩ 0 false none] := by
  intro h
  have h2 := h 2 _ rfl
  change (1 <<< 64) &&& 0 = 1 <<< 64 at h2
  have hz : (1 <<< 64) &&& 0 = 0 := rfl
  rw [hz] at h2
  change (0 : Nat) = 2 ^ 64 at h2
  omega

/-- The landed-drain run: an allocation, a device write through its handle, and a landed drain
    of that write. -/
def drainToRun : Run :=
  [.alloc 0 0 1 0 .data 0 0 secretLayout false 0,
   .devWrite 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩,
   .drainDevTo 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩ 0]

theorem drainToRun_requiredOrdered : RequiredOrdered drainToRun := by
  intro i c p hi
  have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
  interval_cases i <;> cases hi

theorem drainToRun_leakFree : LeakFree (State.empty fun _ => 0) drainToRun := by
  unfold LeakFree drainToRun
  exact allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _)))

theorem drainToRun_memorySafe : MemorySafe (State.empty fun _ => 0) drainToRun := by
  have hres : ∀ snap : Snap, .restore snap ∉ drainToRun := fun snap hmem => by
    simp only [drainToRun, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      reduceCtorEq] at hmem
  unfold MemorySafe drainToRun
  exact allSteps_step ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), by omega,
      by show (0 : Nat) + 1 ≤ 2 ^ 64; omega,
      fun off ty w _ hl => ⟨secretLayout_pos off ty w hl, secretLayout_fits off ty w hl⟩,
      fun _ _ hd => (by first | cases hd | (rw [durRegion_after _ _ hres] at hd; cases hd))⟩
    (allSteps_step ⟨rfl, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (0 : Nat) < 2 ^ 64; omega,
      _, rfl, Nat.le_refl _, Nat.lt_succ_self _, rfl, rfl, rfl, Nat.le_refl 1,
      fun vp ps sz hm => by cases hm⟩
    (allSteps_step ⟨List.Mem.head _, by show (0 : Nat) < 2 ^ 64; omega,
      ⟨List.Mem.head _, _, rfl, rfl, rfl⟩, rfl, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, rfl, rfl,
      Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
    (allSteps_done _)))

theorem drainToRun_faithful : Faithful (State.empty fun _ => 0) drainToRun := by
  unfold Faithful drainToRun
  exact allSteps_step True.intro (allSteps_step ⟨rfl, rfl⟩
    (allSteps_step True.intro (allSteps_done _)))

theorem drainToRun_raceFree : RaceFree (State.empty fun _ => 0) drainToRun := by
  have h : ∀ r ∈ drainToRun, r.ctx = 0 := oneCtx_of_all rfl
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
      ⟨l13, cw13, vw13, ew13, c13, e13, hi13, hj13, _, _, _, _, hn1, hn2⟩ |
      ⟨c14, v14, ev14, a14, d14, cw14, vw14, ew14, val14, hi14, hj14, _, _, hn1, hn2⟩ |
      ⟨cw15, vw15, ew15, val15, c15, v15, ev15, a15, d15, hi15, hj15, _, _, hn1, hn2⟩ |
      ⟨cw16, vw16, ew16, val16, c16, e16, hi16, hj16, _, _, _, hn1, hn2⟩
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
    · have hi3 : i < 3 := (List.getElem?_eq_some_iff.mp hi10).1
      interval_cases i <;> simp only [drainToRun, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hi10
    · have hj3 : j < 3 := (List.getElem?_eq_some_iff.mp hj11).1
      interval_cases j <;> simp only [drainToRun, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hj11
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hi12 hj12 rfl rfl)
      · subst heq
        rw [hi12] at hj12
        cases hj12
      · exact hn2 (stepHb_of_oneCtx h hgt hj12 hi12 rfl rfl)
    · have hj3 : j < 3 := (List.getElem?_eq_some_iff.mp hj13).1
      interval_cases j <;> simp only [drainToRun, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hj13
    · have hi4 : i < 3 := (List.getElem?_eq_some_iff.mp hi14).1
      interval_cases i <;> simp only [drainToRun, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hi14
    · have hj5 : j < 3 := (List.getElem?_eq_some_iff.mp hj15).1
      interval_cases j <;> simp only [drainToRun, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hj15
    · have hj6 : j < 3 := (List.getElem?_eq_some_iff.mp hj16).1
      interval_cases j <;> simp only [drainToRun, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hj16
  · rcases some_of_bind_some he with ⟨b, hb⟩
    rw [hb] at he
    exact stepHb_of_oneCtx h hfi hb hi (ofHw_of_capEnded he) rfl
  · rcases some_of_bind_some he with ⟨b, hb⟩
    rw [hb] at he
    exact stepHb_of_oneCtx h hfi hb hi (ofHw_of_capEnded he) rfl


/-- The landed-drain run keeps every guarantee of A. -/
theorem drainToRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) drainToRun := by
  have hctx : ∀ r ∈ drainToRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) drainToRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> cases hi
  refine ⟨⟨drainToRun_memorySafe, ?_, drainToRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_,
      drainToRun_raceFree, budgetsMet_none, ⟨?_, drainToRun_requiredOrdered⟩, ?_,
      crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, fun _ => drainToRun_faithful, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      typedRun_of_memorySafe drainToRun_memorySafe
        (by intro snap hmem; simp only [drainToRun, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false, reduceCtorEq] at hmem), ?_, ?_, ?_, ?_, ?_⟩, ?_, protocolsKept_none, ?_⟩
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
    | (dsimp only [noDownFlowAt]; intro _; show (0 : Nat) &&& _ = 0; exact Nat.zero_and _)

/-- Every kind of step of A except the steps of rows 24–27 and 29 (`hwFlip`, `fork`), each of
    which breaks a guarantee of A by design, is taken in a list of steps that keeps every
    guarantee of A: the guarantees, as predicates on step lists, are consistent with each other
    and leave room for every remaining kind of step. Their refuters are `not_memorySafe_undRead`,
    `not_memorySafe_undWrite`, `not_memorySafe_undReg`, `not_memorySafe_copyOut`,
    `not_memorySafe_physObs` and `not_cryptoHygienic_restore` below. That the
    runs of A of accepted programs keep them is the goal, not this lemma. -/
theorem aBundle_erfuellbar (r : Step)
    (hr0 : ∀ (l : Nat), r ≠ .undRead l) (hr1 : ∀ l v : Nat, r ≠ .undWrite l v)
    (hr2 : ∀ (c pc r' v : Nat) (cap : Cap) (npc : Nat), r ≠ .undReg c pc r' v cap npc)
    (hr3 : ∀ (l : Nat), r ≠ .copyOut l) (hr4 : ∀ (l : Nat), r ≠ .physObs l)
    (hr5 : ∀ snap : Snap, r ≠ .restore snap)
    (hr6 : ∀ (c r' v : Nat), r ≠ .undRegRead c r' v)
    (hr7 : ∀ (virt phys size : Nat), r ≠ .aliasPage virt phys size)
    (hr8 : ∀ (c pc nxt : Nat), r ≠ .physObsCF c pc nxt)
    (hr9 : ∀ (k v : Nat), r ≠ .hwFlip k v) (hr10 : ∀ snap : Snap, r ≠ .fork snap) :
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
  · exact absurd rfl (hr6 _ _ _)
  · exact absurd rfl (hr7 _ _ _)
  · exact absurd rfl (hr8 _ _ _)
  · exact absurd rfl (hr9 _ _)
  · exact absurd rfl (hr10 _)
  · exact covers miscRun_erfuellbar (i := 19) rfl rfl rfl rfl rfl rfl
  · exact covers drainToRun_erfuellbar (i := 2) rfl rfl rfl rfl rfl rfl

end Gabbro.Core.Ref
