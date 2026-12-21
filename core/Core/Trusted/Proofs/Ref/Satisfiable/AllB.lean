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

/-- The empty run keeps every guarantee (vacuous prefix of the order-bound refuters). -/
theorem memorySafe_nil {dom : Ctx → Domain} {dur : Option (Nat × Nat)} :
    MemorySafe (State.empty dom dur) [] := by
  intro k st hk
  cases k <;> cases hk

/-- Order-bound form of `not_memorySafe_glitchAccess`: the run split at the glitch, the prefix
    (empty) still memory-safe, the whole run not. -/
theorem glitchAccess_refuter {dom : Ctx → Domain} {c pc r v : Nat} {cap via : Cap}
    {ev : Event} :
    ∃ pre post : Run,
      [.glitch c pc r v cap, .access c via ev none 0] = pre ++ [.glitch c pc r v cap] ++ post ∧
      MemorySafe (State.empty dom dR) pre ∧
      ¬ MemorySafe (State.empty dom dR) (pre ++ [.glitch c pc r v cap] ++ post) :=
  ⟨[], [.access c via ev none 0], rfl, memorySafe_nil, not_memorySafe_glitchAccess⟩

/-- Order-bound form of `not_memorySafe_resetAccess`. -/
theorem resetAccess_refuter {dom : Ctx → Domain} {via : Cap} {ev : Event} :
    ∃ pre post : Run,
      [.resetDev 0, .access 0 via ev none 0] = pre ++ [.resetDev 0] ++ post ∧
      MemorySafe (State.empty dom dR) pre ∧
      ¬ MemorySafe (State.empty dom dR) (pre ++ [.resetDev 0] ++ post) :=
  ⟨[], [.access 0 via ev none 0], rfl, memorySafe_nil, not_memorySafe_resetAccess⟩

/-- Order-bound form of `not_noDownFlow_freshSend` (split at the fresh allocation). -/
theorem freshSend_refuter {dom : Ctx → Domain} {via : Cap} {ev : Event} :
    ∃ pre post : Run,
      [.allocFresh 0 0 1 0 .data 0 0 (fun _ => none) false 0 (fun _ => 0),
       .access 0 via ev none 0,
       .send 0 ⟨0, 1 <<< 64, 0⟩ 0 false none] =
        pre ++ [.allocFresh 0 0 1 0 .data 0 0 (fun _ => none) false 0 (fun _ => 0)] ++ post ∧
      NoDownFlow (State.empty dom dR) pre ∧
      ¬ NoDownFlow (State.empty dom dR)
        (pre ++ [.allocFresh 0 0 1 0 .data 0 0 (fun _ => none) false 0 (fun _ => 0)] ++ post) := by
  refine ⟨[], [.access 0 via ev none 0, .send 0 ⟨0, 1 <<< 64, 0⟩ 0 false none], rfl, ?_,
    not_noDownFlow_freshSend⟩
  intro k st hk
  cases k <;> cases hk

/-- The cell the warm prefix's allocation creates at `0`. -/
def warmCell (dom : Ctx → Domain) : Cell where
  size := 1
  owner := dom 0
  gen := 0
  label := 0
  kind := .data
  purpose := 0
  state := .live
  layout := fun _ => some (0, 1)
  exec := false

/-- The warm prefix is memory-safe: an allocation of one word at `0`, then a device write of
    that word through the allocated handle. -/
theorem memorySafe_allocDevWrite {dom : Ctx → Domain} :
    MemorySafe (State.empty dom none)
      [.alloc 0 0 1 0 .data 0 0 (fun _ => some (0, 1)) false 0,
       .devWrite 0 ⟨0, 0, true⟩
         { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
           ty := 0 }] := by
  intro k st hk
  have hk2 : k < 2 := (List.getElem?_eq_some_iff.mp hk).1
  interval_cases k
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    refine ⟨?_, ?_, ?_, by omega, by omega, ?_, ?_⟩
    · intro b cell hb
      cases hb
    · intro cell hcell
      cases hcell
    · intro hcon
      cases hcon
    · intro off ty w hoff hlay
      simp only [Option.some.injEq, Prod.mk.injEq] at hlay
      obtain ⟨rfl, rfl⟩ := hlay
      omega
    · intro b n hd
      cases hd
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    refine ⟨rfl, ⟨?_, ⟨warmCell dom, rfl, rfl,
      rfl⟩⟩, by change (0 : Nat) < 2 ^ 64; omega,
      ⟨warmCell dom, rfl, Nat.le_refl _,
        Nat.zero_lt_one, rfl, rfl, rfl, Nat.le_refl _⟩⟩
    exact List.mem_cons_self

/-- The full warm run (allocation, queued device write, warm restart, drain) is not
    memory-safe at the drain. -/
theorem not_memorySafe_warmDrain2 {dom : Ctx → Domain} :
    ¬ MemorySafe (State.empty dom none)
      [.alloc 0 0 1 0 .data 0 0 (fun _ => some (0, 1)) false 0,
       .devWrite 0 ⟨0, 0, true⟩
         { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
           ty := 0 },
       .crashWarm, .drainDev 0] := by
  intro h
  have h3 := h 3 _ rfl
  obtain ⟨_, via', _, _, _, hu, -⟩ := h3
  obtain ⟨hheld, -⟩ := hu
  change via' ∈ ([] : List Cap) at hheld
  simp only [List.not_mem_nil] at hheld

/-- Order-bound warm refuter: split at the warm restart, the allocation-plus-queued-write
    prefix still memory-safe, the whole run not (at the drain after it). -/
theorem warmDrain_refuter {dom : Ctx → Domain} :
    ∃ pre post : Run,
      [.alloc 0 0 1 0 .data 0 0 (fun _ => some (0, 1)) false 0,
       .devWrite 0 ⟨0, 0, true⟩
         { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
           ty := 0 },
       .crashWarm, .drainDev 0] = pre ++ [.crashWarm] ++ post ∧
      MemorySafe (State.empty dom none) pre ∧
      ¬ MemorySafe (State.empty dom none) (pre ++ [.crashWarm] ++ post) :=
  ⟨[.alloc 0 0 1 0 .data 0 0 (fun _ => some (0, 1)) false 0,
    .devWrite 0 ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 }],
   [.drainDev 0], rfl, memorySafe_allocDevWrite, not_memorySafe_warmDrain2⟩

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
