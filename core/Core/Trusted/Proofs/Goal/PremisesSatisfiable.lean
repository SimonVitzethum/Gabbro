module

public import Core.Trusted.Proofs.Goal.OccurrenceSatisfiable
public import Core.Trusted.Proofs.Platform.Hardware
import Mathlib.Tactic.IntervalCases

/- Satisfiability, at the measure of `Goal.OccurrenceSatisfiable`, of the premise bundles
   the R13 repairs add to `CodeModel.NonVacuous`: the accepted clock-read occurrences on A
   and B (a `clockRead` in a guarantee-keeping A run, resp. a consistent B execution,
   observing the timeline sum up to that step), the crypto acceptance bundle (a keyed
   operation in code under hardware satisfying every row a crypto text selects), the
   portability witness (two hardware choices agreeing on every pinned field, differing in
   `dur` at the instruction a reachable step executes there, whose emitted tick carries the
   first choice's duration) and the joint A-to-B coupling witness (the reading of a
   guarantee-keeping A run, which `aRunsAreBExecutions` admits as a B execution).
   As there, no concrete `CodeModel` is exhibited: the bundles below are the abstract
   contents — a run, an execution, code and hardware — that the model's witnesses must
   realise. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The timeline sum of a step run's prefix: the durations of its `tick` steps. -/
def tickSum (steps : List Step) : Nat :=
  (steps.filterMap fun st => match st with | .tick _ d _ => some d | _ => none).sum

/-- A tick of duration `5`, then a clock reading of the elapsed `5`. -/
def tickClockRun : Run := [.tick 0 5 false, .clockRead 0 5]

theorem tickClockRun_requiredOrdered : RequiredOrdered tickClockRun := by
  intro i c p hi
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
  interval_cases i <;> simp only [tickClockRun] at hi <;> cases hi

theorem tickClockRun_leakFree : LeakFree (State.empty fun _ => 0) tickClockRun := by
  refine leakFree_of_all ?_
  unfold tickClockRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro | exact releasesDeclared_of_quiet rfl
    | (simp only [leakFreeAtAll, leakFreeAt]
       refine ⟨?_, ?_⟩
       · intro l r hl
         cases hl
       · intro l
         rfl)

/-- The tick-clock run keeps every guarantee of A. -/
theorem tickClockRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) tickClockRun := by
  have hctx : ∀ r ∈ tickClockRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) tickClockRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
      all_goals exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [tickClockRun] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ _ hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [tickClockRun] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [tickClockRun] at hi <;> cases hi
  refine ⟨⟨?_, ?_, tickClockRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_,
    raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none,
    ⟨?_, tickClockRun_requiredOrdered⟩, ?_,
    crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h),
    lockExclusive_of_noAcquire (noAcquire_of_all rfl),
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, protocolsKept_none, ?_⟩
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first
    | exact True.intro
    | exact releasesDeclared_of_quiet rfl
    | rfl
    | exact ⟨rfl, List.Mem.head _⟩
    | exact List.Mem.head _
    | exact Or.inr rfl
    | exact Nat.zero_le _
    | (intro _ h; cases h; done)
    | (intro h; cases h; done)

/-- Satisfiable: a guarantee-keeping A run reads the clock after a tick, observing a
    positive timeline sum (the elapsed time `5`). -/
theorem stepClockRead_erfuellbar : ∃ (run : Run) (i : Nat) (c v : Nat),
    ABundle trivialDecl hwZero (State.empty fun _ => 0) run ∧
    run[i]? = some (.clockRead c v) ∧ 0 < v ∧ v = tickSum (run.take i) :=
  ⟨tickClockRun, 1, 0, 5, tickClockRun_erfuellbar, rfl, by omega, rfl⟩

/-- The B execution: a tick of duration `5`, then a clock reading of the elapsed `5`. -/
def tickClockB : Execution :=
  Execution.ofList [.tick 0 5 false, .clockRead 0 5] (fun _ => 0)

theorem tickClockB_cases : ∀ i (e : Ev), tickClockB.event i = some e →
    (i = 0 ∧ e = .tick 0 5 false) ∨ (i = 1 ∧ e = .clockRead 0 5) := by
  intro i e h
  have h' : ([.tick 0 5 false, .clockRead 0 5] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, by cases h'; rfl⟩
  · exact Or.inr ⟨rfl, by cases h'; rfl⟩

theorem tickClockB_noSw : ∀ i j, ¬ Sw tickClockB i j := by
  intro i j hsw
  have hev0 : tickClockB.event 0 = some (.tick 0 5 false) := rfl
  have hev1 : tickClockB.event 1 = some (.clockRead 0 5) := rfl
  rcases hsw with
    ⟨_, _, _, _, _, _, _, _, hevi, -⟩ |
    hhandoff |
    ⟨_, _, _, _, -, hevi, -⟩ |
    ⟨_, _, _, hevi, -⟩ |
    ⟨-, ⟨_, _, _, _, _, hevj, -, -⟩ | ⟨_, _, _, _, _, hevi, -⟩⟩ |
    ⟨_, _, _, _, _, _, _, hevi, -⟩ |
    ⟨_, _, _, _, _, hevi, -⟩ |
    ⟨_, _, _, _, _, _, _, _, hevi, -⟩ |
    ⟨_, _, _, _, _, _, _, hevi, -⟩ |
    ⟨_, _, _, ⟨hevi, -⟩, -⟩ | ⟨_, _, _, hevi, _, _⟩ |
    ⟨_, _, _, _, _, _, hevi, _, _, _⟩
  · have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1
    interval_cases i
    · cases hevi
    · cases hevi
  · obtain ⟨-, hor⟩ := hhandoff
    rcases hor with
      ⟨_, _, _, _, hevi, -⟩ |
      ⟨_, _, _, _, _, _, hevi, -⟩ |
      ⟨-, hcrashj⟩ |
      ⟨_, _, _, _, _, hevi, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hevi, -⟩ |
      ⟨_, _, _, hevi, -⟩ |
      ⟨hcrash, -⟩ |
      ⟨_, _, _, hevi, -⟩
    · have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1
      interval_cases i
      · cases hevi
      · cases hevi
    · have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1
      interval_cases i
      · cases hevi
      · cases hevi
    · have hevj' : tickClockB.event j = some Ev.crash ∨
          tickClockB.event j = some Ev.crashWarm := hcrashj
      have hj2 : j < 2 := by
        rcases hevj' with hevj | hevj
        · exact (List.getElem?_eq_some_iff.mp hevj).1
        · exact (List.getElem?_eq_some_iff.mp hevj).1
      rcases hevj' with hevj | hevj <;> interval_cases j
      · rw [hev0] at hevj; cases hevj
      · rw [hev1] at hevj; cases hevj
      · rw [hev0] at hevj; cases hevj
      · rw [hev1] at hevj; cases hevj
    · have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1
      interval_cases i
      · cases hevi
      · cases hevi
    · have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1
      interval_cases i
      · cases hevi
      · cases hevi
    · have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1
      interval_cases i
      · cases hevi
      · cases hevi
    · rcases hcrash with hevi | hevi <;>
        rcases tickClockB_cases i _ hevi with ⟨-, heq⟩ | ⟨-, heq⟩ <;> cases heq
    · have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1
      interval_cases i
      · cases hevi
      · cases hevi
  · have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1
    interval_cases i
    · cases hevi
    · cases hevi
  · have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1
    interval_cases i
    · cases hevi
    · cases hevi
  · have hj2 : j < 2 := (List.getElem?_eq_some_iff.mp hevj).1
    interval_cases j
    · cases hevj
    · cases hevj
  all_goals (have hi2 : i < 2 := (List.getElem?_eq_some_iff.mp hevi).1; interval_cases i <;> cases hevi)

theorem tickClockB_wf : tickClockB.WellFormed := ofList_wellFormed _ _ tickClockB_noSw

theorem tickClockB_spatial : Spatial tickClockB := by
  refine ⟨⟨?_, ?_⟩, fun i _ _ _ _ _ _ _ hi => by
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega⟩
  · intro i h e a d hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i h e hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_temporal : Temporal tickClockB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    rcases tickClockB_cases i ev hev with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases huses
    · cases huses
  · intro i c key dest hev
    rcases tickClockB_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases tickClockB_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases tickClockB_cases _ _ heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
      rcases tickClockB_cases a _ heq with ⟨ha0, heq⟩ | ⟨ha0, heq⟩ <;>
      rcases tickClockB_cases b _ heq' with ⟨hb0, heq'⟩ | ⟨hb0, heq'⟩ <;>
      cases heq <;> cases heq' <;> exact ha0.trans hb0.symm
  · intro i l w hh ee hi _
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i l hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i h e v hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i h e v w hi _
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_disjoint : Disjoint tickClockB := by
  have hsize : ∀ a b s g o l k p, tickClockB.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases tickClockB_cases _ _ heq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;>
      exact ⟨by omega, by omega⟩
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
  rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
    rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
    rcases tickClockB_cases _ _ heq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
    rcases tickClockB_cases _ _ heq' with ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ <;>
    cases heq <;> cases heq' <;> exact absurd rfl hne

theorem tickClockB_raceFree : RaceFree tickClockB := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j h e a d l w hh ee hi _ _ _ _
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j l w hh ee h e a d _ hj _ _ _
    rcases tickClockB_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i j h e a d h' e' v w hi _ _ _ _
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j h' e' v w h e a d hi _ _ _ _
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_current : Current tickClockB := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c m ch r a hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h a shp hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_noLeak : NoLeak tickClockB := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hi _
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h shp hi _
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c₀ c hsx l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_confined : Confined tickClockB := by
  intro i c d h a shp hi
  rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_lockDiscipline : LockDiscipline tickClockB := by
  constructor
  · intro i c l rank hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_askProvenance : AskProvenance tickClockB := by
  intro i e a c m hi hc _
  rcases tickClockB_cases i e hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hc

theorem tickClockB_constTime : ConstTime tickClockB (some 0) := by
  intro i c a b dur fa fb told n hi _
  rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_noDownFlow : NoDownFlow tickClockB (fun ch => ch) := by
  intro i c m ch r a hi
  rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_cryptoHygiene : CryptoHygiene tickClockB := by
  have hnw : ∀ i c key dest, tickClockB.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap hnw ?_ ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key nonce purpose algo d nf hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key dest hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c a b dur fa fb told hct
    rcases tickClockB_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i hi
    rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_erasure : Erasure tickClockB (fun _ => false) := by
  refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
    rcases tickClockB_cases _ _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
    rcases tickClockB_cases _ _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> omega

theorem tickClockB_budgetsMet : BudgetsMet tickClockB (fun _ => none) := by
  intro d b hb is hnodup _ hall
  cases hb

theorem tickClockB_required : Required tickClockB := by
  intro i c p hi
  rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem tickClockB_crashConsistent :
    CrashConsistent tickClockB (fun _ => true) true := by
  intro k hk img _
  rcases hk with hk | hk <;>
    rcases tickClockB_cases _ _ hk with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem tickClockB_lockExclusive : LockExclusive tickClockB := by
  intro i j c c' l r r' hi hj _
  rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem tickClockB_readsFromReal : ReadsFromReal tickClockB := by
  intro j h e a d i hi _
  rcases tickClockB_cases _ _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The tick-clock execution is consistent. -/
theorem tickClockB_consistent :
    Consistent tickClockB (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true :=
  ⟨tickClockB_wf, tickClockB_spatial, tickClockB_temporal, tickClockB_disjoint,
    tickClockB_raceFree, tickClockB_current, tickClockB_noLeak, tickClockB_confined,
    tickClockB_lockDiscipline, tickClockB_askProvenance, tickClockB_constTime,
    tickClockB_noDownFlow, tickClockB_cryptoHygiene, tickClockB_erasure,
    tickClockB_budgetsMet, tickClockB_required, tickClockB_crashConsistent,
    tickClockB_lockExclusive, tickClockB_readsFromReal⟩

/-- Satisfiable: a consistent B execution reads the clock after a tick, observing a
    positive timeline sum (the elapsed time `5`). -/
theorem evClockRead_erfuellbar : ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat)
    (recover : (Nat → Nat) → Bool) (outside : Ctx → Bool),
    Consistent x (fun ch => ch) (some d) budget recover outside true ∧
    ∃ i c v, x.event i = some (.clockRead c v) ∧ 0 < v ∧
      v = ((x.timelineBefore i).map Prod.snd).sum :=
  ⟨tickClockB, 0, fun _ => none, fun _ => true, fun _ => false, tickClockB_consistent,
    1, 0, 5, rfl, by omega, rfl⟩

/-- Satisfiable: the crypto bundle jointly — code with a keyed operation (`mac` at `0`)
    under hardware that satisfies the platform premises and every row `rowsOfText` yields for
    such a text (3, 5, 7, 10, 12, 15, 18, 19, 23, 24–27, 29–31), row 23 by the pairing
    key store and `mac (k, d) = a + b*d + c*d*d (mod 2^64)` of `Hw.CryptoOk_erfuellbar`
    (its fields other than `mac`/`keyOf` are set to unit durations, the summed timeline
    and the row fields; `CryptoOk` reads only `mac` and `keyOf`). -/
theorem crypto_satisfiable : ∃ (code : Code) (hw : Hw),
    (∃ pc r k d pu, code.instr pc = some (.mac r k d pu)) ∧ hw.CryptoOk ∧ hw.PlatformOk ∧
    ∀ i ∈ ([3, 5, 7, 10, 12, 15, 18, 19, 23, 24, 25, 26, 27, 29, 30, 31] : List Nat),
      (catalogue i).holds hw := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set code : Code := ⟨fun pc => if pc = 0 then some (.mac 0 0 0 0) else none, fun _ => 0⟩ with hcode
  set hw1 : Hw := { h0 with pageWords := 512, dur := (fun _ _ _ => 1), touch := (fun _ _ _ => 0) }
  set hw2 : Hw := { hw1 with wall := (fun tl => tl.foldl (fun acc p => acc + p.2) 0) }
  set hw3 : Hw := { hw2 with dmaCoherent := true, iommuFlushOnRevoke := true, cpuFaults := false, faults := false }
  set hw4 : Hw := { hw3 with persistAtomic8 := true, specBarrier := true }
  set hw5 : Hw := { hw4 with
    specFollowsCode := true, rsbSafe := true, bhiSafe := true, bufferSampling := false,
    divStaleSafe := true }
  set hw6 : Hw := { hw5 with storeBypass := false, blindHost := true }
  set hw7 : Hw := { hw6 with imageIntact := true, fair := true, fairBound := 1 }
  set hw8 : Hw := { hw7 with stableHw := true, zeroesFresh := true, noPartialReset := true }
  set hw9 : Hw := { hw8 with noUndeclaredAccess := true, residentPrivate := true }
  set hw10 : Hw := { hw9 with noPhysicalObservation := true, noRestore := true }
  set hw : Hw := hw10 with hhw
  refine ⟨code, hw, ⟨0, 0, 0, 0, 0, rfl⟩, hh0,
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · rfl
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, rfl,
      fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  · rfl
  · rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rfl
  · exact ⟨rfl, Nat.zero_lt_one⟩
  · exact hh0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Satisfiable: the portability bundle bound to the executing step — a reachable state
    (the initial state itself) whose control stands at a `stop` instruction, with the
    timing-cell state and control view that step uses; the step (by `CStep.act`/`Exec.stop`)
    emits its tick at the first hardware's duration `5` against the second's `7`, and
    every pinned field agrees. -/
theorem portabilityRun_erfuellbar : ∃ (code : Code) (decl : Decl) (h h' : Hw)
    (s t : CSys) (e : CEv) (c pc : Nat) (ins : Instr) (w : Nat) (v : View),
    code.instr pc = some ins ∧ (s.ctl c).pc = pc ∧
    w = s.uarch (h.timingCell (s.ref.dom c)) ∧ v = ctlView s.ref (s.ctl c) ins ∧
    h ≠ h' ∧ h.confined = h'.confined ∧ h.hash = h'.hash ∧ h.mac = h'.mac ∧
    h.keyOf = h'.keyOf ∧ h.faults = h'.faults ∧ h.cpuFaults = h'.cpuFaults ∧
    h.crashes = h'.crashes ∧ h.pageWords = h'.pageWords ∧
    (h'.mca = true → h.mca = true) ∧
    h.dur ins w v ≠ h'.dur ins w v ∧
    Reaches (CStep code decl h) (codeInit code (fun _ => 0) none) s ∧
    CStep code decl h s (some e) t ∧
    Step.tick c (h.dur ins w v) ins.readsArrival ∈ CEv.emit e := by
  set code : Code := ⟨fun _ => some .stop, fun _ => 0⟩ with hcode
  set hw : Hw := { hwZero with dur := fun _ _ _ => 5 } with hhw
  set hw' : Hw := { hwZero with dur := fun _ _ _ => 7 } with hhw'
  set s : CSys := codeInit code (fun _ => 0) none with hs
  have hstep : ∃ t e, CStep code trivialDecl hw s (some e) t ∧
      Step.tick 0 (hw.dur .stop (s.uarch (hw.timingCell (s.ref.dom 0)))
        (ctlView s.ref (s.ctl 0) .stop)) Instr.stop.readsArrival ∈ CEv.emit e := by
    refine ⟨_, _, @CStep.act code trivialDecl hw s 0 .stop
      (some (.endCtx 0 ((s.ctl 0).atJoin code).ctlLab)) ((s.ctl 0).atJoin code).cleared
      ?_ ?_ ?_ ?_ ?_ Exec.stop, ?_⟩
    · intro hfin
      have hend := hfin 0 rfl rfl
      change false = true at hend
      cases hend
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [CEv.emit]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  obtain ⟨t, e, hstepc, hstepm⟩ := hstep
  refine ⟨code, trivialDecl, hw, hw', s, t, e, 0, 0, .stop,
    s.uarch (hw.timingCell (s.ref.dom 0)), ctlView s.ref (s.ctl 0) .stop,
    rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by decide,
    Reaches.refl _, hstepc, hstepm⟩
  · intro heq
    have hd := congrArg (fun hw : Hw => hw.dur .stop 0 ⟨0, fun _ => 0, 0, []⟩) heq
    change (5 : Nat) = 7 at hd
    omega
  · intro hm
    exact absurd hm (by decide)

/-- Satisfiable: the joint coupling bundle — the reading of a guarantee-keeping A run has
    an event; by `aRunsAreBExecutions` that same execution is a B execution of the code
    that produced the run, so the joint witness is not tied to two unrelated runs. -/
theorem coupling_satisfiable : ∃ (run : Run),
    ABundle trivialDecl hwZero (State.empty fun _ => 0) run ∧
    ∃ i e, (Execution.ofList (Gabbro.Core.AB.readRun (State.empty (fun _ => 0) none) [] run)
      (fun _ => 0) none).event i = some e :=
  ⟨miscRun, miscRun_erfuellbar, 0, .ask 0 1, rfl⟩

end Gabbro.Core.Goal
