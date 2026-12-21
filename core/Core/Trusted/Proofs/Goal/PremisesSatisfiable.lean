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
   `dur` at an instruction the run executes) and the joint A-to-B coupling witness (the reading of a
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
  unfold LeakFree tickClockRun
  repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_)
  all_goals first
    | exact True.intro
    | (simp only [leakFreeAt]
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
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [tickClockRun] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [tickClockRun] at hi <;> cases hi
  refine ⟨⟨?_, ?_, tickClockRun_leakFree, ?_, hcrypto, ?_, ?_, ?_, ?_, ?_,
    raceFree_of_oneCtx hctx (noDrain_of_all rfl), budgetsMet_none,
    ⟨?_, tickClockRun_requiredOrdered⟩, ?_,
    crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h),
    lockExclusive_of_noAcquire (noAcquire_of_all rfl),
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

/-- Satisfiable: a guarantee-keeping A run reads the clock after a tick, observing a
    positive timeline sum (the elapsed time `5`). -/
theorem stepClockRead_erfuellbar : ∃ (run : Run) (i : Nat) (c v : Nat),
    ABundle trivialDecl hwZero (State.empty fun _ => 0) run ∧
    run[i]? = some (.clockRead c v) ∧ 0 < v ∧ v = tickSum (run.take i) :=
  ⟨tickClockRun, 1, 0, 5, tickClockRun_erfuellbar, rfl, by omega, rfl⟩

/-- Satisfiable: a consistent B execution reads the clock, observing the timeline sum
    before the reading event. -/
theorem evClockRead_erfuellbar : ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat)
    (recover : (Nat → Nat) → Bool) (outside : Ctx → Bool),
    Consistent x d budget recover outside true ∧
    ∃ i c v, x.event i = some (.clockRead c v) ∧
      v = ((x.timelineBefore i).map Prod.snd).sum :=
  ⟨occursX, 0, _, _, _, occursConsistent, 31, 0, 0, occursAtClockRead, rfl⟩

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
  set hw5 : Hw := { hw4 with specFollowsCode := true, bufferSampling := false }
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
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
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

/-- Satisfiable: the portability bundle with a run — two hardware choices agreeing on
    every pinned field and differing only in `dur` (zero against unit durations), with an
    execution carrying an event. -/
theorem portabilityRun_erfuellbar : ∃ (code : Code) (h h' : Hw) (ins : Instr)
    (x : Execution) (pc w : Nat) (v : View),
    code.instr pc = some ins ∧
    h ≠ h' ∧ h.confined = h'.confined ∧ h.hash = h'.hash ∧ h.mac = h'.mac ∧
    h.keyOf = h'.keyOf ∧ h.faults = h'.faults ∧ h.cpuFaults = h'.cpuFaults ∧
    h.crashes = h'.crashes ∧ h.pageWords = h'.pageWords ∧
    (h'.mca = true → h.mca = true) ∧
    h.dur ins w v ≠ h'.dur ins w v ∧
    (∃ i c rd, x.event i = some (.tick c (h.dur ins w v) rd)) := by
  refine ⟨⟨fun _ => some .stop, fun _ => 0⟩, hwZero, { hwZero with dur := fun _ _ _ => 1 },
    .stop, Execution.ofList [.tick 0 0 false] (fun _ => 0), 0, 0, ⟨0, fun _ => 0, 0, []⟩,
    rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, 0, 0, false, rfl⟩
  · intro heq
    have hd := congrArg (fun hw : Hw => hw.dur .stop 0 ⟨0, fun _ => 0, 0, []⟩) heq
    change (0 : Nat) = 1 at hd
    omega
  · intro hm
    exact absurd hm (by decide)
  · decide

/-- Satisfiable: the joint coupling bundle — the reading of a guarantee-keeping A run has
    an event; by `aRunsAreBExecutions` that same execution is a B execution of the code
    that produced the run, so the joint witness is not tied to two unrelated runs. -/
theorem coupling_satisfiable : ∃ (run : Run),
    ABundle trivialDecl hwZero (State.empty fun _ => 0) run ∧
    ∃ i e, (Execution.ofList (Gabbro.Core.AB.readRun (State.empty (fun _ => 0) none) [] run)
      (fun _ => 0) none).event i = some e :=
  ⟨miscRun, miscRun_erfuellbar, 0, .ask 0 1, rfl⟩

end Gabbro.Core.Goal
