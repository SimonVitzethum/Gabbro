module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamondLemmas

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- Two operation steps on different lanes with race-free events join: the
    diamond at the heart of DRF-SC. Reordered steps replay the same events
    and reach the same state. -/
theorem gridDiamond_op_op (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (i j : Nat) (hij : i ≠ j)
    (laneA laneB laneA' laneB' : GridLane)
    (stepA stepB : PerfStep) (evsA evsB : List KernelMemEvent)
    (memA memB : Nat → Nat)
    (hgetA : gridGetLane lanes i = some laneA)
    (hgetB : gridGetLane lanes j = some laneB)
    (hstepA : gridSingleStep dispatch spaceOf laneA mem =
      some (laneA', some stepA, evsA, memA))
    (hstepB : gridSingleStep dispatch spaceOf laneB mem =
      some (laneB', some stepB, evsB, memB))
    (hid : laneA.id ≠ laneB.id)
    (hclean : ∀ eA ∈ evsA, ∀ eB ∈ evsB, ¬ gridConflict eA eB) :
    ∃ (mid : GridState),
      GridStep dispatch spaceOf ⟨gridSetLane lanes i laneA', memA⟩ mid
        (.single j stepB) evsB ∧
      GridStep dispatch spaceOf ⟨gridSetLane lanes j laneB', memB⟩ mid
        (.single i stepA) evsA := by
  obtain ⟨instrA, uA, tailA, hrestA, hwaitA, rfl, rfl, hEvA, hMemA⟩ :=
    gridSingleStep_some_op_eq dispatch spaceOf laneA mem laneA' stepA evsA
      memA hstepA
  obtain ⟨instrB, uB, tailB, hrestB, hwaitB, rfl, rfl, hEvB, hMemB⟩ :=
    gridSingleStep_some_op_eq dispatch spaceOf laneB mem laneB' stepB evsB
      memB hstepB
  have hconfAB : ∀ (bufA bufB : Nat)
      (hA : writeEv laneA.id (spaceScope (spaceOf bufA)) bufA
        (gridWriteValue instrA mem) ∈ evsA)
      (hB : readEv laneB.id (spaceScope (spaceOf bufB)) bufB
        (mem bufB) ∈ evsB),
      bufB ≠ bufA := by
    intro bufA bufB hA hB
    intro heq
    have hconf : gridConflict (writeEv laneA.id
        (spaceScope (spaceOf bufA)) bufA (gridWriteValue instrA mem))
        (readEv laneB.id (spaceScope (spaceOf bufB)) bufB
          (mem bufB)) := by
      simp only [gridConflict]
      exact ⟨rfl, rfl, hid, heq.symm, Or.inl rfl⟩
    exact hclean _ hA _ hB hconf
  have hconfBA : ∀ (bufA bufB : Nat)
      (hA : readEv laneA.id (spaceScope (spaceOf bufA)) bufA
        (mem bufA) ∈ evsA)
      (hB : writeEv laneB.id (spaceScope (spaceOf bufB)) bufB
        (gridWriteValue instrB mem) ∈ evsB),
      bufA ≠ bufB := by
    intro bufA bufB hA hB
    intro heq
    have hconf : gridConflict (readEv laneA.id
        (spaceScope (spaceOf bufA)) bufA (mem bufA))
        (writeEv laneB.id (spaceScope (spaceOf bufB)) bufB
          (gridWriteValue instrB mem)) := by
      simp only [gridConflict]
      exact ⟨rfl, rfl, hid, heq, Or.inr rfl⟩
    exact hclean _ hA _ hB hconf
  have hdstNe : ∀ (dstA dstB : Nat)
      (hA : writeEv laneA.id (spaceScope (spaceOf dstA)) dstA
        (gridWriteValue instrA mem) ∈ evsA)
      (hB : writeEv laneB.id (spaceScope (spaceOf dstB)) dstB
        (gridWriteValue instrB mem) ∈ evsB),
      dstA ≠ dstB := by
    intro dstA dstB hA hB
    intro heq
    have hconf : gridConflict (writeEv laneA.id
        (spaceScope (spaceOf dstA)) dstA (gridWriteValue instrA mem))
        (writeEv laneB.id (spaceScope (spaceOf dstB)) dstB
          (gridWriteValue instrB mem)) := by
      simp only [gridConflict]
      exact ⟨rfl, rfl, hid, heq, Or.inl rfl⟩
    exact hclean _ hA _ hB hconf
  cases hissueA : perfOpIssue instrA with
  | none =>
      cases hissueB : perfOpIssue instrB with
      | none =>
          have hMemA' : memA = mem := by simp only [hMemA, hissueA]
          have hMemB' : memB = mem := by simp only [hMemB, hissueB]
          have hsame : memB = memA := by rw [hMemB', hMemA']
          have hagreeB : ∀ buf ∈ perfOpReads instrB, memA buf = mem buf :=
            fun buf hbuf => by rw [hMemA']
          have hagreeA : ∀ buf ∈ perfOpReads instrA, memB buf = mem buf :=
            fun buf hbuf => by rw [hMemB']
          have hwB : gridWriteValue instrB memA =
              gridWriteValue instrB mem :=
            gridWriteValue_reads instrB memA mem hagreeB
          have hwA : gridWriteValue instrA memB =
              gridWriteValue instrA mem :=
            gridWriteValue_reads instrA memB mem hagreeA
          have hrB := gridSingleStep_op_rerun dispatch spaceOf laneB mem
            memA instrB uB tailB hrestB hwaitB hagreeB hwB
          have hrA := gridSingleStep_op_rerun dispatch spaceOf laneA mem
            memB instrA uA tailA hrestA hwaitA hagreeA hwA
          rw [hissueB] at hrB
          rw [hissueA] at hrA
          have hstepB' : gridSingleStep dispatch spaceOf laneB memA =
              some ({ laneB with state := (perfExecOp dispatch
                laneB.state instrB uB).1, rest := tailB },
                some ⟨instrB, uB, laneB.state,
                  (perfExecOp dispatch laneB.state instrB uB).2⟩,
                evsB, memA) := by
            rw [hEvB, hissueB]
            exact hrB
          have hstepA' : gridSingleStep dispatch spaceOf laneA memB =
              some ({ laneA with state := (perfExecOp dispatch
                laneA.state instrA uA).1, rest := tailA },
                some ⟨instrA, uA, laneA.state,
                  (perfExecOp dispatch laneA.state instrA uA).2⟩,
                evsA, memA) := by
            rw [hEvA, hissueA, ← hsame]
            exact hrA
          have hgetB' : gridGetLane (gridSetLane lanes i
              { laneA with state := (perfExecOp dispatch laneA.state
                instrA uA).1, rest := tailA }) j = some laneB := by
            rw [gridGetLane_setLane_other _ _ _ _ hij]
            exact hgetB
          have hgetA' : gridGetLane (gridSetLane lanes j
              { laneB with state := (perfExecOp dispatch laneB.state
                instrB uB).1, rest := tailB }) i = some laneA := by
            rw [gridGetLane_setLane_other _ _ _ _
              (fun heq => hij heq.symm)]
            exact hgetA
          have s1 : GridStep dispatch spaceOf
              ⟨gridSetLane lanes i
                { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA }, memA⟩
              ⟨gridSetLane (gridSetLane lanes i
                { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA })
                j { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB }, memA⟩
              (.single j ⟨instrB, uB, laneB.state,
                (perfExecOp dispatch laneB.state instrB uB).2⟩) evsB :=
            GridStep.single hgetB' hstepB'
          have s2 : GridStep dispatch spaceOf
              ⟨gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB }, memB⟩
              ⟨gridSetLane (gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB })
                i { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA }, memA⟩
              (.single i ⟨instrA, uA, laneA.state,
                (perfExecOp dispatch laneA.state instrA uA).2⟩) evsA :=
            GridStep.single hgetA' hstepA'
          have hcomm := gridSetLane_comm lanes i j
            { laneA with state := (perfExecOp dispatch laneA.state
              instrA uA).1, rest := tailA }
            { laneB with state := (perfExecOp dispatch laneB.state
              instrB uB).1, rest := tailB } hij
          rw [← hcomm] at s2
          exact ⟨_, s1, s2⟩
      | some pB =>
          obtain ⟨tokB, dstB⟩ := pB
          have hMemB' : memB =
              Function.update mem dstB (gridWriteValue instrB mem) := by
            simp only [hMemB, hissueB]
          have hMemA' : memA = mem := by simp only [hMemA, hissueA]
          have hsame : memB =
              Function.update memA dstB (gridWriteValue instrB mem) := by
            rw [hMemB', hMemA']
          have hBwrite : writeEv laneB.id (spaceScope (spaceOf dstB))
              dstB (gridWriteValue instrB mem) ∈ evsB := by
            rw [hEvB, hissueB]
            exact List.mem_append.mpr
              (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
          have hagreeA : ∀ buf ∈ perfOpReads instrA, memB buf = mem buf := by
            intro buf hbuf
            have hA : readEv laneA.id (spaceScope (spaceOf buf)) buf
                (mem buf) ∈ evsA := by
              rw [hEvA]
              exact List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨buf, hbuf, rfl⟩))
            have hnb : buf ≠ dstB := hconfBA buf dstB hA hBwrite
            rw [hMemB']
            exact Function.update_of_ne hnb _ _
          have hagreeB : ∀ buf ∈ perfOpReads instrB, memA buf = mem buf :=
            fun buf hbuf => by rw [hMemA']
          have hwA : gridWriteValue instrA memB =
              gridWriteValue instrA mem :=
            gridWriteValue_reads instrA memB mem hagreeA
          have hwB : gridWriteValue instrB memA =
              gridWriteValue instrB mem :=
            gridWriteValue_reads instrB memA mem hagreeB
          have hrB := gridSingleStep_op_rerun dispatch spaceOf laneB mem
            memA instrB uB tailB hrestB hwaitB hagreeB hwB
          have hrA := gridSingleStep_op_rerun dispatch spaceOf laneA mem
            memB instrA uA tailA hrestA hwaitA hagreeA hwA
          rw [hissueB] at hrB
          rw [hissueA] at hrA
          have hstepB' : gridSingleStep dispatch spaceOf laneB memA =
              some ({ laneB with state := (perfExecOp dispatch
                laneB.state instrB uB).1, rest := tailB },
                some ⟨instrB, uB, laneB.state,
                  (perfExecOp dispatch laneB.state instrB uB).2⟩,
                evsB, Function.update memA dstB
                (gridWriteValue instrB mem)) := by
            rw [hEvB, hissueB]
            exact hrB
          have hstepA' : gridSingleStep dispatch spaceOf laneA memB =
              some ({ laneA with state := (perfExecOp dispatch
                laneA.state instrA uA).1, rest := tailA },
                some ⟨instrA, uA, laneA.state,
                  (perfExecOp dispatch laneA.state instrA uA).2⟩,
                evsA, memB) := by
            rw [hEvA, hissueA]
            exact hrA
          have hgetB' : gridGetLane (gridSetLane lanes i
              { laneA with state := (perfExecOp dispatch laneA.state
                instrA uA).1, rest := tailA }) j = some laneB := by
            rw [gridGetLane_setLane_other _ _ _ _ hij]
            exact hgetB
          have hgetA' : gridGetLane (gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB }) i = some laneA := by
            rw [gridGetLane_setLane_other _ _ _ _
              (fun heq => hij heq.symm)]
            exact hgetA
          have s1 : GridStep dispatch spaceOf
              ⟨gridSetLane lanes i
                { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA }, memA⟩
              ⟨gridSetLane (gridSetLane lanes i
                { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA })
                j { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB },
                Function.update memA dstB (gridWriteValue instrB mem)⟩
              (.single j ⟨instrB, uB, laneB.state,
                (perfExecOp dispatch laneB.state instrB uB).2⟩) evsB :=
            GridStep.single hgetB' hstepB'
          have s2 : GridStep dispatch spaceOf
              ⟨gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB }, memB⟩
              ⟨gridSetLane (gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB })
                i { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA }, memB⟩
              (.single i ⟨instrA, uA, laneA.state,
                (perfExecOp dispatch laneA.state instrA uA).2⟩) evsA :=
            GridStep.single hgetA' hstepA'
          have hcomm := gridSetLane_comm lanes i j
            { laneA with state := (perfExecOp dispatch laneA.state
              instrA uA).1, rest := tailA }
            { laneB with state := (perfExecOp dispatch laneB.state
              instrB uB).1, rest := tailB } hij
          rw [← hsame] at s1
          rw [← hcomm] at s2
          exact ⟨_, s1, s2⟩
  | some pA =>
      obtain ⟨tokA, dstA⟩ := pA
      cases hissueB : perfOpIssue instrB with
      | none =>
          have hMemB' : memB = mem := by simp only [hMemB, hissueB]
          have hMemA' : memA =
              Function.update mem dstA (gridWriteValue instrA mem) := by
            simp only [hMemA, hissueA]
          have hAwrite : writeEv laneA.id (spaceScope (spaceOf dstA))
              dstA (gridWriteValue instrA mem) ∈ evsA := by
            rw [hEvA, hissueA]
            exact List.mem_append.mpr
              (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
          have hagreeB : ∀ buf ∈ perfOpReads instrB, memA buf = mem buf := by
            intro buf hbuf
            have hB : readEv laneB.id (spaceScope (spaceOf buf)) buf
                (mem buf) ∈ evsB := by
              rw [hEvB]
              exact List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨buf, hbuf, rfl⟩))
            have hne : buf ≠ dstA := hconfAB dstA buf hAwrite hB
            rw [hMemA']
            exact Function.update_of_ne hne _ _
          have hagreeA : ∀ buf ∈ perfOpReads instrA, memB buf = mem buf :=
            fun buf hbuf => by rw [hMemB']
          have hwB : gridWriteValue instrB memA =
              gridWriteValue instrB mem :=
            gridWriteValue_reads instrB memA mem hagreeB
          have hwA : gridWriteValue instrA memB =
              gridWriteValue instrA mem :=
            gridWriteValue_reads instrA memB mem hagreeA
          have hrB := gridSingleStep_op_rerun dispatch spaceOf laneB mem
            memA instrB uB tailB hrestB hwaitB hagreeB hwB
          have hrA := gridSingleStep_op_rerun dispatch spaceOf laneA mem
            memB instrA uA tailA hrestA hwaitA hagreeA hwA
          rw [hissueB] at hrB
          rw [hissueA] at hrA
          have hstepB' : gridSingleStep dispatch spaceOf laneB memA =
              some ({ laneB with state := (perfExecOp dispatch
                laneB.state instrB uB).1, rest := tailB },
                some ⟨instrB, uB, laneB.state,
                  (perfExecOp dispatch laneB.state instrB uB).2⟩,
                evsB, memA) := by
            rw [hEvB, hissueB]
            exact hrB
          have hstepA' : gridSingleStep dispatch spaceOf laneA memB =
              some ({ laneA with state := (perfExecOp dispatch
                laneA.state instrA uA).1, rest := tailA },
                some ⟨instrA, uA, laneA.state,
                  (perfExecOp dispatch laneA.state instrA uA).2⟩,
                evsA, memA) := by
            rw [hMemB'] at hrA ⊢
            rw [hEvA, hMemA'] at ⊢
            rw [hissueA] at hrA ⊢
            exact hrA
          have hgetB' : gridGetLane (gridSetLane lanes i
              { laneA with state := (perfExecOp dispatch laneA.state
                instrA uA).1, rest := tailA }) j = some laneB := by
            rw [gridGetLane_setLane_other _ _ _ _ hij]
            exact hgetB
          have hgetA' : gridGetLane (gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB }) i = some laneA := by
            rw [gridGetLane_setLane_other _ _ _ _
              (fun heq => hij heq.symm)]
            exact hgetA
          have s1 : GridStep dispatch spaceOf
              ⟨gridSetLane lanes i
                { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA }, memA⟩
              ⟨gridSetLane (gridSetLane lanes i
                { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA })
                j { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB }, memA⟩
              (.single j ⟨instrB, uB, laneB.state,
                (perfExecOp dispatch laneB.state instrB uB).2⟩) evsB :=
            GridStep.single hgetB' hstepB'
          have s2 : GridStep dispatch spaceOf
              ⟨gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB }, memB⟩
              ⟨gridSetLane (gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB })
                i { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA }, memA⟩
              (.single i ⟨instrA, uA, laneA.state,
                (perfExecOp dispatch laneA.state instrA uA).2⟩) evsA :=
            GridStep.single hgetA' hstepA'
          have hcomm := gridSetLane_comm lanes i j
            { laneA with state := (perfExecOp dispatch laneA.state
              instrA uA).1, rest := tailA }
            { laneB with state := (perfExecOp dispatch laneB.state
              instrB uB).1, rest := tailB } hij
          rw [← hcomm] at s2
          exact ⟨_, s1, s2⟩
      | some pB =>
          obtain ⟨tokB, dstB⟩ := pB
          have hMemA' : memA =
              Function.update mem dstA (gridWriteValue instrA mem) := by
            simp only [hMemA, hissueA]
          have hMemB' : memB =
              Function.update mem dstB (gridWriteValue instrB mem) := by
            simp only [hMemB, hissueB]
          have hAwrite : writeEv laneA.id (spaceScope (spaceOf dstA))
              dstA (gridWriteValue instrA mem) ∈ evsA := by
            rw [hEvA, hissueA]
            exact List.mem_append.mpr
              (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
          have hBwrite : writeEv laneB.id (spaceScope (spaceOf dstB))
              dstB (gridWriteValue instrB mem) ∈ evsB := by
            rw [hEvB, hissueB]
            exact List.mem_append.mpr
              (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
          have hne : dstA ≠ dstB := hdstNe dstA dstB hAwrite hBwrite
          have hagreeB : ∀ buf ∈ perfOpReads instrB, memA buf = mem buf := by
            intro buf hbuf
            have hB : readEv laneB.id (spaceScope (spaceOf buf)) buf
                (mem buf) ∈ evsB := by
              rw [hEvB]
              exact List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨buf, hbuf, rfl⟩))
            have hnb : buf ≠ dstA := hconfAB dstA buf hAwrite hB
            rw [hMemA']
            exact Function.update_of_ne hnb _ _
          have hagreeA : ∀ buf ∈ perfOpReads instrA, memB buf = mem buf := by
            intro buf hbuf
            have hA : readEv laneA.id (spaceScope (spaceOf buf)) buf
                (mem buf) ∈ evsA := by
              rw [hEvA]
              exact List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨buf, hbuf, rfl⟩))
            have hnb : buf ≠ dstB := hconfBA buf dstB hA hBwrite
            rw [hMemB']
            exact Function.update_of_ne hnb _ _
          have hwB : gridWriteValue instrB memA =
              gridWriteValue instrB mem :=
            gridWriteValue_reads instrB memA mem hagreeB
          have hwA : gridWriteValue instrA memB =
              gridWriteValue instrA mem :=
            gridWriteValue_reads instrA memB mem hagreeA
          have hrB := gridSingleStep_op_rerun dispatch spaceOf laneB mem
            memA instrB uB tailB hrestB hwaitB hagreeB hwB
          have hrA := gridSingleStep_op_rerun dispatch spaceOf laneA mem
            memB instrA uA tailA hrestA hwaitA hagreeA hwA
          rw [hissueB] at hrB
          rw [hissueA] at hrA
          have hstepB' : gridSingleStep dispatch spaceOf laneB memA =
              some ({ laneB with state := (perfExecOp dispatch
                laneB.state instrB uB).1, rest := tailB },
                some ⟨instrB, uB, laneB.state,
                  (perfExecOp dispatch laneB.state instrB uB).2⟩,
                evsB, Function.update memA dstB
                (gridWriteValue instrB mem)) := by
            rw [hEvB, hissueB]
            exact hrB
          have hstepA' : gridSingleStep dispatch spaceOf laneA memB =
              some ({ laneA with state := (perfExecOp dispatch
                laneA.state instrA uA).1, rest := tailA },
                some ⟨instrA, uA, laneA.state,
                  (perfExecOp dispatch laneA.state instrA uA).2⟩,
                evsA, Function.update memB dstA
                (gridWriteValue instrA mem)) := by
            rw [hEvA, hissueA]
            exact hrA
          have hgetB' : gridGetLane (gridSetLane lanes i
              { laneA with state := (perfExecOp dispatch laneA.state
                instrA uA).1, rest := tailA }) j = some laneB := by
            rw [gridGetLane_setLane_other _ _ _ _ hij]
            exact hgetB
          have hgetA' : gridGetLane (gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB }) i = some laneA := by
            rw [gridGetLane_setLane_other _ _ _ _
              (fun heq => hij heq.symm)]
            exact hgetA
          have s1 : GridStep dispatch spaceOf
              ⟨gridSetLane lanes i
                { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA }, memA⟩
              ⟨gridSetLane (gridSetLane lanes i
                { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA })
                j { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB },
                Function.update memA dstB (gridWriteValue instrB mem)⟩
              (.single j ⟨instrB, uB, laneB.state,
                (perfExecOp dispatch laneB.state instrB uB).2⟩) evsB :=
            GridStep.single hgetB' hstepB'
          have s2 : GridStep dispatch spaceOf
              ⟨gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB }, memB⟩
              ⟨gridSetLane (gridSetLane lanes j
                { laneB with state := (perfExecOp dispatch laneB.state
                  instrB uB).1, rest := tailB })
                i { laneA with state := (perfExecOp dispatch laneA.state
                  instrA uA).1, rest := tailA },
                Function.update memB dstA (gridWriteValue instrA mem)⟩
              (.single i ⟨instrA, uA, laneA.state,
                (perfExecOp dispatch laneA.state instrA uA).2⟩) evsA :=
            GridStep.single hgetA' hstepA'
          have hcomm := gridSetLane_comm lanes i j
            { laneA with state := (perfExecOp dispatch laneA.state
              instrA uA).1, rest := tailA }
            { laneB with state := (perfExecOp dispatch laneB.state
              instrB uB).1, rest := tailB } hij
          have hjoin : Function.update memB dstA
              (gridWriteValue instrA mem) =
              Function.update memA dstB (gridWriteValue instrB mem) := by
            rw [hMemA', hMemB']
            exact (Function.update_comm hne _ _ _).symm
          rw [← hcomm, hjoin] at s2
          exact ⟨_, s1, s2⟩

end Gabbro.Core.Ast.LowLevel.AccelRuns
