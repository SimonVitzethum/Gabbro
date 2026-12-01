module

public import Core.Ast.LowLevel.Accel.PerfCells.Checker

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

theorem forceElse_some (fallback : PerfState × PerfCellResult)
    (result : PerfState × PerfCellResult) :
    forceElse fallback (some result) = result := rfl

theorem forceElse_none (fallback : PerfState × PerfCellResult) :
    forceElse fallback none = fallback := rfl

/-- Unfolding equations for one body step, proved by definitional unfolding. -/
theorem perfExecOp_subgroup_eq (dispatch : AccelDispatchState) (s : PerfState)
    (o : PerfSubgroupOp) (x pred lane out handler : Nat) (uniform : Bool) :
    perfExecOp dispatch s (.subgroup o x pred lane out handler) uniform =
      (if !uniform then (s, .elseCell handler)
        else forceElse (s, .elseCell handler)
          (evaluateSubgroup s [] o x pred lane handler)) := rfl

theorem perfExecOp_fma_eq (dispatch : AccelDispatchState) (s : PerfState)
    (a b c out handler : Nat) (uniform : Bool) :
    perfExecOp dispatch s (.fma a b c out handler) uniform =
      forceElse (s, .elseCell handler) (evaluateFma s a b c handler) := rfl

theorem perfExecOp_copy_eq (dispatch : AccelDispatchState) (s : PerfState)
    (kind : PerfCopyKind) (src dst token handler : Nat) (uniform : Bool) :
    perfExecOp dispatch s (.asyncCopy kind src dst token handler) uniform =
      forceElse (s, .elseCell handler) (evaluateCopy s src dst token handler) := rfl

theorem perfExecOp_wait_eq (dispatch : AccelDispatchState) (s : PerfState)
    (token handler : Nat) (uniform : Bool) :
    perfExecOp dispatch s (.asyncWait token handler) uniform =
      forceElse (s, .elseCell handler) (evaluateWait s token handler) := rfl

theorem perfExecOp_barrier_eq (dispatch : AccelDispatchState) (s : PerfState)
    (buf out handler : Nat) (uniform : Bool) :
    perfExecOp dispatch s (.cluster .barrier buf out handler) uniform =
      (if !uniform then (s, .elseCell handler)
        else forceElse (s, .elseCell handler)
          (evaluateClusterBarrier s [] handler)) := rfl

theorem perfExecOp_rank_eq (dispatch : AccelDispatchState) (s : PerfState)
    (buf out handler : Nat) (uniform : Bool) :
    perfExecOp dispatch s (.cluster .rank buf out handler) uniform =
      forceElse (s, .elseCell handler)
        (evaluateClusterRank s (s.scalars buf) handler) := rfl

theorem perfExecOp_shared_eq (dispatch : AccelDispatchState) (s : PerfState)
    (buf out handler : Nat) (uniform : Bool) :
    perfExecOp dispatch s (.cluster .shared buf out handler) uniform =
      forceElse (s, .elseCell handler)
        (evaluateClusterShared s buf (s.scalars out) handler) := rfl

theorem perfExecOp_grid_eq (dispatch : AccelDispatchState) (s : PerfState)
    (handler : Nat) (uniform : Bool) :
    perfExecOp dispatch s (.gridBarrier handler) uniform =
      forceElse (s, .elseCell handler) (evaluateGridBarrier dispatch s handler) := rfl

theorem perfExecOp_wgmma_eq (dispatch : AccelDispatchState) (s : PerfState)
    (format : MmaFormat) (aTile bDesc acc token out handler : Nat)
    (uniform : Bool) :
    perfExecOp dispatch s (.wgmma format aTile bDesc acc token out handler) uniform =
      forceElse (s, .elseCell handler)
        (evaluateWgmma s format aTile bDesc acc token handler) := rfl

theorem perfExecOp_pipe_eq (dispatch : AccelDispatchState) (s : PerfState)
    (producers consumers stages handler : Nat) (uniform : Bool) :
    perfExecOp dispatch s (.warpSplit producers consumers stages handler) uniform =
      forceElse (s, .elseCell handler)
        (evaluatePipe s producers consumers stages handler) := rfl

/-- A subgroup step that does not refuse reads only free slots. -/
theorem evaluateSubgroup_readFree (s : PerfState) (path : List BranchCondition)
    (op : PerfSubgroupOp) (x pred lane handler : Nat) (next : PerfState)
    (result : PerfCellResult) :
    evaluateSubgroup s path op x pred lane handler = some (next, result) →
    result.channel = none →
    s.pending.contains x = false ∧ s.pending.contains pred = false := by
  intro heval hchan
  by_cases hcond : (subgroupPathAdmissible path = true ∧ s.group.lanes ≠ [] ∧
      s.pending.contains x = false ∧ s.pending.contains pred = false)
  · rw [evaluateSubgroup, if_pos hcond] at heval
    cases hsub : subgroupValue op s x pred lane with
    | none =>
        simp only [hsub] at heval
        cases heval
        simp only [PerfCellResult.channel] at hchan
        cases hchan
    | some vs =>
        simp only [hsub] at heval
        cases heval
        exact ⟨hcond.2.2.1, hcond.2.2.2⟩
  · rw [evaluateSubgroup, if_neg hcond] at heval
    cases heval
    simp only [PerfCellResult.channel] at hchan
    cases hchan

/-- A fused multiply-add step that does not refuse reads only free slots. -/
theorem evaluateFma_readFree (s : PerfState) (a b c handler : Nat)
    (next : PerfState) (result : PerfCellResult) :
    evaluateFma s a b c handler = some (next, result) →
    result.channel = none →
    s.pending.contains a = false ∧ s.pending.contains b = false ∧
      s.pending.contains c = false := by
  intro heval hchan
  by_cases hcond : (s.pending.contains a = false ∧ s.pending.contains b = false ∧
      s.pending.contains c = false)
  · rw [evaluateFma, if_pos hcond] at heval
    cases heval
    exact hcond
  · rw [evaluateFma, if_neg hcond] at heval
    cases heval
    simp only [PerfCellResult.channel] at hchan
    cases hchan

/-- An issued copy reads only a free source. -/
theorem evaluateCopy_readFree (s : PerfState) (src dst token handler : Nat)
    (next : PerfState) (result : PerfCellResult) :
    evaluateCopy s src dst token handler = some (next, result) →
    result.channel = none → s.pending.contains src = false := by
  intro heval hchan
  by_cases hcond : copyAdmissible s src dst token = false
  · rw [evaluateCopy, if_pos hcond] at heval
    cases heval
    simp only [PerfCellResult.channel] at hchan
    cases hchan
  · rw [evaluateCopy, if_neg hcond] at heval
    cases heval
    have hadm : copyAdmissible s src dst token = true :=
      eq_true_of_ne_false hcond
    exact ((copyAdmissible_iff s src dst token).1 hadm).2.2.1

/-- An issued matrix operation reads only free tiles. -/
theorem evaluateWgmma_readFree (s : PerfState) (format : MmaFormat)
    (aTile bDesc acc token handler : Nat) (next : PerfState)
    (result : PerfCellResult) :
    evaluateWgmma s format aTile bDesc acc token handler = some (next, result) →
    result.channel = none →
    s.pending.contains aTile = false ∧ s.pending.contains bDesc = false := by
  intro heval hchan
  by_cases hcond : wgmmaAdmissible s format aTile bDesc acc token = false
  · rw [evaluateWgmma, if_pos hcond] at heval
    cases heval
    simp only [PerfCellResult.channel] at hchan
    cases hchan
  · rw [evaluateWgmma, if_neg hcond] at heval
    cases heval
    have hadm : wgmmaAdmissible s format aTile bDesc acc token = true :=
      eq_true_of_ne_false hcond
    have h := (wgmmaAdmissible_iff s format aTile bDesc acc token).1 hadm
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- A shared-buffer step that does not refuse reads only a free buffer. -/
theorem evaluateClusterShared_readFree (s : PerfState) (buf rank handler : Nat)
    (next : PerfState) (result : PerfCellResult) :
    evaluateClusterShared s buf rank handler = some (next, result) →
    result.channel = none → s.pending.contains buf = false := by
  intro heval hchan
  by_cases hcond : clusterSharedAdmissible s buf rank = true
  · rw [evaluateClusterShared, if_pos hcond] at heval
    cases heval
    exact ((clusterSharedAdmissible_iff s buf rank).1 hcond).2.2
  · rw [evaluateClusterShared, if_neg hcond] at heval
    cases heval
    simp only [PerfCellResult.channel] at hchan
    cases hchan

/-- A jointly executed reduction over free slots folds the lane values in
    lane order. -/
theorem evaluateSubgroup_reduceFold (s : PerfState) (rop : PerfReduceOp)
    (x pred lane handler : Nat) :
    s.group.lanes ≠ [] → s.pending.contains x = false →
    s.pending.contains pred = false →
    evaluateSubgroup s [] (.reduce rop) x pred lane handler =
      some (s, .values [reduceResult rop (s.laneVals x) s.group.lanes]) := by
  intro hne hfreeX hfreePred
  have hcond : (subgroupPathAdmissible [] = true ∧ s.group.lanes ≠ [] ∧
      s.pending.contains x = false ∧ s.pending.contains pred = false) :=
    ⟨rfl, hne, hfreeX, hfreePred⟩
  rw [evaluateSubgroup, if_pos hcond]
  simp only [subgroupValue]

/-- A jointly executed scan over free slots lists every prefix in lane
    order. -/
theorem evaluateSubgroup_scanFold (s : PerfState) (rop : PerfReduceOp)
    (x pred lane handler : Nat) :
    s.group.lanes ≠ [] → s.pending.contains x = false →
    s.pending.contains pred = false →
    evaluateSubgroup s [] (.scan rop) x pred lane handler =
      some (s, .values (scanResult rop (s.laneVals x) s.group.lanes)) := by
  intro hne hfreeX hfreePred
  have hcond : (subgroupPathAdmissible [] = true ∧ s.group.lanes ≠ [] ∧
      s.pending.contains x = false ∧ s.pending.contains pred = false) :=
    ⟨rfl, hne, hfreeX, hfreePred⟩
  rw [evaluateSubgroup, if_pos hcond]
  simp only [subgroupValue]

/-- Every evaluator preserves the group count of the running grid. -/
theorem evaluateSubgroup_groupCount (s : PerfState) (path : List BranchCondition)
    (op : PerfSubgroupOp) (x pred lane handler : Nat) (next : PerfState)
    (result : PerfCellResult) :
    evaluateSubgroup s path op x pred lane handler = some (next, result) →
    next.groupCount = s.groupCount := by
  intro heval
  unfold evaluateSubgroup at heval
  split at heval
  · split at heval
    · cases heval; rfl
    · cases heval; rfl
  · cases heval; rfl

theorem evaluateFma_groupCount (s : PerfState) (a b c handler : Nat)
    (next : PerfState) (result : PerfCellResult) :
    evaluateFma s a b c handler = some (next, result) →
    next.groupCount = s.groupCount := by
  intro heval
  unfold evaluateFma at heval
  split at heval
  · cases heval; rfl
  · cases heval; rfl

theorem evaluateCopy_groupCount (s : PerfState) (src dst token handler : Nat)
    (next : PerfState) (result : PerfCellResult) :
    evaluateCopy s src dst token handler = some (next, result) →
    next.groupCount = s.groupCount := by
  intro heval
  unfold evaluateCopy at heval
  split at heval
  · cases heval; rfl
  · cases heval; rfl

theorem evaluateWait_groupCount (s : PerfState) (token handler : Nat)
    (next : PerfState) (result : PerfCellResult) :
    evaluateWait s token handler = some (next, result) →
    next.groupCount = s.groupCount := by
  intro heval
  unfold evaluateWait at heval
  split at heval
  · cases heval; rfl
  · split at heval
    · cases heval; rfl
    · split at heval
      · cases heval; rfl
      · cases heval; rfl

theorem evaluateCluster_groupCount (s : PerfState) (path : List BranchCondition)
    (op : PerfClusterOp) (buf out handler : Nat) (next : PerfState)
    (result : PerfCellResult) :
    (match op with
      | .barrier => evaluateClusterBarrier s path handler
      | .rank => evaluateClusterRank s (s.scalars buf) handler
      | .shared => evaluateClusterShared s buf (s.scalars out) handler) =
        some (next, result) →
    next.groupCount = s.groupCount := by
  intro heval
  cases op with
  | barrier =>
      have heval' : evaluateClusterBarrier s path handler =
          some (next, result) := heval
      unfold evaluateClusterBarrier at heval'
      split at heval'
      · cases heval'; rfl
      · cases heval'; rfl
  | rank =>
      have heval' : evaluateClusterRank s (s.scalars buf) handler =
          some (next, result) := heval
      unfold evaluateClusterRank at heval'
      split at heval'
      · cases heval'; rfl
      · cases heval'; rfl
  | shared =>
      have heval' : evaluateClusterShared s buf (s.scalars out) handler =
          some (next, result) := heval
      unfold evaluateClusterShared at heval'
      split at heval'
      · cases heval'; rfl
      · cases heval'; rfl

theorem evaluateGrid_groupCount (dispatch : AccelDispatchState) (s : PerfState)
    (handler : Nat) (next : PerfState) (result : PerfCellResult) :
    evaluateGridBarrier dispatch s handler = some (next, result) →
    next.groupCount = s.groupCount := by
  intro heval
  unfold evaluateGridBarrier at heval
  split at heval
  · cases heval; rfl
  · cases heval; rfl

theorem evaluateWgmma_groupCount (s : PerfState) (format : MmaFormat)
    (aTile bDesc acc token handler : Nat) (next : PerfState)
    (result : PerfCellResult) :
    evaluateWgmma s format aTile bDesc acc token handler = some (next, result) →
    next.groupCount = s.groupCount := by
  intro heval
  unfold evaluateWgmma at heval
  split at heval
  · cases heval; rfl
  · cases heval; rfl

theorem evaluatePipe_groupCount (s : PerfState)
    (producers consumers stages handler : Nat) (next : PerfState)
    (result : PerfCellResult) :
    evaluatePipe s producers consumers stages handler = some (next, result) →
    next.groupCount = s.groupCount := by
  intro heval
  unfold evaluatePipe at heval
  split at heval
  · cases heval; rfl
  · cases heval; rfl

/-- One body step preserves the group count. -/
theorem perfExecOp_groupCount (dispatch : AccelDispatchState) (s : PerfState)
    (instr : PerfCellInstruction) (uniform : Bool) :
    (perfExecOp dispatch s instr uniform).1.groupCount = s.groupCount := by
  cases instr with
  | subgroup o x pred lane out handler =>
      simp only [perfExecOp]
      by_cases huni : (!uniform) = true
      · rw [if_pos huni]
      · rw [if_neg huni]
        cases hev : evaluateSubgroup s [] o x pred lane handler with
        | none =>
            simp only [hev, forceElse_none]
        | some pr =>
            obtain ⟨next, result⟩ := pr
            simp only [hev, forceElse_some]
            exact evaluateSubgroup_groupCount s [] o x pred lane handler
              next result hev
  | fma a b c out handler =>
      simp only [perfExecOp]
      cases hev : evaluateFma s a b c handler with
      | none =>
          simp only [hev, forceElse_none]
          rfl
      | some pr =>
          obtain ⟨next, result⟩ := pr
          simp only [hev, forceElse_some]
          exact evaluateFma_groupCount s a b c handler next result hev
  | asyncCopy kind src dst token handler =>
      simp only [perfExecOp]
      cases hev : evaluateCopy s src dst token handler with
      | none =>
          simp only [hev, forceElse_none]
          rfl
      | some pr =>
          obtain ⟨next, result⟩ := pr
          simp only [hev, forceElse_some]
          exact evaluateCopy_groupCount s src dst token handler next result hev
  | asyncWait token handler =>
      simp only [perfExecOp]
      cases hev : evaluateWait s token handler with
      | none =>
          simp only [hev, forceElse_none]
          rfl
      | some pr =>
          obtain ⟨next, result⟩ := pr
          simp only [hev, forceElse_some]
          exact evaluateWait_groupCount s token handler next result hev
  | cluster op buf out handler =>
      simp only [perfExecOp]
      cases op with
      | barrier =>
          by_cases huni : (!uniform) = true
          · rw [if_pos huni]
            rfl
          · rw [if_neg huni]
            cases hev : evaluateClusterBarrier s [] handler with
            | none =>
                simp only [hev, forceElse_none]
                rfl
            | some pr =>
            obtain ⟨next, result⟩ := pr
                simp only [hev, forceElse_some]
                exact evaluateCluster_groupCount s [] .barrier buf out
                  handler next result hev
      | rank =>
          cases hev : evaluateClusterRank s (s.scalars buf) handler with
          | none =>
              simp only [hev, forceElse_none]
              rfl
          | some pr =>
            obtain ⟨next, result⟩ := pr
              simp only [hev, forceElse_some]
              exact evaluateCluster_groupCount s [] .rank buf out
                handler next result hev
      | shared =>
          cases hev : evaluateClusterShared s buf (s.scalars out) handler with
          | none =>
              simp only [hev, forceElse_none]
              rfl
          | some pr =>
            obtain ⟨next, result⟩ := pr
              simp only [hev, forceElse_some]
              exact evaluateCluster_groupCount s [] .shared buf out
                handler next result hev
  | gridBarrier handler =>
      simp only [perfExecOp]
      cases hev : evaluateGridBarrier dispatch s handler with
      | none =>
          simp only [hev, forceElse_none]
          rfl
      | some pr =>
          obtain ⟨next, result⟩ := pr
          simp only [hev, forceElse_some]
          exact evaluateGrid_groupCount dispatch s handler next result hev
  | wgmma format aTile bDesc acc token out handler =>
      simp only [perfExecOp]
      cases hev : evaluateWgmma s format aTile bDesc acc token handler with
      | none =>
          simp only [hev, forceElse_none]
          rfl
      | some pr =>
          obtain ⟨next, result⟩ := pr
          simp only [hev, forceElse_some]
          exact evaluateWgmma_groupCount s format aTile bDesc acc token
            handler next result hev
  | warpSplit producers consumers stages handler =>
      simp only [perfExecOp]
      cases hev : evaluatePipe s producers consumers stages handler with
      | none =>
          simp only [hev, forceElse_none]
          rfl
      | some pr =>
          obtain ⟨next, result⟩ := pr
          simp only [hev, forceElse_some]
          exact evaluatePipe_groupCount s producers consumers stages handler
            next result hev

theorem perfExecOp_readFree (dispatch : AccelDispatchState) (s : PerfState)
    (instr : PerfCellInstruction) (uniform : Bool) (next : PerfState)
    (result : PerfCellResult) :
    perfExecOp dispatch s instr uniform = (next, result) →
    result.channel = none →
    ∀ buf ∈ perfOpReads instr, s.pending.contains buf = false := by
  intro heval hchan buf hbuf
  cases instr with
  | subgroup o x pred lane out handler =>
      simp only [perfExecOp] at heval
      simp only [perfOpReads, List.mem_cons, List.mem_singleton] at hbuf
      by_cases huni : ((!uniform) = true)
      · rw [if_pos huni] at heval
        cases hev : evaluateSubgroup s [] o x pred lane handler with
        | none =>
            simp only [hev, forceElse_none] at heval
            have hr : result = PerfCellResult.elseCell handler :=
              congrArg (fun p : PerfState × PerfCellResult => p.2) heval
            rw [hr] at hchan
            simp only [PerfCellResult.channel] at hchan
            cases hchan
        | some pr =>
            obtain ⟨next', result'⟩ := pr
            simp only [hev, forceElse_some] at heval
            have heq : result = result' := congrArg (fun p : PerfState × PerfCellResult => p.2) heval
            rw [heq] at hchan
            have hfree := evaluateSubgroup_readFree s [] o x pred lane handler
              next' result' hev hchan
            rcases hbuf with rfl | rfl
            · exact hfree.1
            · exact hfree.2
      · rw [if_neg huni] at heval
        have hr : result = PerfCellResult.elseCell handler :=
          congrArg (fun p : PerfState × PerfCellResult => p.2) heval
        rw [hr] at hchan
        simp only [PerfCellResult.channel] at hchan
        cases hchan
  | fma a b c out handler =>
      simp only [perfExecOp] at heval
      simp only [perfOpReads, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false] at hbuf
      cases hev : evaluateFma s a b c handler with
      | none =>
          simp only [hev, forceElse_none] at heval
          cases heval
          simp only [PerfCellResult.channel] at hchan
          cases hchan
      | some pr =>
          rcases pr with ⟨next', result'⟩
          simp only [hev, forceElse_some] at heval
          cases heval
          have hfree := evaluateFma_readFree s a b c handler next' result'
            hev hchan
          rcases hbuf with rfl | rfl | rfl
          · exact hfree.1
          · exact hfree.2.1
          · exact hfree.2.2
  | asyncCopy kind src dst token handler =>
      simp only [perfExecOp] at heval
      simp only [perfOpReads, List.mem_singleton] at hbuf
      subst hbuf
      cases hev : evaluateCopy s src dst token handler with
      | none =>
          simp only [hev, forceElse_none] at heval
          cases heval
          simp only [PerfCellResult.channel] at hchan
          cases hchan
      | some pr =>
          rcases pr with ⟨next', result'⟩
          simp only [hev, forceElse_some] at heval
          cases heval
          exact evaluateCopy_readFree s src dst token handler next' result'
            hev hchan
  | asyncWait token handler =>
      simp only [perfExecOp, perfOpReads, List.not_mem_nil] at heval hbuf
  | cluster op buf out handler =>
      simp only [perfExecOp] at heval
      cases op with
      | barrier =>
          simp only [perfOpReads, List.not_mem_nil] at hbuf
        | rank =>
          simp only [perfOpReads, List.not_mem_nil] at hbuf
        | shared =>
          simp only [perfOpReads, List.mem_singleton] at hbuf
          subst hbuf
          cases hev : evaluateClusterShared s buf (s.scalars out) handler with
          | none =>
              simp only [hev, forceElse_none] at heval
              cases heval
              simp only [PerfCellResult.channel] at hchan
              cases hchan
          | some pr =>
              rcases pr with ⟨next', result'⟩
              simp only [hev, forceElse_some] at heval
              cases heval
              exact evaluateClusterShared_readFree s buf (s.scalars out)
                handler next' result' hev hchan
  | gridBarrier handler =>
      simp only [perfExecOp, perfOpReads, List.not_mem_nil] at heval hbuf
  | wgmma format aTile bDesc acc token out handler =>
      simp only [perfExecOp] at heval
      simp only [perfOpReads, List.mem_cons, List.mem_singleton] at hbuf
      cases hev : evaluateWgmma s format aTile bDesc acc token handler with
      | none =>
          simp only [hev, forceElse_none] at heval
          cases heval
          simp only [PerfCellResult.channel] at hchan
          cases hchan
      | some pr =>
          rcases pr with ⟨next', result'⟩
          simp only [hev, forceElse_some] at heval
          cases heval
          have hfree := evaluateWgmma_readFree s format aTile bDesc acc token
            handler next' result' hev hchan
          rcases hbuf with rfl | rfl
          · exact hfree.1
          · exact hfree.2
  | warpSplit producers consumers stages handler =>
      simp only [perfExecOp, perfOpReads, List.not_mem_nil] at heval hbuf

end Gabbro.Core.Ast.LowLevel.PerfCells

/-- Temporary probe: does obtain work on pairs here. -/
theorem perfObtainProbe (p : Nat × Nat) : p.1 = p.1 := by
  obtain ⟨a, b⟩ := p
  rfl
