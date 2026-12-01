module

public import Core.Ast.LowLevel.Accel.PerfCells.Obligations
public import Core.Ast.LowLevel.Accel.Proofs.Subgroup

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog

theorem perfCell_print : PerfCellPrintAussage := by
  intro form tree
  exact perfCell_production_print tree

theorem perfCell_elaborate : PerfCellElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | subgroup op x pred lane out elseHandler =>
      cases hx : scope.slot x with
      | none =>
          simp only [elaboratePerfCell, hx] at helab
          cases helab
      | some x' =>
          cases hp : scope.slot pred with
          | none =>
              simp only [elaboratePerfCell, hx, hp] at helab
              cases helab
          | some pred' =>
              cases hl : scope.slot lane with
              | none =>
                  simp only [elaboratePerfCell, hx, hp, hl] at helab
                  cases helab
              | some lane' =>
                  cases ho : scope.slot out with
                  | none =>
                      simp only [elaboratePerfCell, hx, hp, hl, ho] at helab
                      cases helab
                  | some out' =>
                      cases hh : scope.handler elseHandler with
                      | none =>
                          simp only [elaboratePerfCell, hx, hp, hl, ho, hh] at helab
                          cases helab
                      | some h =>
                          simp only [elaboratePerfCell, hx, hp, hl, ho, hh] at helab
                          cases helab
                          exact ⟨x', pred', lane', out', h, hx, hp, hl, ho, hh, rfl⟩
  | fma a b c out elseHandler =>
      cases ha : scope.slot a with
      | none =>
          simp only [elaboratePerfCell, ha] at helab
          cases helab
      | some a' =>
          cases hb : scope.slot b with
          | none =>
              simp only [elaboratePerfCell, ha, hb] at helab
              cases helab
          | some b' =>
              cases hc : scope.slot c with
              | none =>
                  simp only [elaboratePerfCell, ha, hb, hc] at helab
                  cases helab
              | some c' =>
                  cases ho : scope.slot out with
                  | none =>
                      simp only [elaboratePerfCell, ha, hb, hc, ho] at helab
                      cases helab
                  | some out' =>
                      cases hh : scope.handler elseHandler with
                      | none =>
                          simp only [elaboratePerfCell, ha, hb, hc, ho, hh] at helab
                          cases helab
                      | some h =>
                          simp only [elaboratePerfCell, ha, hb, hc, ho, hh] at helab
                          cases helab
                          exact ⟨a', b', c', out', h, ha, hb, hc, ho, hh, rfl⟩
  | asyncCopy kind src dst token elseHandler =>
      cases hs : scope.slot src with
      | none =>
          simp only [elaboratePerfCell, hs] at helab
          cases helab
      | some src' =>
          cases hd : scope.slot dst with
          | none =>
              simp only [elaboratePerfCell, hs, hd] at helab
              cases helab
          | some dst' =>
              cases ht : scope.token token with
              | none =>
                  simp only [elaboratePerfCell, hs, hd, ht] at helab
                  cases helab
              | some token' =>
                  cases hh : scope.handler elseHandler with
                  | none =>
                      simp only [elaboratePerfCell, hs, hd, ht, hh] at helab
                      cases helab
                  | some h =>
                      simp only [elaboratePerfCell, hs, hd, ht, hh] at helab
                      cases helab
                      exact ⟨src', dst', token', h, hs, hd, ht, hh, rfl⟩
  | asyncWait token elseHandler =>
      cases ht : scope.token token with
      | none =>
          simp only [elaboratePerfCell, ht] at helab
          cases helab
      | some token' =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaboratePerfCell, ht, hh] at helab
              cases helab
          | some h =>
              simp only [elaboratePerfCell, ht, hh] at helab
              cases helab
              exact ⟨token', h, ht, hh, rfl⟩
  | cluster op buf out elseHandler =>
      cases hb : scope.slot buf with
      | none =>
          simp only [elaboratePerfCell, hb] at helab
          cases helab
      | some buf' =>
          cases ho : scope.slot out with
          | none =>
              simp only [elaboratePerfCell, hb, ho] at helab
              cases helab
          | some out' =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaboratePerfCell, hb, ho, hh] at helab
                  cases helab
              | some h =>
                  simp only [elaboratePerfCell, hb, ho, hh] at helab
                  cases helab
                  exact ⟨buf', out', h, hb, ho, hh, rfl⟩
  | gridBarrier elseHandler =>
      cases hh : scope.handler elseHandler with
      | none =>
          simp only [elaboratePerfCell, hh] at helab
          cases helab
      | some h =>
          simp only [elaboratePerfCell, hh] at helab
          cases helab
          exact ⟨h, hh, rfl⟩
  | wgmma format aTile bDesc acc token out elseHandler =>
      cases ha : scope.slot aTile with
      | none =>
          simp only [elaboratePerfCell, ha] at helab
          cases helab
      | some aTile' =>
          cases hb : scope.slot bDesc with
          | none =>
              simp only [elaboratePerfCell, ha, hb] at helab
              cases helab
          | some bDesc' =>
              cases hc : scope.slot acc with
              | none =>
                  simp only [elaboratePerfCell, ha, hb, hc] at helab
                  cases helab
              | some acc' =>
                  cases ht : scope.token token with
                  | none =>
                      simp only [elaboratePerfCell, ha, hb, hc, ht] at helab
                      cases helab
                  | some token' =>
                      cases ho : scope.slot out with
                      | none =>
                          simp only [elaboratePerfCell, ha, hb, hc, ht, ho] at helab
                          cases helab
                      | some out' =>
                          cases hh : scope.handler elseHandler with
                      | none =>
                          simp only [elaboratePerfCell, ha, hb, hc, ht, ho, hh,
                            Option.bind_some, Option.bind_none] at helab
                          cases helab
                          | some h =>
                              simp only [elaboratePerfCell, ha, hb, hc, ht, ho,
                                hh] at helab
                              cases helab
                              exact ⟨aTile', bDesc', acc', token', out', h,
                                ha, hb, hc, ht, ho, hh, rfl⟩
  | warpSplit producers consumers stages elseHandler =>
      cases hh : scope.handler elseHandler with
      | none =>
          simp only [elaboratePerfCell, hh] at helab
          cases helab
      | some h =>
          simp only [elaboratePerfCell, hh] at helab
          cases helab
          exact ⟨h, hh, rfl⟩

theorem perfKernel_costRefusal : ∀ kernel : PerfKernel, kernel.costBound = none →
    perfKernelDecision kernel = .refused .missingCostBound := by
  intro kernel missing
  simp only [perfKernelDecision, missing]

theorem perfKernel_fastMathRefusal : ∀ kernel : PerfKernel, kernel.fastMath = true →
    kernel.costBound ≠ none →
    perfKernelDecision kernel = .refused .fastMath := by
  intro kernel fastMath hasBound
  cases hcb : kernel.costBound with
  | none => exact (hasBound hcb).elim
  | some bound => simp only [perfKernelDecision, hcb, fastMath, if_true]

theorem perfKernel_accept : ∀ kernel : PerfKernel, kernel.fastMath = false →
    0 < kernel.gridSize → 0 < kernel.groupSize →
    kernel.groupSize ≤ kernel.gridSize → 0 < kernel.clusterSize →
    kernel.clusterSize ≤ kernel.gridSize →
    kernel.costBound ≠ none →
    ∃ accepted, perfKernelDecision kernel = .accepted accepted := by
  intro kernel noFast gridPositive groupPositive ordered clusterPositive
    clusterOrdered hasBound
  cases hcb : kernel.costBound with
  | none => exact (hasBound hcb).elim
  | some bound =>
      refine ⟨kernel, ?_⟩
      simp only [perfKernelDecision, hcb, noFast, Bool.false_eq_true, if_false]
      rw [if_pos ⟨gridPositive, groupPositive, ordered, clusterPositive,
        clusterOrdered⟩]

theorem perfSubgroup_pure : PerfSubgroupPureAussage := by
  intro s s' path op x pred lane handler hlanes hvals hflags hscal
  have hred : laneValues (s.laneVals x) s'.lanes =
      laneValues (s'.laneVals x) s'.lanes :=
    laneAgreement _ _ _ (fun l _ => hvals l)
  have hmap : s'.lanes.map (fun l => flagAt (s.laneVals pred) l) =
      s'.lanes.map (fun l => flagAt (s'.laneVals pred) l) := by
    apply List.map_congr_left
    intro l hl
    have hl' : l ∈ s.lanes := by rw [hlanes]; exact hl
    simp only [flagAt, hflags l hl']
  have hmatch : s'.lanes.map
        (fun l => s.laneVals x l == s.laneVals x (s'.scalars lane)) =
      s'.lanes.map
        (fun l => s'.laneVals x l == s'.laneVals x (s'.scalars lane)) := by
    apply List.map_congr_left
    intro l hl
    simp only [hvals l, hvals (s'.scalars lane)]
  simp only [subgroupValue, hlanes, hscal]
  cases op with
  | reduce rop =>
      simp only [reduceResult]
      rw [hred]
  | scan rop =>
      simp only [scanResult]
      rw [hred]
  | ballot =>
      simp only [ballotResult]
      rw [hmap]
  | all =>
      have hvote : voteAllResult (s.laneVals pred) s'.lanes =
          voteAllResult (s'.laneVals pred) s'.lanes := by
        simp only [voteAllResult, hmap]
      simp only [hvote]
  | any =>
      have hvote : voteAnyResult (s.laneVals pred) s'.lanes =
          voteAnyResult (s'.laneVals pred) s'.lanes := by
        simp only [voteAnyResult, hmap]
      simp only [hvote]
  | matchValues =>
      simp only [matchResult]
      rw [hmatch]
  | broadcast =>
      simp only [broadcastResult]
      rw [valueAtLaneCongr s'.lanes (s.laneVals x) (s'.laneVals x)
        (s'.scalars lane) (fun l _ => hvals l)]
  | shuffle =>
      simp only [broadcastResult]
      rw [valueAtLaneCongr s'.lanes (s.laneVals x) (s'.laneVals x)
        (s'.scalars lane) (fun l _ => hvals l)]

theorem perfSubgroup_convergent : PerfSubgroupConvergentAussage := by
  intro s path op x pred lane handler h
  have hd : uniformPathDecide path = false := uniformPathDecide_false_of_member h
  have hc : ¬ (subgroupPathAdmissible path = true ∧ s.lanes ≠ []) := by
    intro hc
    rcases hc with ⟨hc1, _⟩
    simp only [subgroupPathAdmissible, hd, Bool.false_eq_true] at hc1
  rw [evaluateSubgroup, if_neg hc]

theorem perfCopy_issue : (∀ (s : PerfState) (src dst token handler : Nat)
    (next : PerfState),
    copyAdmissible s src dst token = true →
    evaluateCopy s src dst token handler = some (next, .issued token dst) →
    dst ∈ next.pending ∧ next.pending.contains dst = true ∧
    readAdmissible next dst = false ∧
    (next.tokenDest.find? (fun p => p.1 == token)) = some (token, dst)) := by
  intro s src dst token handler next hadm heval
  have hcond : ¬ copyAdmissible s src dst token = false := by
    rw [hadm]
    decide
  rw [evaluateCopy, if_neg hcond] at heval
  cases heval
  refine ⟨?_, ?_, ?_, ?_⟩
  · show dst ∈ (dst :: s.pending)
    exact List.mem_cons.mpr (Or.inl rfl)
  · show (dst :: s.pending).contains dst = true
    simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
  · have hnot : ¬ (s.buffers.contains dst = true ∧
        (dst :: s.pending).contains dst = false) := by
      intro h
      have hc : (dst :: s.pending).contains dst = true := by
        simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
      rw [hc] at h
      cases h.2
    exact decide_eq_false hnot
  · show (((token, dst) :: s.tokenDest).find? (fun p => p.1 == token)) =
        some (token, dst)
    simp only [List.find?_cons, beq_self_eq_true, if_true]

theorem perfCopy_readRefused : ∀ (s : PerfState) (buf : Nat),
    s.buffers.contains buf = true → s.pending.contains buf = true →
    readAdmissible s buf = false := by
  intro s buf hbuf hpend
  have hnot : ¬ (s.buffers.contains buf = true ∧
      s.pending.contains buf = false) := by
    intro h
    rw [hpend] at h
    cases h.2
  exact decide_eq_false hnot

theorem perfWait_release : ∀ (s : PerfState) (token handler dst : Nat)
    (next : PerfState),
    s.tokenDest.find? (fun p => p.1 == token) = some (token, dst) →
    (tokenArrive s token).tokens.find? (fun p => p.1 == token) =
      some (token, true) →
    evaluateWait (tokenArrive s token) token handler =
      some (next, .waited token dst) →
    next.pending.contains dst = false := by
  intro s token handler dst next hdest harr heval
  have hproj : (tokenArrive s token).tokenDest = s.tokenDest := rfl
  have hdestArr : (tokenArrive s token).tokenDest.find? (fun p => p.1 == token) =
      some (token, dst) := by
    rw [hproj]
    exact hdest
  simp only [evaluateWait, hdestArr, harr, eq_self_iff_true, if_true] at heval
  cases heval
  have hnot : dst ∉ (tokenArrive s token).pending.filter (fun b => b != dst) := by
    simp only [List.mem_filter, bne_self_eq_false, Bool.false_eq_true, and_false,
      not_false_eq_true]
  rw [List.contains_eq_mem]
  exact decide_eq_false hnot

theorem perfWait_unknown : ∀ (s : PerfState) (token handler : Nat),
    s.tokenDest.find? (fun p => p.1 == token) = none →
    evaluateWait s token handler = some (s, .elseCell handler) := by
  intro s token handler hdest
  simp only [evaluateWait, hdest]

theorem perfWait_pending : ∀ (s : PerfState) (token handler dst : Nat),
    s.tokenDest.find? (fun p => p.1 == token) = some (token, dst) →
    s.tokens.find? (fun p => p.1 == token) = some (token, false) →
    evaluateWait s token handler = some (s, .pending) := by
  intro s token handler dst hdest htok
  simp only [evaluateWait, hdest, htok, Bool.false_eq_true, if_false]

theorem perfCluster_barrierRefused : ∀ (s : PerfState)
    (path : List BranchCondition) (handler : Nat),
    (∃ condition ∈ path, condition.uniform = false) →
    evaluateClusterBarrier s path handler = some (s, .elseCell handler) := by
  intro s path handler h
  have hd : uniformPathDecide path = false := uniformPathDecide_false_of_member h
  have hc : ¬ clusterBarrierAdmissible path = true := by
    simp only [clusterBarrierAdmissible, hd, Bool.false_eq_true,
      not_false_eq_true]
  rw [evaluateClusterBarrier, if_neg hc]

theorem perfCluster_rank : ∀ (s : PerfState) (rank handler : Nat),
    rank < s.clusterSize →
    evaluateClusterRank s rank handler = some (s, .values [rank]) := by
  intro s rank handler hlt
  have hadm : clusterRankAdmissible s rank = true := by
    simp only [clusterRankAdmissible, decide_eq_true_eq, hlt]
  rw [evaluateClusterRank, if_pos hadm]

theorem perfCluster_shared : ∀ (s : PerfState) (buf rank handler : Nat),
    s.buffers.contains buf = true → rank < s.clusterSize →
    evaluateClusterShared s buf rank handler = some (s, .values [buf]) := by
  intro s buf rank handler hbuf hlt
  have hadm : clusterSharedAdmissible s buf rank = true := by
    simp only [clusterSharedAdmissible, decide_eq_true_eq]
    exact ⟨hbuf, hlt⟩
  rw [evaluateClusterShared, if_pos hadm]

theorem perfGrid_step : ∀ (s : PerfState) (handler : Nat) (next : PerfState),
    s.cooperative = true → s.groupCount ≤ s.residentGroups →
    evaluateGridBarrier s handler = some (next, .stepped) →
    next.pc = s.pc + 1 := by
  intro s handler next hcoop hres heval
  have hadm : gridBarrierAdmissible s = true :=
    (gridBarrierAdmissible_iff s).2 ⟨hcoop, hres⟩
  rw [evaluateGridBarrier, if_pos hadm] at heval
  cases heval
  rfl

theorem perfGrid_refused : ∀ (s : PerfState) (handler : Nat),
    (s.cooperative = false ∨ s.residentGroups < s.groupCount) →
    evaluateGridBarrier s handler = some (s, .elseCell handler) := by
  intro s handler hor
  have hne : ¬ gridBarrierAdmissible s = true := by
    intro ht
    obtain ⟨hcoop, hres⟩ := (gridBarrierAdmissible_iff s).1 ht
    rcases hor with h | h
    · rw [h] at hcoop
      cases hcoop
    · omega
  rw [evaluateGridBarrier, if_neg hne]

theorem perfWgmma_issue : ∀ (s : PerfState) (format : MmaFormat)
    (aTile bDesc acc token handler : Nat) (next : PerfState),
    s.formats.contains format = true → s.buffers.contains aTile = true →
    s.buffers.contains bDesc = true → s.buffers.contains acc = true →
    s.pending.contains acc = false → token = s.nextToken →
    evaluateWgmma s format aTile bDesc acc token handler =
      some (next, .issued token acc) →
    acc ∈ next.pending ∧ readAdmissible next acc = false := by
  intro s format aTile bDesc acc token handler next hfmt ha hb hacc hpend htok
    heval
  have hadm : wgmmaAdmissible s format aTile bDesc acc token = true :=
    (wgmmaAdmissible_iff s format aTile bDesc acc token).2
      ⟨hfmt, ha, hb, hacc, hpend, htok⟩
  have hcond : ¬ wgmmaAdmissible s format aTile bDesc acc token = false := by
    rw [hadm]
    decide
  rw [evaluateWgmma, if_neg hcond] at heval
  cases heval
  refine ⟨?_, ?_⟩
  · show acc ∈ (acc :: s.pending)
    exact List.mem_cons.mpr (Or.inl rfl)
  · have hnot : ¬ (s.buffers.contains acc = true ∧
        (acc :: s.pending).contains acc = false) := by
      intro h
      have hc : (acc :: s.pending).contains acc = true := by
        simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
      rw [hc] at h
      cases h.2
    exact decide_eq_false hnot

theorem perfWgmma_formatRefused : ∀ (s : PerfState) (format : MmaFormat)
    (aTile bDesc acc token handler : Nat),
    s.formats.contains format = false →
    evaluateWgmma s format aTile bDesc acc token handler =
      some (s, .elseCell handler) := by
  intro s format aTile bDesc acc token handler hfmt
  have hnot : ¬ (s.formats.contains format = true ∧
      s.buffers.contains aTile = true ∧ s.buffers.contains bDesc = true ∧
      s.buffers.contains acc = true ∧ s.pending.contains acc = false ∧
      token = s.nextToken) := by
    intro h
    rw [hfmt] at h
    cases h.1
  have hbad : wgmmaAdmissible s format aTile bDesc acc token = false :=
    decide_eq_false hnot
  rw [evaluateWgmma, if_pos hbad]

theorem perfPipe_step : ∀ (s : PerfState)
    (producers consumers stages handler : Nat) (next : PerfState),
    0 < producers → 0 < consumers → 0 < stages → stages ≤ s.maxStages →
    producers + consumers ≤ s.warpsPerGroup →
    evaluatePipe s producers consumers stages handler = some (next, .stepped) →
    (producers, consumers, stages) ∈ next.pipes := by
  intro s producers consumers stages handler next hp hc hs hst hpw heval
  have hadm : pipeAdmissible s producers consumers stages = true :=
    (pipeAdmissible_iff s producers consumers stages).2
      ⟨hp, hc, hs, hst, hpw⟩
  have hcond : ¬ pipeAdmissible s producers consumers stages = false := by
    rw [hadm]
    decide
  rw [evaluatePipe, if_neg hcond] at heval
  cases heval
  show (producers, consumers, stages) ∈
    ((producers, consumers, stages) :: s.pipes)
  exact List.mem_cons.mpr (Or.inl rfl)

theorem perfPipe_refused : ∀ (s : PerfState)
    (producers consumers stages handler : Nat),
    (producers = 0 ∨ consumers = 0 ∨ stages = 0 ∨
      s.maxStages < stages ∨ s.warpsPerGroup < producers + consumers) →
    evaluatePipe s producers consumers stages handler =
      some (s, .elseCell handler) := by
  intro s producers consumers stages handler hor
  have hnot : ¬ (0 < producers ∧ 0 < consumers ∧ 0 < stages ∧
      stages ≤ s.maxStages ∧ producers + consumers ≤ s.warpsPerGroup) := by
    intro hconj
    rcases hconj with ⟨hp, hc, hs, hst, hpw⟩
    rcases hor with h0 | h0 | h0 | hle | hle <;> omega
  have hbad : pipeAdmissible s producers consumers stages = false :=
    decide_eq_false hnot
  rw [evaluatePipe, if_pos hbad]

theorem perfCell_halts : ∀ (r : PerfCellResult), r.halts = false := by
  intro r
  rfl

theorem perfFma_eval : ∀ (s : PerfState) (a b c handler : Nat),
    evaluateFma s a b c handler =
      some (s, .values [fmaResult (s.scalars a) (s.scalars b) (s.scalars c)]) := by
  intro s a b c handler
  simp only [evaluateFma]

theorem perfFma_exact : ∀ (a b c : Nat), fmaResult a b c = a * b + c := by
  intro a b c
  rfl

theorem perfSingleton_reduceScan : ∀ (op : PerfReduceOp) (values : Nat → Nat)
    (lane : Nat),
    reduceResult op values [lane] = values lane ∧
    scanResult op values [lane] = [values lane] := by
  intro op values lane
  constructor
  · simp only [reduceResult, laneValues, List.foldl_nil]
  · simp only [scanResult, laneValues, scanGo]

theorem perfRow_vector : PerfRowVectorAussage := by
  intro op s x pred lane formats
  cases op <;> rfl

end Gabbro.Core.Ast.LowLevel.PerfCells
