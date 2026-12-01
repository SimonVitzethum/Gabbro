module

public import Core.Ast.LowLevel.Accel.PerfCells.Runs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- One body step preserves the group count. -/
theorem perfExecOp_groupCount (dispatch : AccelDispatchState) (s : PerfState)
    (instr : PerfCellInstruction) (uniform : Bool) :
    (perfExecOp dispatch s instr uniform).1.groupCount = s.groupCount := by
  cases instr with
  | subgroup o x pred lane out handler =>
      simp only [perfExecOp_subgroup_eq]
      by_cases huni : (!uniform) = true
      · rw [if_pos huni]
      · rw [if_neg huni]
        cases hev : evaluateSubgroup s [] o x pred lane handler with
        | none =>
            simp only [hev, forceElse_none]
        | some pr =>
            simp only [hev, forceElse_some]
            exact evaluateSubgroup_groupCount s [] o x pred lane handler
              pr.1 pr.2 hev
  | fma a b c out handler =>
      simp only [perfExecOp_fma_eq]
      cases hev : evaluateFma s a b c handler with
      | none =>
          simp only [hev, forceElse_none]
      | some pr =>
          simp only [hev, forceElse_some]
          exact evaluateFma_groupCount s a b c handler pr.1 pr.2 hev
  | asyncCopy kind src dst token handler =>
      simp only [perfExecOp_copy_eq]
      cases hev : evaluateCopy s src dst token handler with
      | none =>
          simp only [hev, forceElse_none]
      | some pr =>
          simp only [hev, forceElse_some]
          exact evaluateCopy_groupCount s src dst token handler pr.1 pr.2 hev
  | asyncWait token handler =>
      simp only [perfExecOp_wait_eq]
      cases hev : evaluateWait s token handler with
      | none =>
          simp only [hev, forceElse_none]
      | some pr =>
          simp only [hev, forceElse_some]
          exact evaluateWait_groupCount s token handler pr.1 pr.2 hev
  | cluster op cbuf cout handler =>
      cases op with
      | barrier =>
          simp only [perfExecOp_barrier_eq]
          by_cases huni : (!uniform) = true
          · rw [if_pos huni]
          · rw [if_neg huni]
            cases hev : evaluateClusterBarrier s [] handler with
            | none =>
                simp only [hev, forceElse_none]
            | some pr =>
                simp only [hev, forceElse_some]
                exact evaluateCluster_groupCount s [] .barrier cbuf cout
                  handler pr.1 pr.2 hev
      | rank =>
          simp only [perfExecOp_rank_eq]
          cases hev : evaluateClusterRank s (s.scalars cbuf) handler with
          | none =>
              simp only [hev, forceElse_none]
          | some pr =>
              simp only [hev, forceElse_some]
              exact evaluateCluster_groupCount s [] .rank cbuf cout
                handler pr.1 pr.2 hev
      | shared =>
          simp only [perfExecOp_shared_eq]
          cases hev : evaluateClusterShared s cbuf (s.scalars cout)
              handler with
          | none =>
              simp only [hev, forceElse_none]
          | some pr =>
              simp only [hev, forceElse_some]
              exact evaluateCluster_groupCount s [] .shared cbuf cout
                handler pr.1 pr.2 hev
  | gridBarrier handler =>
      simp only [perfExecOp_grid_eq]
      cases hev : evaluateGridBarrier dispatch s handler with
      | none =>
          simp only [hev, forceElse_none]
      | some pr =>
          simp only [hev, forceElse_some]
          exact evaluateGrid_groupCount dispatch s handler pr.1 pr.2 hev
  | wgmma format aTile bDesc acc token out handler =>
      simp only [perfExecOp_wgmma_eq]
      cases hev : evaluateWgmma s format aTile bDesc acc token handler with
      | none =>
          simp only [hev, forceElse_none]
      | some pr =>
          simp only [hev, forceElse_some]
          exact evaluateWgmma_groupCount s format aTile bDesc acc token
            handler pr.1 pr.2 hev
  | warpSplit producers consumers stages handler =>
      simp only [perfExecOp_pipe_eq]
      cases hev : evaluatePipe s producers consumers stages handler with
      | none =>
          simp only [hev, forceElse_none]
      | some pr =>
          simp only [hev, forceElse_some]
          exact evaluatePipe_groupCount s producers consumers stages handler
            pr.1 pr.2 hev

/-- One body step that does not refuse reads only free slots. -/
theorem perfExecOp_readFree (dispatch : AccelDispatchState) (s : PerfState)
    (instr : PerfCellInstruction) (uniform : Bool) (next : PerfState)
    (result : PerfCellResult) :
    perfExecOp dispatch s instr uniform = (next, result) →
    result.channel = none →
    ∀ buf ∈ perfOpReads instr, s.pending.contains buf = false := by
  intro heval hchan buf hbuf
  cases instr with
  | subgroup o x pred lane out handler =>
      simp only [perfExecOp_subgroup_eq] at heval
      simp only [perfOpReads, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false] at hbuf
      by_cases huni : ((!uniform) = true)
      · rw [if_pos huni] at heval
        have hr : result = PerfCellResult.elseCell handler :=
          (congrArg (fun p : PerfState × PerfCellResult => p.2) heval).symm
        rw [hr] at hchan
        simp only [PerfCellResult.channel] at hchan
        cases hchan
      · rw [if_neg huni] at heval
        cases hev : evaluateSubgroup s [] o x pred lane handler with
        | none =>
            simp only [hev, forceElse_none] at heval
            have hr : result = PerfCellResult.elseCell handler :=
              (congrArg (fun p : PerfState × PerfCellResult => p.2)
                heval).symm
            rw [hr] at hchan
            simp only [PerfCellResult.channel] at hchan
            cases hchan
        | some pr =>
            simp only [hev, forceElse_some] at heval
            have hr : result = pr.2 :=
              (congrArg (fun p : PerfState × PerfCellResult => p.2)
                heval).symm
            rw [hr] at hchan
            have hfree := evaluateSubgroup_readFree s [] o x pred lane
              handler pr.1 pr.2 hev hchan
            rcases hbuf with rfl | rfl
            · exact hfree.1
            · exact hfree.2
  | fma a b c out handler =>
      simp only [perfExecOp_fma_eq] at heval
      simp only [perfOpReads, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false] at hbuf
      cases hev : evaluateFma s a b c handler with
      | none =>
          simp only [hev, forceElse_none] at heval
          have hr : result = PerfCellResult.elseCell handler :=
            (congrArg (fun p : PerfState × PerfCellResult => p.2) heval).symm
          rw [hr] at hchan
          simp only [PerfCellResult.channel] at hchan
          cases hchan
      | some pr =>
          simp only [hev, forceElse_some] at heval
          have hr : result = pr.2 :=
            (congrArg (fun p : PerfState × PerfCellResult => p.2) heval).symm
          rw [hr] at hchan
          have hfree := evaluateFma_readFree s a b c handler pr.1 pr.2
            hev hchan
          rcases hbuf with rfl | rfl | rfl
          · exact hfree.1
          · exact hfree.2.1
          · exact hfree.2.2
  | asyncCopy kind src dst token handler =>
      simp only [perfExecOp_copy_eq] at heval
      cases hev : evaluateCopy s src dst token handler with
      | none =>
          simp only [hev, forceElse_none] at heval
          have hr : result = PerfCellResult.elseCell handler :=
            (congrArg (fun p : PerfState × PerfCellResult => p.2) heval).symm
          rw [hr] at hchan
          simp only [PerfCellResult.channel] at hchan
          cases hchan
      | some pr =>
          simp only [hev, forceElse_some] at heval
          have hr : result = pr.2 :=
            (congrArg (fun p : PerfState × PerfCellResult => p.2) heval).symm
          rw [hr] at hchan
          simp only [perfOpReads, List.mem_singleton] at hbuf
          rw [hbuf]
          exact evaluateCopy_readFree s src dst token handler pr.1 pr.2
            hev hchan
  | asyncWait token handler =>
      simp only [perfOpReads] at hbuf
      exact (List.not_mem_nil hbuf).elim
  | cluster op cbuf cout handler =>
      cases op with
      | barrier =>
          simp only [perfOpReads] at hbuf
          exact (List.not_mem_nil hbuf).elim
      | rank =>
          simp only [perfOpReads] at hbuf
          exact (List.not_mem_nil hbuf).elim
      | shared =>
          simp only [perfExecOp_shared_eq] at heval
          cases hev : evaluateClusterShared s cbuf (s.scalars cout)
              handler with
          | none =>
              simp only [hev, forceElse_none] at heval
              have hr : result = PerfCellResult.elseCell handler :=
                (congrArg (fun p : PerfState × PerfCellResult => p.2)
                  heval).symm
              rw [hr] at hchan
              simp only [PerfCellResult.channel] at hchan
              cases hchan
          | some pr =>
              simp only [hev, forceElse_some] at heval
              have hr : result = pr.2 :=
                (congrArg (fun p : PerfState × PerfCellResult => p.2)
                  heval).symm
              rw [hr] at hchan
              simp only [perfOpReads, List.mem_singleton] at hbuf
              rw [hbuf]
              exact evaluateClusterShared_readFree s cbuf (s.scalars cout)
                handler pr.1 pr.2 hev hchan
  | gridBarrier handler =>
      simp only [perfOpReads] at hbuf
      exact (List.not_mem_nil hbuf).elim
  | wgmma format aTile bDesc acc token out handler =>
      simp only [perfExecOp_wgmma_eq] at heval
      simp only [perfOpReads, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false] at hbuf
      cases hev : evaluateWgmma s format aTile bDesc acc token handler with
      | none =>
          simp only [hev, forceElse_none] at heval
          have hr : result = PerfCellResult.elseCell handler :=
            (congrArg (fun p : PerfState × PerfCellResult => p.2) heval).symm
          rw [hr] at hchan
          simp only [PerfCellResult.channel] at hchan
          cases hchan
      | some pr =>
          simp only [hev, forceElse_some] at heval
          have hr : result = pr.2 :=
            (congrArg (fun p : PerfState × PerfCellResult => p.2) heval).symm
          rw [hr] at hchan
          have hfree := evaluateWgmma_readFree s format aTile bDesc acc
            token handler pr.1 pr.2 hev hchan
          rcases hbuf with rfl | rfl
          · exact hfree.1
          · exact hfree.2
  | warpSplit producers consumers stages handler =>
      simp only [perfOpReads] at hbuf
      exact (List.not_mem_nil hbuf).elim

end Gabbro.Core.Ast.LowLevel.PerfCells
