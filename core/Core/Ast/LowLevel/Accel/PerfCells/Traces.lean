module

public import Core.Ast.LowLevel.Accel.PerfCells.RunsExec

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- Conjunction on booleans is true exactly with both sides true. -/
theorem band_true_left : ∀ (a b : Bool), ((a && b) = true) → a = true := by
  intro a b h
  cases ha : a with
  | true => rfl
  | false =>
      simp only [ha, Bool.false_and] at h
      cases h

theorem band_true_right : ∀ (a b : Bool), ((a && b) = true) → b = true := by
  intro a b h
  cases hb : b with
  | true => rfl
  | false =>
      simp only [hb, Bool.and_false] at h
      cases h

/-- Equation lemmas for the executor. -/
theorem perfExecBody_nil : ∀ (dispatch : AccelDispatchState) (s : PerfState)
    (uniform : Bool), perfExecBody dispatch s [] uniform = (s, []) := by
  intro dispatch s uniform
  simp only [perfExecBody]

theorem perfExecBody_nil2 (dispatch : AccelDispatchState) (s : PerfState)
    (uniform : Bool) : (perfExecBody dispatch s [] uniform).2 = [] := by
  rw [perfExecBody_nil]

theorem perfExecBody_opEq (dispatch : AccelDispatchState) (s : PerfState)
    (instr : PerfCellInstruction) (rest : PerfBody) (uniform : Bool) :
    perfExecBody dispatch s (.op instr :: rest) uniform =
      ((perfExecBody dispatch (perfExecOp dispatch s instr uniform).1 rest uniform).1,
       ⟨instr, uniform, s, (perfExecOp dispatch s instr uniform).2⟩ ::
         (perfExecBody dispatch (perfExecOp dispatch s instr uniform).1 rest uniform).2) := by
  simp only [perfExecBody]

theorem perfExecBody_op2 (dispatch : AccelDispatchState) (s : PerfState)
    (instr : PerfCellInstruction) (rest : PerfBody) (uniform : Bool) :
    (perfExecBody dispatch s (.op instr :: rest) uniform).2 =
      ⟨instr, uniform, s, (perfExecOp dispatch s instr uniform).2⟩ ::
        (perfExecBody dispatch (perfExecOp dispatch s instr uniform).1 rest uniform).2 := by
  rw [perfExecBody_opEq]

theorem perfExecBody_branchTrue1 (dispatch : AccelDispatchState) (s : PerfState)
    (cond : BranchCondition) (thenB elseB rest : PerfBody) (uniform : Bool)
    (hcond : perfCondHolds cond s = true) :
    (perfExecBody dispatch s (.branch cond thenB elseB :: rest) uniform).1 =
      (perfExecBody dispatch (perfExecBody dispatch s thenB
        (uniform && cond.uniform)).1 rest uniform).1 := by
  simp only [perfExecBody]
  rw [hcond]

theorem perfExecBody_branchFalse1 (dispatch : AccelDispatchState) (s : PerfState)
    (cond : BranchCondition) (thenB elseB rest : PerfBody) (uniform : Bool)
    (hcond : perfCondHolds cond s = false) :
    (perfExecBody dispatch s (.branch cond thenB elseB :: rest) uniform).1 =
      (perfExecBody dispatch (perfExecBody dispatch s elseB
        (uniform && cond.uniform)).1 rest uniform).1 := by
    simp only [perfExecBody]
    rw [hcond]

theorem perfExecBody_branchTrue (dispatch : AccelDispatchState) (s : PerfState)
    (cond : BranchCondition) (thenB elseB rest : PerfBody) (uniform : Bool)
    (hcond : perfCondHolds cond s = true) :
    (perfExecBody dispatch s (.branch cond thenB elseB :: rest) uniform).2 =
      (perfExecBody dispatch s thenB (uniform && cond.uniform)).2 ++
        (perfExecBody dispatch
          (perfExecBody dispatch s thenB (uniform && cond.uniform)).1 rest uniform).2 := by
  have heq : perfExecBody dispatch s (.branch cond thenB elseB :: rest) uniform =
      ((perfExecBody dispatch
          (perfExecBody dispatch s thenB (uniform && cond.uniform)).1 rest uniform).1,
       (perfExecBody dispatch s thenB (uniform && cond.uniform)).2 ++
          (perfExecBody dispatch
             (perfExecBody dispatch s thenB (uniform && cond.uniform)).1 rest uniform).2) := by
    simp only [perfExecBody]
    rw [hcond]
  rw [heq]

theorem perfExecBody_branchFalse (dispatch : AccelDispatchState) (s : PerfState)
    (cond : BranchCondition) (thenB elseB rest : PerfBody) (uniform : Bool)
    (hcond : perfCondHolds cond s = false) :
    (perfExecBody dispatch s (.branch cond thenB elseB :: rest) uniform).2 =
      (perfExecBody dispatch s elseB (uniform && cond.uniform)).2 ++
        (perfExecBody dispatch
          (perfExecBody dispatch s elseB (uniform && cond.uniform)).1 rest uniform).2 := by
  have heq : perfExecBody dispatch s (.branch cond thenB elseB :: rest) uniform =
      ((perfExecBody dispatch
          (perfExecBody dispatch s elseB (uniform && cond.uniform)).1 rest uniform).1,
       (perfExecBody dispatch s elseB (uniform && cond.uniform)).2 ++
          (perfExecBody dispatch
             (perfExecBody dispatch s elseB (uniform && cond.uniform)).1 rest uniform).2) := by
    simp only [perfExecBody]
    rw [hcond]
  rw [heq]

/-- Size of a body: straight-line length plus both sides of every branch. -/
def perfBodySize : PerfBody → Nat
  | [] => 0
  | .op _ :: rest => 1 + perfBodySize rest
  | .branch _ thenB elseB :: rest =>
      1 + perfBodySize thenB + perfBodySize elseB + perfBodySize rest

/-- Custom recursion principle for the executor. The functional induction
    principle is not derivable because of the dependent branch match, so
    strong induction on the body size covers every recursive call. -/
theorem perfExecBody_rect
    (motive : AccelDispatchState → PerfState → PerfBody → Bool → Prop)
    (case1 : ∀ d s u, motive d s [] u)
    (case2 : ∀ d s i r u, motive d (perfExecOp d s i u).1 r u →
      motive d s (.op i :: r) u)
    (case3 : ∀ d s c t e r u, perfCondHolds c s = true →
      motive d s t (u && c.uniform) →
      motive d (perfExecBody d s t (u && c.uniform)).1 r u →
      motive d s (.branch c t e :: r) u)
    (case4 : ∀ d s c t e r u, perfCondHolds c s = false →
      motive d s e (u && c.uniform) →
      motive d (perfExecBody d s e (u && c.uniform)).1 r u →
      motive d s (.branch c t e :: r) u)
    (d : AccelDispatchState) (s : PerfState) (b : PerfBody) (u : Bool) :
    motive d s b u := by
  have aux : ∀ (n : Nat) (d : AccelDispatchState) (s : PerfState)
      (b : PerfBody) (u : Bool), perfBodySize b ≤ n → motive d s b u := by
    intro n
    induction n with
    | zero =>
        intro d s b u hle
        cases b with
        | nil => exact case1 _ _ _
        | cons stmt rest =>
            cases stmt with
            | op i =>
                simp only [perfBodySize] at hle
                omega
            | branch c t e =>
                simp only [perfBodySize] at hle
                omega
    | succ n ih =>
        intro d s b u hle
        cases b with
        | nil => exact case1 _ _ _
        | cons stmt rest =>
            cases stmt with
            | op i =>
                have hle' : perfBodySize rest ≤ n := by
                  simp only [perfBodySize] at hle
                  omega
                exact case2 _ _ _ _ _ (ih _ _ _ _ hle')
            | branch c t e =>
                cases hb : perfCondHolds c s with
                | true =>
                    have hlt : perfBodySize t ≤ n := by
                      simp only [perfBodySize] at hle
                      omega
                    have hlr : perfBodySize rest ≤ n := by
                      simp only [perfBodySize] at hle
                      omega
                    exact case3 _ _ _ _ _ _ _ hb (ih _ _ _ _ hlt)
                      (ih _ _ _ _ hlr)
                | false =>
                    have hle' : perfBodySize e ≤ n := by
                      simp only [perfBodySize] at hle
                      omega
                    have hlr : perfBodySize rest ≤ n := by
                      simp only [perfBodySize] at hle
                      omega
                    exact case4 _ _ _ _ _ _ _ hb (ih _ _ _ _ hle')
                      (ih _ _ _ _ hlr)
  exact aux (perfBodySize b) d s b u (Nat.le_refl _)

/-- In every run, every recorded step comes from one body-step execution. -/
theorem perfTrace_execOp_aux : ∀ (dispatch : AccelDispatchState)
    (s : PerfState) (body : PerfBody) (uniform : Bool),
    ∀ step ∈ (perfExecBody dispatch s body uniform).2,
      ∃ next, perfExecOp dispatch step.pre step.op step.uniform =
        (next, step.result) := by
  intro dispatch s body uniform
  induction dispatch, s, body, uniform using perfExecBody_rect with
  | case1 dispatch s uniform =>
      intro step hmem
      rw [perfExecBody_nil2] at hmem
      exact (List.not_mem_nil hmem).elim
  | case2 dispatch s instr rest uniform ih =>
      intro step hmem
      rw [perfExecBody_op2] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact ⟨_, rfl⟩
      · exact ih _ hmem
  | case3 dispatch s cond thenB elseB rest uniform hcond ih_then ih_rest =>
      intro step hmem
      rw [perfExecBody_branchTrue _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_then _ hmem
      · exact ih_rest _ hmem
  | case4 dispatch s cond thenB elseB rest uniform hcond ih_else ih_rest =>
      intro step hmem
      rw [perfExecBody_branchFalse _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_else _ hmem
      · exact ih_rest _ hmem

/-- The final frame of every run keeps the group count. -/
theorem perfExecBody_final_groupCount_aux :
    ∀ (dispatch : AccelDispatchState) (s : PerfState) (body : PerfBody)
      (uniform : Bool),
      (perfExecBody dispatch s body uniform).1.groupCount = s.groupCount := by
  intro dispatch s body uniform
  induction dispatch, s, body, uniform using perfExecBody_rect with
  | case1 dispatch s uniform => rw [perfExecBody_nil]
  | case2 dispatch s instr rest uniform ih =>
      have hnext := perfExecOp_groupCount dispatch s instr uniform
      rw [perfExecBody_opEq]
      show (perfExecBody dispatch (perfExecOp dispatch s instr uniform).1 rest
        uniform).1.groupCount = s.groupCount
      rw [ih, hnext]
  | case3 dispatch s cond thenB elseB rest uniform hcond ih_then ih_rest =>
      rw [perfExecBody_branchTrue1 _ _ _ _ _ _ _ hcond, ih_rest, ih_then]
  | case4 dispatch s cond thenB elseB rest uniform hcond ih_else ih_rest =>
      rw [perfExecBody_branchFalse1 _ _ _ _ _ _ _ hcond, ih_rest, ih_else]

/-- Every recorded pre-state of every run keeps the group count. -/
theorem perfTrace_groupCount_aux : ∀ (dispatch : AccelDispatchState)
    (s : PerfState) (body : PerfBody) (uniform : Bool),
    ∀ step ∈ (perfExecBody dispatch s body uniform).2,
      step.pre.groupCount = s.groupCount := by
  intro dispatch s body uniform
  induction dispatch, s, body, uniform using perfExecBody_rect with
  | case1 dispatch s uniform =>
      intro step hmem
      rw [perfExecBody_nil2] at hmem
      exact (List.not_mem_nil hmem).elim
  | case2 dispatch s instr rest uniform ih =>
      intro step hmem
      rw [perfExecBody_op2] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · rfl
      · have h1 := ih _ hmem
        have hnext := perfExecOp_groupCount dispatch s instr uniform
        rw [h1, hnext]
  | case3 dispatch s cond thenB elseB rest uniform hcond ih_then ih_rest =>
      intro step hmem
      rw [perfExecBody_branchTrue _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_then _ hmem
      · have h1 := ih_rest _ hmem
        have hmid := perfExecBody_final_groupCount_aux dispatch s thenB
          (uniform && cond.uniform)
        rw [h1, hmid]
  | case4 dispatch s cond thenB elseB rest uniform hcond ih_else ih_rest =>
      intro step hmem
      rw [perfExecBody_branchFalse _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_else _ hmem
      · have h1 := ih_rest _ hmem
        have hmid := perfExecBody_final_groupCount_aux dispatch s elseB
          (uniform && cond.uniform)
        rw [h1, hmid]

/-- Run costs add over appended traces. -/
theorem perfRunCost_append (l₁ l₂ : List PerfStep) :
    perfRunCost (l₁ ++ l₂) = perfRunCost l₁ + perfRunCost l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, perfRunCost, Nat.zero_add]
  | cons head tail ih =>
      simp only [List.cons_append, perfRunCost, ih, Nat.add_assoc]

/-- The run cost of every body execution stays within the static body cost. -/
theorem perfRunCost_le_bodyCost_aux : ∀ (dispatch : AccelDispatchState)
    (s : PerfState) (body : PerfBody) (uniform : Bool),
    perfRunCost (perfExecBody dispatch s body uniform).2 ≤
      perfBodyCost body := by
  intro dispatch s body uniform
  induction dispatch, s, body, uniform using perfExecBody_rect with
  | case1 dispatch s uniform =>
      rw [perfExecBody_nil2]
      exact Nat.zero_le _
  | case2 dispatch s instr rest uniform ih =>
      rw [perfExecBody_op2]
      simp only [perfRunCost, perfStepCost, perfBodyCost]
      exact Nat.add_le_add_left ih _
  | case3 dispatch s cond thenB elseB rest uniform hcond ih_then ih_rest =>
      rw [perfExecBody_branchTrue _ _ _ _ _ _ _ hcond, perfRunCost_append]
      simp only [perfBodyCost]
      have ht := ih_then
      have hr := ih_rest
      omega
  | case4 dispatch s cond thenB elseB rest uniform hcond ih_else ih_rest =>
      rw [perfExecBody_branchFalse _ _ _ _ _ _ _ hcond, perfRunCost_append]
      simp only [perfBodyCost]
      have he := ih_else
      have hr := ih_rest
      omega

end Gabbro.Core.Ast.LowLevel.PerfCells
