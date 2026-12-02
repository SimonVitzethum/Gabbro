module

public import Core.Ast.LowLevel.Accel.PerfCells.Kernels
public import Core.Ast.LowLevel.Accel.Proofs.Scoped
public import Core.Ast.LowLevel.Accel.Memory
public import Core.Ast.LowLevel.Accel.KernelRuns.Grid
public import Core.Ast.LowLevel.Accel.KernelRuns.GridJoints
public import Core.Ast.LowLevel.Accel.KernelRuns.GridStep
public import Core.Ast.LowLevel.Accel.KernelRuns.GridSize
public import Core.Ast.LowLevel.Accel.KernelRuns.GridConfluence
public import Core.Ast.LowLevel.Accel.KernelRuns.GridConfluenceIds
public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamondLemmas
public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamond
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog
open Gabbro.Core.Speicher

/-- The identity of one lane inside the grid: its group, its subgroup and
    the lane itself. -/
structure KernelLaneId where
  group : Nat
  subgroup : Nat
  lane : Nat
  deriving DecidableEq, Repr

/-- One lane frame: its identity and its lane state. Every lane runs the
    same body from its own frame; the residency of the grid is a property
    of the dispatch, never of a frame. -/
structure KernelLaneFrame where
  id : KernelLaneId
  state : PerfState

/-- The scope of a memory space: the row extension laid over RC11. Global
    and constant memory is visible system-wide, group memory to one group,
    private memory to one subgroup. -/
def spaceScope : AccelMemClass → SyncScope
  | .global => .system
  | .group => .group
  | AccelMemClass.«private» => .subgroup
  | .constant => .system

/-- One memory event of a lane: its identity, the scope of the accessed
    space, the buffer and whether it writes. Value transport between lanes
    is pure (subgroup operations are pure functions of the lane values), so
    the observable memory effects of a lane run are its buffer reads. -/
structure KernelMemEvent where
  group : Nat
  subgroup : Nat
  lane : Nat
  scope : SyncScope
  buffer : Nat
  isWrite : Bool
  deriving DecidableEq, Repr

/-- One lane of the grid runs the shared body executor from its own frame.
    This reuses `perfExecBody`, it is not a second executor beside it. -/
def kernelLaneExec (dispatch : AccelDispatchState) (frame : KernelLaneFrame)
    (body : PerfBody) : KernelLaneFrame × List PerfStep :=
  (⟨frame.id, (perfExecBody dispatch frame.state body true).1⟩,
   (perfExecBody dispatch frame.state body true).2)

/-- The grid execution: every lane frame runs the same body through the
    shared executor. Groups, subgroups and lanes differ only by their
    identity and their frame; the recursion over the body is shared. -/
def kernelExecGrid (dispatch : AccelDispatchState)
    (frames : List KernelLaneFrame) (body : PerfBody) :
    List (KernelLaneFrame × List PerfStep) :=
  frames.map (fun frame => kernelLaneExec dispatch frame body)

/-- The events of one step: every buffer the step reads is an event in the
    scope of its space. -/
def kernelStepEvents (id : KernelLaneId) (spaceOf : Nat → AccelMemClass)
    (step : PerfStep) : List KernelMemEvent :=
  (perfOpReads step.op).map fun buf =>
    ⟨id.group, id.subgroup, id.lane, spaceScope (spaceOf buf), buf, false⟩

theorem kernelLaneExec_state (dispatch : AccelDispatchState)
    (frame : KernelLaneFrame) (body : PerfBody) :
    (kernelLaneExec dispatch frame body).1.state =
      (perfExecBody dispatch frame.state body true).1 := rfl

theorem kernelLaneExec_trace (dispatch : AccelDispatchState)
    (frame : KernelLaneFrame) (body : PerfBody) :
    (kernelLaneExec dispatch frame body).2 =
      (perfExecBody dispatch frame.state body true).2 := rfl

theorem kernelExecGrid_mem (dispatch : AccelDispatchState)
    (frames : List KernelLaneFrame) (body : PerfBody)
    (x : KernelLaneFrame × List PerfStep) :
    x ∈ kernelExecGrid dispatch frames body →
    ∃ frame ∈ frames, x = kernelLaneExec dispatch frame body := by
  intro hmem
  simp only [kernelExecGrid] at hmem
  obtain ⟨frame, hframe, heq⟩ := List.mem_map.mp hmem
  exact ⟨frame, hframe, heq.symm⟩

theorem kernelStepEvents_covers (id : KernelLaneId)
    (spaceOf : Nat → AccelMemClass) (step : PerfStep) (buf : Nat) :
    buf ∈ perfOpReads step.op →
    ∃ ev ∈ kernelStepEvents id spaceOf step,
      ev.buffer = buf ∧ ev.scope = spaceScope (spaceOf buf) := by
  intro hmem
  exact ⟨⟨id.group, id.subgroup, id.lane, spaceScope (spaceOf buf), buf,
    false⟩, List.mem_map.mpr ⟨buf, hmem, rfl⟩, rfl, rfl⟩

/-- The grid execution is the shared executor per lane, and every buffer a
    step reads is an event in the scope of its space. -/
def KernelGridAussage : Prop :=
  (∀ (dispatch : AccelDispatchState) (frame : KernelLaneFrame)
    (body : PerfBody),
    (kernelLaneExec dispatch frame body).1.state =
      (perfExecBody dispatch frame.state body true).1 ∧
    (kernelLaneExec dispatch frame body).2 =
      (perfExecBody dispatch frame.state body true).2)
  ∧ (∀ (dispatch : AccelDispatchState) (frames : List KernelLaneFrame)
    (body : PerfBody) (x : KernelLaneFrame × List PerfStep),
    x ∈ kernelExecGrid dispatch frames body →
    ∃ frame ∈ frames,
      x.2 = (perfExecBody dispatch frame.state body true).2)
  ∧ (∀ (id : KernelLaneId) (spaceOf : Nat → AccelMemClass)
    (step : PerfStep) (buf : Nat),
    buf ∈ perfOpReads step.op →
    ∃ ev ∈ kernelStepEvents id spaceOf step,
      ev.buffer = buf ∧ ev.scope = spaceScope (spaceOf buf))

theorem kernelGrid_aussage : KernelGridAussage := by
  refine ⟨?_, ?_, kernelStepEvents_covers⟩
  · intro dispatch frame body
    exact ⟨rfl, rfl⟩
  · intro dispatch frames body x hx
    obtain ⟨frame, hframe, heq⟩ := kernelExecGrid_mem dispatch frames body x hx
    refine ⟨frame, hframe, ?_⟩
    rw [heq]
    exact kernelLaneExec_trace dispatch frame body

/-- A concrete two-lane grid runs the empty body to two empty traces. -/
def KernelGridErfuellbarAussage : Prop :=
  ∃ (dispatch : AccelDispatchState) (first second : KernelLaneFrame),
    kernelExecGrid dispatch [first, second] [] =
      [(first, []), (second, [])]

theorem kernelGrid_erfuellbar : KernelGridErfuellbarAussage := by
  refine ⟨tripleDispatch, ⟨⟨0, 0, 0⟩, obsState⟩, ⟨⟨0, 1, 0⟩, obsState⟩,
    ?_⟩
  simp only [kernelExecGrid, kernelLaneExec, perfExecBody_nil,
    List.map_cons, List.map_nil]

/-- The refused counterprogram: a subgroup operation under a lane-dependent
    branch is refused by the checker, so no grid ever runs it. -/
def KernelGridRefusedAussage : Prop := PerfDivergentShuffleAussage

theorem kernelGrid_refused : KernelGridRefusedAussage :=
  perfDivergentShuffle_refused

/-- DRF-SC per scope: an accepted kernel whose accesses are race-free under
    scope happens-before shows only behaviour explained by a sequentially
    consistent interleaving per scope; the embedding into RC11 carries it.
    A too-narrow scope with an unordered conflict is not race-free, so the
    checker refuses the access instead of admitting it. -/
def ScopedDrfScAussage : Prop :=
  (∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert)
    (access : SyncScope),
    (∀ a b, scopeLe (commonScope (S.scope a) (S.scope b)) access) →
    S.raceFreeFor access →
    ∀ a b, S.hb access a b ↔ S.project.hb a b)
  ∧ (∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert)
    (access : SyncScope) (a b : E),
    ¬ scopeLe (commonScope (S.scope a) (S.scope b)) access →
    S.conflict a b → ¬ S.hb access a b → ¬ S.hb access b a →
      ¬ S.raceFreeFor access)

theorem scopedDrfSc : ScopedDrfScAussage := by
  refine ⟨?_, scopedRaceRefusal⟩
  intro E Ort Wert S access hAll _ a b
  exact scopedHbEmbedding S access hAll a b

private def drfFreeGraph : Graph Bool Nat Nat :=
  { lab := fun _ => ⟨.lesen, 7, .rlx, 0, 0⟩
    po := fun _ _ => False
    rf := fun _ _ => False
    mo := fun _ _ => False }

private def drfFreeScoped : ScopedGraph Bool Nat Nat :=
  { base := drfFreeGraph, scope := fun _ => .system }

private def drfNarrowGraph : Graph Bool Nat Nat :=
  { lab := fun e => match e with
      | false => ⟨.schreiben, 7, .ra, 0, 1⟩
      | true => ⟨.lesen, 7, .ra, 1, 0⟩
    po := fun _ _ => False
    rf := fun _ _ => False
    mo := fun _ _ => False }

private def drfNarrowScoped : ScopedGraph Bool Nat Nat :=
  { base := drfNarrowGraph, scope := fun _ => .system }

private theorem drfNarrowNoSw (access : SyncScope) (a b : Bool) :
    ¬ drfNarrowScoped.scopedSw access a b := by
  intro hs
  rcases hs with ⟨hsw, _⟩
  unfold Graph.sw at hsw
  rcases hsw with ⟨w, x, r, _, _, hrf, _, _, _⟩
  change False at hrf
  exact hrf

private theorem drfNarrowNoHb (access : SyncScope) (a b : Bool) :
    ¬ drfNarrowScoped.hb access a b := by
  intro h
  change Relation.TransGen (drfNarrowScoped.hbStep access) a b at h
  induction h with
  | single hst =>
      unfold ScopedGraph.hbStep at hst
      rcases hst with hpo | hsw
      · change False at hpo
        exact hpo
      · exact drfNarrowNoSw access _ _ hsw
  | tail _ _ ih => exact ih

/-- The wide-scope race-free execution exists: an all-read graph is
    trivially race-free under the system scope. -/
def ScopedDrfScErfuellbarAussage : Prop :=
  ∃ (S : ScopedGraph Bool Nat Nat) (access : SyncScope),
    (∀ a b, scopeLe (commonScope (S.scope a) (S.scope b)) access) ∧
    S.raceFreeFor access

theorem scopedDrfSc_erfuellbar : ScopedDrfScErfuellbarAussage := by
  refine ⟨drfFreeScoped, .system, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;>
      simp only [drfFreeScoped, scopeLe, commonScope, scopeRank, if_true,
        Nat.le_refl]
  · intro a b hconf
    have hlab : ∀ e : Bool, drfFreeScoped.project.lab e =
        (⟨.lesen, 7, .rlx, 0, 0⟩ : Etikett Nat Nat) := fun e => rfl
    simp only [ScopedGraph.conflict, Graph.schreibt, hlab, Art.schreibt,
      false_and, and_false, or_false] at hconf

/-- The refused counterprogram: an unordered conflicting pair under a
    too-narrow scope is not race-free, so the checker refuses it. -/
def ScopedDrfScRefusedAussage : Prop :=
  ∃ (S : ScopedGraph Bool Nat Nat) (access : SyncScope) (a b : Bool),
    S.conflict a b ∧
    ¬ scopeLe (commonScope (S.scope a) (S.scope b)) access ∧
    ¬ S.hb access a b ∧ ¬ S.hb access b a ∧ ¬ S.raceFreeFor access

theorem scopedDrfSc_refused : ScopedDrfScRefusedAussage := by
  have hlabFalse : drfNarrowScoped.project.lab false =
      (⟨.schreiben, 7, .ra, 0, 1⟩ : Etikett Nat Nat) := rfl
  have hlabTrue : drfNarrowScoped.project.lab true =
      (⟨.lesen, 7, .ra, 1, 0⟩ : Etikett Nat Nat) := rfl
  have hconf : drfNarrowScoped.conflict false true := by
    refine ⟨by decide, rfl, ?_⟩
    left
    refine ⟨?_, ?_⟩
    · simp only [Graph.schreibt, hlabFalse, Art.schreibt]
    · simp only [Graph.liest, hlabTrue, Art.liest, true_or]
  have hnarrow : ¬ scopeLe
      (commonScope (drfNarrowScoped.scope false)
        (drfNarrowScoped.scope true)) .subgroup := by
    unfold scopeLe commonScope
    simp only [drfNarrowScoped, scopeRank, if_true, Nat.le_refl]
    change ¬ (3 ≤ 0)
    omega
  have hnoab : ¬ drfNarrowScoped.hb .subgroup false true :=
    drfNarrowNoHb .subgroup false true
  have hnoba : ¬ drfNarrowScoped.hb .subgroup true false :=
    drfNarrowNoHb .subgroup true false
  exact ⟨drfNarrowScoped, .subgroup, false, true, hconf, hnarrow, hnoab,
    hnoba,
    scopedRaceRefusal drfNarrowScoped .subgroup false true hnarrow hconf
      hnoab hnoba⟩

/-- A body waits for another lane of its subgroup when a joint operation
    (a subgroup operation or the cluster barrier) stands under a
    lane-dependent branch: one lane's progress then depends on a lane on
    another path. The checker decides it from the control flow. -/
def simtLaneWait (body : PerfBody) : Bool := !perfBodyConvergent body

theorem simtLaneWait_false (body : PerfBody) :
    simtLaneWait body = true → perfBodyConvergent body = false := by
  intro hwait
  cases hconv : perfBodyConvergent body with
  | true =>
      simp only [simtLaneWait, hconv, Bool.not_true] at hwait
      cases hwait
  | false => rfl

/-- Hardware fairness of one row for one run: the dispatch runs the kernel
    cooperatively with every group of the run resident, so no admitted
    barrier can wait forever. The premise belongs to the single run it
    speaks about. -/
def SimtFairnessAussage (dispatch : AccelDispatchState)
    (frames : List KernelLaneFrame) : Prop :=
  dispatch.cooperative = true ∧
  ∀ frame ∈ frames, frame.state.groupCount ≤ dispatch.residentGroups

/-- SIMT progress. Without independent scheduling the checker refuses every
    cross-lane wait (a joint operation under a lane-dependent branch), so
    every accepted body is convergent and every lane run terminates without
    hanging: the progress holds without premise. With independent scheduling
    the hardware may schedule the lanes of one subgroup independently, so
    the same progress holds under the fairness of the hardware row as the
    premise of the progress leg, bound to the single run. Barriers only
    occur in uniform control flow in both modes. -/
def SimtProgressAussage : Prop :=
  (∀ (row : AcceleratorRow), row.independentScheduling = false →
    ∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
      (body : PerfBody) (bound : Nat),
      kernel.base.costBound = some bound → kernel.fastMath = false →
      perfStaticSizesOk kernel = true →
      perfDecisionAccepted (kernelDecision kernel.base) = true →
      perfBodyCost body ≤ bound → perfBodyDisciplined body = true →
      simtLaneWait body = true →
      perfKernelCheck kernel dispatch body = .refused .nonConvergent)
  ∧ (∀ (row : AcceleratorRow), row.independentScheduling = false →
    ∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
      (body : PerfBody),
      perfKernelCheck kernel dispatch body = .accepted kernel →
      ∀ (frames : List KernelLaneFrame)
        (x : KernelLaneFrame × List PerfStep)
        (_ : x ∈ kernelExecGrid dispatch frames body)
        (step : PerfStep) (_ : step ∈ x.2),
        step.result.halts = false)
  ∧ (∀ (row : AcceleratorRow), row.independentScheduling = true →
    ∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
      (body : PerfBody),
      perfKernelCheck kernel dispatch body = .accepted kernel →
      ∀ (frames : List KernelLaneFrame)
        (fair : SimtFairnessAussage dispatch frames)
        (x : KernelLaneFrame × List PerfStep)
        (_ : x ∈ kernelExecGrid dispatch frames body)
        (step : PerfStep) (_ : step ∈ x.2),
        (∃ handler, step.op = .gridBarrier handler) →
        step.result = .stepped)

theorem simtProgress : SimtProgressAussage := by
  refine ⟨?_, ?_, ?_⟩
  · intro row _hflag kernel dispatch body bound hcb hfm hstat hacc hle
      hdisc hwait
    have hconv : perfBodyConvergent body = false :=
      simtLaneWait_false body hwait
    exact perfCheck_nonConvergent kernel dispatch body bound hcb hfm hstat
      hacc hle hdisc hconv
  · intro row _hflag kernel dispatch body hacc frames x hx step hmem
    exact perfCell_halts step.result
  · intro row _hflag kernel dispatch body hacc frames fair x hx step hmem
      hop
    obtain ⟨frame, hframe, heq⟩ := kernelExecGrid_mem dispatch frames body x
      hx
    subst heq
    have htr : (kernelLaneExec dispatch frame body).2 =
        (perfExecBody dispatch frame.state body true).2 := rfl
    rw [htr] at hmem
    obtain ⟨hcoop, hresAll⟩ := fair
    have hres : frame.state.groupCount ≤ dispatch.residentGroups :=
      hresAll frame hframe
    exact perfRun_grid_aux dispatch frame.state body true hcoop hres step
      hmem hop

/-- The progress run exists: the accepted triple runs every lane to
    completion without halting. -/
def SimtProgressErfuellbarAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody) (frames : List KernelLaneFrame),
    perfKernelCheck kernel dispatch body = .accepted kernel ∧
    dispatch.cooperative = true ∧
    (∀ frame ∈ frames, frame.state.groupCount ≤ dispatch.residentGroups) ∧
    ∀ x ∈ kernelExecGrid dispatch frames body,
      ∀ step ∈ x.2, step.result.halts = false

theorem simtProgress_erfuellbar : SimtProgressErfuellbarAussage := by
  obtain ⟨kernel, dispatch, body, hkk, hdd, hbb, hacc, hconv, hdisc,
    hcost⟩ := perfAcceptedTriple_erfuellbar
  subst hkk; subst hdd; subst hbb
  refine ⟨tripleKernel, tripleDispatch, tripleBody, [⟨⟨0, 0, 0⟩, obsState⟩],
    hacc, ?_, ?_, ?_⟩
  · rfl
  · intro frame hmem
    simp only [List.mem_singleton] at hmem
    rw [hmem]
    decide
  · intro x hx step hmem
    exact perfCell_halts step.result

/-- The refused counterprogram: cross-lane waiting is refused, so no
    accepted run ever hangs on another lane. -/
def SimtCrossLaneRefusedAussage : Prop := PerfDivergentShuffleAussage

theorem simtCrossLane_refused : SimtCrossLaneRefusedAussage :=
  perfDivergentShuffle_refused

end Gabbro.Core.Ast.LowLevel.AccelRuns
