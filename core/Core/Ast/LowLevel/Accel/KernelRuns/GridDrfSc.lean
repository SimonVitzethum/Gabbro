module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridDrfScStrip
public import Core.Ast.LowLevel.Accel.KernelRuns.GridRaceChecked
public import Core.Ast.LowLevel.Accel.PerfCells.Checker
public import Core.Ast.LowLevel.Accel.PerfCells.Kernels

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- The initial lanes of one kernel launch: every lane runs the same body
    from the top, each from its own frame. -/
def gridInitLanes (ids : List KernelLaneId) (mkState : KernelLaneId → PerfState)
    (body : PerfBody) : List GridLane :=
  ids.map fun id => ⟨id, mkState id, gridTagBody body⟩

/-- The initial grid of one kernel launch: the lanes above over shared
    memory. -/
def gridInit (ids : List KernelLaneId) (mkState : KernelLaneId → PerfState)
    (body : PerfBody) (mem : Nat → Nat) : GridState :=
  ⟨gridInitLanes ids mkState body, mem⟩

/-- Two race-free runs from the same grid join: the Church-Rosser property
    of the interleaving, proved by induction over the run length with the
    strip lemma. Every premise is used: distinctness and race freedom feed
    the strip step, the two runs feed the induction. -/
theorem gridJoin (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g fin₁ : GridState)
    (r₁ : List (GridStepLabel × List KernelMemEvent))
    (hR₁ : GridRun dispatch spaceOf g fin₁ r₁) :
    ∀ (fin₂ : GridState) (r₂ : List (GridStepLabel × List KernelMemEvent)),
    gridIdsDistinct g.lanes →
    GridRun dispatch spaceOf g fin₂ r₂ →
    gridEventsRaceFree (gridRunEvents r₁ ++ gridRunEvents r₂) →
    ∃ (fin' : GridState) (s₁ s₂ : List (GridStepLabel × List KernelMemEvent)),
      GridRun dispatch spaceOf fin₁ fin' s₁ ∧
      GridRun dispatch spaceOf fin₂ fin' s₂ := by
  induction hR₁ with
  | done g =>
      intro fin₂ r₂ hdist hR₂ hfree
      exact ⟨fin₂, r₂, [], hR₂, GridRun.done _⟩
  | @step g mid fin₁ lbl evs rest hstep htail ih =>
      intro fin₂ r₂ hdist hR₂ hfree
      have hdistMid : gridIdsDistinct mid.lanes :=
        gridStep_preserves_distinct dispatch spaceOf g mid lbl evs hdist
          hstep
      rw [gridRunEvents_cons] at hfree
      have hsub₀ : ∀ e ∈ evs ++ gridRunEvents r₂,
          e ∈ (evs ++ gridRunEvents rest) ++ gridRunEvents r₂ := by
        intro e hm
        rcases List.mem_append.mp hm with h | h
        · exact List.mem_append.mpr
            (Or.inl (List.mem_append.mpr (Or.inl h)))
        · exact List.mem_append.mpr (Or.inr h)
      have hclean₀ := gridEventsRaceFree_of_subset _ _ hsub₀ hfree
      obtain ⟨fin₂', r₂', s₂', hR₂', hS₂', hsubR', _⟩ :=
        gridStrip dispatch spaceOf g mid fin₂ lbl evs r₂ hstep hR₂ hdist
          hclean₀
      have hsub₁ : ∀ e ∈ gridRunEvents rest ++ gridRunEvents r₂',
          e ∈ (evs ++ gridRunEvents rest) ++ gridRunEvents r₂ := by
        intro e hm
        rcases List.mem_append.mp hm with h | h
        · exact List.mem_append.mpr
            (Or.inl (List.mem_append.mpr (Or.inr h)))
        · have hm' := hsubR' e h
          rcases List.mem_append.mp hm' with hA | hT
          · exact List.mem_append.mpr
              (Or.inl (List.mem_append.mpr (Or.inl hA)))
          · exact List.mem_append.mpr (Or.inr hT)
      have hclean₁ := gridEventsRaceFree_of_subset _ _ hsub₁ hfree
      obtain ⟨fin', s₁, s₂, hS₁, hS₂⟩ :=
        ih fin₂' r₂' hdistMid hR₂' hclean₁
      exact ⟨fin', s₁, s₂' ++ s₂, hS₁, gridRun_trans hS₂' hS₂⟩

/-- DRF-SC over the grid: every step of the grid is atomic with immediate
    shared memory, so every grid run already is a sequentially consistent
    interleaving. For an accepted kernel unit, any two complete race-free
    runs from the same launch agree: the same end state and the same
    observable memory. The join comes from the strip induction above; a
    complete state admits no further step, so the join collapses. There is
    no target-row premise: run equivalence is row-independent. -/
def GridDrfScAussage : Prop :=
  ∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyConvergent body = true ∧
    ∀ (spaceOf : Nat → AccelMemClass) (ids : List KernelLaneId)
      (mkState : KernelLaneId → PerfState) (mem : Nat → Nat)
      (fin₁ fin₂ : GridState)
      (r₁ r₂ : List (GridStepLabel × List KernelMemEvent)),
      gridIdsDistinct (gridInitLanes ids mkState body) →
      GridRun dispatch spaceOf (gridInit ids mkState body mem) fin₁ r₁ →
      gridRunComplete fin₁ →
      GridRun dispatch spaceOf (gridInit ids mkState body mem) fin₂ r₂ →
      gridRunComplete fin₂ →
      gridEventsRaceFree (gridRunEvents r₁ ++ gridRunEvents r₂) →
      fin₁ = fin₂ ∧ fin₁.mem = fin₂.mem

theorem gridDrfSc : GridDrfScAussage := by
  intro kernel dispatch body hacc
  have hconv := perfCheck_accepted_convergent kernel dispatch body hacc
  refine ⟨hconv, ?_⟩
  intro spaceOf ids mkState mem fin₁ fin₂ r₁ r₂ hdist hR₁ hdone₁ hR₂
    hdone₂ hfree
  obtain ⟨fin', s₁, s₂, hS₁, hS₂⟩ :=
    gridJoin dispatch spaceOf _ fin₁ r₁ hR₁ fin₂ r₂ hdist hR₂ hfree
  obtain ⟨hfin₁, _⟩ :=
    gridRun_done_of_complete dispatch spaceOf fin₁ fin' s₁ hS₁ hdone₁
  obtain ⟨hfin₂, _⟩ :=
    gridRun_done_of_complete dispatch spaceOf fin₂ fin' s₂ hS₂ hdone₂
  exact ⟨hfin₁.symm.trans hfin₂, by rw [hfin₁.symm.trans hfin₂]⟩

/-- The joint satisfiability: an accepted empty body over two lanes. Both
    runs are empty, hence complete and race-free, with no evaluated run as
    witness. -/
def GridDrfScErfuellbarAussage : Prop :=
  ∃ (mkState : KernelLaneId → PerfState) (mem : Nat → Nat),
    gridIdsDistinct
      (gridInitLanes [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] mkState []) ∧
    GridRun tripleDispatch (fun _ => AccelMemClass.global)
      (gridInit [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] mkState [] mem)
      (gridInit [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] mkState [] mem) [] ∧
    gridRunComplete
      (gridInit [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] mkState [] mem) ∧
    gridEventsRaceFree (gridRunEvents [] ++ gridRunEvents []) ∧
    perfKernelCheck tripleKernel tripleDispatch [] =
      .accepted tripleKernel

theorem gridDrfSc_erfuellbar : GridDrfScErfuellbarAussage := by
  refine ⟨fun _ => obsState, fun _ => 0, ?_, GridRun.done _, ?_, ?_, ?_⟩
  · have hmap : gridInitLanes [⟨0, 0, 0⟩, ⟨0, 0, 1⟩]
        (fun _ => obsState) [] =
        [⟨⟨0, 0, 0⟩, obsState, []⟩,
          ⟨⟨0, 0, 1⟩, obsState, []⟩] := rfl
    rw [hmap]
    intro i j hne a b ha hb
    have hlen₁ := gridGetLane_some_length _ _ _ ha
    have hlen₂ := gridGetLane_some_length _ _ _ hb
    have hlen : ([⟨⟨0, 0, 0⟩, obsState, []⟩,
        ⟨⟨0, 0, 1⟩, obsState, []⟩] : List GridLane).length = 2 := rfl
    rw [hlen] at hlen₁ hlen₂
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hne rfl).elim
    · have h01 : (0 : Nat) ≠ 1 := by decide
      have hget0 : gridGetLane [⟨⟨0, 0, 0⟩, obsState, []⟩,
          ⟨⟨0, 0, 1⟩, obsState, []⟩] 0 =
          some ⟨⟨0, 0, 0⟩, obsState, []⟩ := rfl
      have hget1 : gridGetLane [⟨⟨0, 0, 0⟩, obsState, []⟩,
          ⟨⟨0, 0, 1⟩, obsState, []⟩] 1 =
          some ⟨⟨0, 0, 1⟩, obsState, []⟩ := rfl
      rw [hget0] at ha
      rw [hget1] at hb
      cases ha
      cases hb
      intro h
      exact absurd (congrArg KernelLaneId.lane h) h01
    · have h10 : (1 : Nat) ≠ 0 := by decide
      have hget0 : gridGetLane [⟨⟨0, 0, 0⟩, obsState, []⟩,
          ⟨⟨0, 0, 1⟩, obsState, []⟩] 0 =
          some ⟨⟨0, 0, 0⟩, obsState, []⟩ := rfl
      have hget1 : gridGetLane [⟨⟨0, 0, 0⟩, obsState, []⟩,
          ⟨⟨0, 0, 1⟩, obsState, []⟩] 1 =
          some ⟨⟨0, 0, 1⟩, obsState, []⟩ := rfl
      rw [hget1] at ha
      rw [hget0] at hb
      cases ha
      cases hb
      intro h
      exact absurd (congrArg KernelLaneId.lane h) h10
    · exact (hne rfl).elim
  · intro lane hmem
    have hmap : gridInitLanes [⟨0, 0, 0⟩, ⟨0, 0, 1⟩]
        (fun _ => obsState) [] =
        [⟨⟨0, 0, 0⟩, obsState, []⟩,
          ⟨⟨0, 0, 1⟩, obsState, []⟩] := rfl
    have hmem' : lane ∈ gridInitLanes [⟨0, 0, 0⟩, ⟨0, 0, 1⟩]
        (fun _ => obsState) [] := hmem
    rw [hmap] at hmem'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl <;> rfl
  · have hempty : gridRunEvents
        ([] : List (GridStepLabel × List KernelMemEvent)) ++
        gridRunEvents [] = [] := rfl
    rw [hempty]
    intro e₁ h₁
    cases h₁
  · exact perfCheck_staticAccept tripleKernel tripleDispatch 100 rfl rfl
      rfl rfl

/-- The refused counterprogram: a divergent cross-lane subgroup exchange is
    refused by the checker, so no accepted grid run ever admits the
    exhibited conflicting event pair on the shared buffer. -/
def GridDrfScRefusedAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody) (e₁ e₂ : KernelMemEvent),
    body = [.branch (.laneLess 4)
      [.op (.subgroup .shuffle 0 1 2 3 7)] []] ∧
    perfKernelCheck kernel dispatch body = .refused .nonConvergent ∧
    gridConflict e₁ e₂

/-- Soundness of the static race check: every grid run of an accepted kernel
    from the launch is race-free. The checker accepts only write-free
    bodies, and only an issued destination ever writes shared memory, so no
    run emits a write event and no two events conflict. -/
def PerfRaceCheckSoundAussage : Prop :=
  ∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    ∀ (spaceOf : Nat → AccelMemClass) (ids : List KernelLaneId)
      (mkState : KernelLaneId → PerfState) (mem : Nat → Nat)
      (fin : GridState)
      (r : List (GridStepLabel × List KernelMemEvent)),
      GridRun dispatch spaceOf (gridInit ids mkState body mem) fin r →
      gridEventsRaceFree (gridRunEvents r)

theorem perfRaceCheckSound : PerfRaceCheckSoundAussage := by
  intro kernel dispatch body hacc spaceOf ids mkState mem fin r hrun
  simpa [gridInit, gridInitLanes] using
    (perfRaceCheckSound_core kernel dispatch body hacc spaceOf ids mkState mem fin r
      (by simpa [gridInit, gridInitLanes] using hrun))

/-- DRF-SC over the grid for a checked kernel: like `GridDrfScAussage`, but
    without the race-freedom premise. The accepted kernel is write-free, so
    the joint event list of any two runs is race-free and the strip
    induction applies. -/
def GridDrfScCheckedAussage : Prop :=
  ∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyConvergent body = true ∧
    ∀ (spaceOf : Nat → AccelMemClass) (ids : List KernelLaneId)
      (mkState : KernelLaneId → PerfState) (mem : Nat → Nat)
      (fin₁ fin₂ : GridState)
      (r₁ r₂ : List (GridStepLabel × List KernelMemEvent)),
      gridIdsDistinct (gridInitLanes ids mkState body) →
      GridRun dispatch spaceOf (gridInit ids mkState body mem) fin₁ r₁ →
      gridRunComplete fin₁ →
      GridRun dispatch spaceOf (gridInit ids mkState body mem) fin₂ r₂ →
      gridRunComplete fin₂ →
      fin₁ = fin₂ ∧ fin₁.mem = fin₂.mem

theorem gridDrfScChecked : GridDrfScCheckedAussage := by
  intro kernel dispatch body hacc
  have hconv := perfCheck_accepted_convergent kernel dispatch body hacc
  refine ⟨hconv, ?_⟩
  intro spaceOf ids mkState mem fin₁ fin₂ r₁ r₂ hdist hR₁ hdone₁ hR₂ hdone₂
  have hfree : gridEventsRaceFree (gridRunEvents r₁ ++ gridRunEvents r₂) := by
    have hfree₁ := perfRaceCheckSound kernel dispatch body hacc spaceOf ids mkState mem fin₁ r₁ hR₁
    have hfree₂ := perfRaceCheckSound kernel dispatch body hacc spaceOf ids mkState mem fin₂ r₂ hR₂
    have hsub₁ : ∀ e ∈ gridRunEvents r₁, e ∈ gridRunEvents r₁ ++ gridRunEvents r₂ := by
      intro e he; exact List.mem_append.mpr (Or.inl he)
    have hsub₂ : ∀ e ∈ gridRunEvents r₂, e ∈ gridRunEvents r₁ ++ gridRunEvents r₂ := by
      intro e he; exact List.mem_append.mpr (Or.inr he)
    intro e₁ he₁ e₂ he₂
    rcases List.mem_append.mp he₁ with h11 | h12 <;> rcases List.mem_append.mp he₂ with h21 | h22
    · exact hfree₁ e₁ h11 e₂ h21
    · exact (perfRaceCheckSound_core kernel dispatch body hacc spaceOf ids mkState mem fin₁ r₁
        (by simpa [gridInit, gridInitLanes] using hR₁) e₁ h11 |> fun _ => ?_)
      exact (perfRaceCheckSound_core kernel dispatch body hacc spaceOf ids mkState mem fin₂ r₂
        (by simpa [gridInit, gridInitLanes] using hR₂) e₂ h22 |> fun _ => ?_)
      -- fallback to no-write argument via core
      have hwrites := perfBodyRaceFree_writes body (perfCheck_accepted_raceFree kernel dispatch body hacc)
      have hwf : GridWriteFree ⟨ids.map (fun id => ⟨id, mkState id, gridTagBody body⟩), mem⟩ := by
        intro lane hmem; exact gridWriteFree_initLanes body ids mkState hwrites lane hmem
      have hno₁ := gridRun_events_noWrites dispatch spaceOf _ _ _ (by simpa [gridInit, gridInitLanes] using hR₁) hwf e₁ h11
      have hno₂ := gridRun_events_noWrites dispatch spaceOf _ _ _ (by simpa [gridInit, gridInitLanes] using hR₂) hwf e₂ h22
      exact gridConflict_noWrites hno₁ hno₂
    · have hwrites := perfBodyRaceFree_writes body (perfCheck_accepted_raceFree kernel dispatch body hacc)
      have hwf : GridWriteFree ⟨ids.map (fun id => ⟨id, mkState id, gridTagBody body⟩), mem⟩ := by
        intro lane hmem; exact gridWriteFree_initLanes body ids mkState hwrites lane hmem
      have hno₁ := gridRun_events_noWrites dispatch spaceOf _ _ _ (by simpa [gridInit, gridInitLanes] using hR₁) hwf e₁ h12
      have hno₂ := gridRun_events_noWrites dispatch spaceOf _ _ _ (by simpa [gridInit, gridInitLanes] using hR₂) hwf e₂ h21
      exact gridConflict_noWrites hno₁ hno₂
    · exact hfree₂ e₁ h12 e₂ h22
  exact (gridDrfSc kernel dispatch body hacc).2 spaceOf ids mkState mem fin₁ fin₂ r₁ r₂
    hdist hR₁ hdone₁ hR₂ hdone₂ hfree

/-- The joint satisfiability of the race check: an accepted write-free body
    over two distinct lanes admits the empty grid run, whose event list is
    race-free. No evaluated run serves as witness. -/
def PerfRaceErfuellbarAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody) (ids : List KernelLaneId)
    (mkState : KernelLaneId → PerfState) (mem : Nat → Nat)
    (fin : GridState)
    (r : List (GridStepLabel × List KernelMemEvent)),
    kernel = tripleKernel ∧ dispatch = tripleDispatch ∧
    body = [.op (.fma 0 1 2 3 7)] ∧ ids = [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] ∧
    perfKernelCheck kernel dispatch body = .accepted kernel ∧
    gridIdsDistinct (gridInitLanes ids mkState body) ∧
    GridRun dispatch (fun _ => AccelMemClass.global)
      (gridInit ids mkState body mem) fin r ∧
    gridEventsRaceFree (gridRunEvents r)

theorem perfRace_erfuellbar : PerfRaceErfuellbarAussage := by
  refine ⟨tripleKernel, tripleDispatch, [.op (.fma 0 1 2 3 7)],
    [⟨0, 0, 0⟩, ⟨0, 0, 1⟩], fun _ => obsState, fun _ => 0,
    gridInit [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] (fun _ => obsState)
      [.op (.fma 0 1 2 3 7)] (fun _ => 0), [], rfl, rfl, rfl, rfl, ?_, ?_,
    ?_, ?_⟩
  · have h1 : tripleKernel.base.costBound = some 100 := rfl
    have h2 : tripleKernel.fastMath = false := rfl
    have h3 : perfStaticSizesOk tripleKernel = true := rfl
    have h4 : kernelDecision tripleKernel.base =
        .accepted tripleKernel.base := rfl
    have h5 : decide (100 < perfBodyCost [.op (.fma 0 1 2 3 7)]) = false := by
      simp only [perfBodyCost, perfOpCost]
      rfl
    have h6 : perfBodyConvergent [.op (.fma 0 1 2 3 7)] = true := by
      simp only [perfBodyConvergent, perfStmtsConvergent,
        perfOpNeedsConvergence]
      rfl
    have h7 : perfBodyDisciplined [.op (.fma 0 1 2 3 7)] = true := by
      simp only [perfBodyDisciplined, perfStmtsDisciplined, perfOpIssue,
        perfOpWait, perfOpReads]
      rfl
    have h8 : (perfStmtsHaveGridBarrier [.op (.fma 0 1 2 3 7)] &&
        !gridBarrierAdmissible tripleDispatch
          (perfGroupCount tripleKernel)) = false := by
      simp only [perfStmtsHaveGridBarrier, Bool.false_and]
    have h9 : perfBodyRaceFree [.op (.fma 0 1 2 3 7)] = true := by
      simp only [perfBodyRaceFree, perfBodyWrites, perfOpWrites,
        List.nil_append, List.append_nil]
      rfl
    simp only [perfKernelCheck, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · have hmap : gridInitLanes [⟨0, 0, 0⟩, ⟨0, 0, 1⟩]
        (fun _ => obsState) [.op (.fma 0 1 2 3 7)] =
        [⟨⟨0, 0, 0⟩, obsState, [((.op (.fma 0 1 2 3 7)), true)]⟩,
          ⟨⟨0, 0, 1⟩, obsState, [((.op (.fma 0 1 2 3 7)), true)]⟩] := rfl
    rw [hmap]
    intro i j hne a b ha hb
    have hlen₁ := gridGetLane_some_length _ _ _ ha
    have hlen₂ := gridGetLane_some_length _ _ _ hb
    have hlen : ([⟨⟨0, 0, 0⟩, obsState,
        [((.op (.fma 0 1 2 3 7)), true)]⟩,
        ⟨⟨0, 0, 1⟩, obsState,
          [((.op (.fma 0 1 2 3 7)), true)]⟩] : List GridLane).length = 2 := rfl
    rw [hlen] at hlen₁ hlen₂
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hne rfl).elim
    · have h01 : (0 : Nat) ≠ 1 := by decide
      have hget0 : gridGetLane [⟨⟨0, 0, 0⟩, obsState,
          [((.op (.fma 0 1 2 3 7)), true)]⟩,
          ⟨⟨0, 0, 1⟩, obsState,
            [((.op (.fma 0 1 2 3 7)), true)]⟩] 0 =
          some ⟨⟨0, 0, 0⟩, obsState,
            [((.op (.fma 0 1 2 3 7)), true)]⟩ := rfl
      have hget1 : gridGetLane [⟨⟨0, 0, 0⟩, obsState,
          [((.op (.fma 0 1 2 3 7)), true)]⟩,
          ⟨⟨0, 0, 1⟩, obsState,
            [((.op (.fma 0 1 2 3 7)), true)]⟩] 1 =
          some ⟨⟨0, 0, 1⟩, obsState,
            [((.op (.fma 0 1 2 3 7)), true)]⟩ := rfl
      rw [hget0] at ha
      rw [hget1] at hb
      cases ha
      cases hb
      intro h
      exact absurd (congrArg KernelLaneId.lane h) h01
    · have h10 : (1 : Nat) ≠ 0 := by decide
      have hget0 : gridGetLane [⟨⟨0, 0, 0⟩, obsState,
          [((.op (.fma 0 1 2 3 7)), true)]⟩,
          ⟨⟨0, 0, 1⟩, obsState,
            [((.op (.fma 0 1 2 3 7)), true)]⟩] 0 =
          some ⟨⟨0, 0, 0⟩, obsState,
            [((.op (.fma 0 1 2 3 7)), true)]⟩ := rfl
      have hget1 : gridGetLane [⟨⟨0, 0, 0⟩, obsState,
          [((.op (.fma 0 1 2 3 7)), true)]⟩,
          ⟨⟨0, 0, 1⟩, obsState,
            [((.op (.fma 0 1 2 3 7)), true)]⟩] 1 =
          some ⟨⟨0, 0, 1⟩, obsState,
            [((.op (.fma 0 1 2 3 7)), true)]⟩ := rfl
      rw [hget1] at ha
      rw [hget0] at hb
      cases ha
      cases hb
      intro h
      exact absurd (congrArg KernelLaneId.lane h) h10
    · exact (hne rfl).elim
  · exact GridRun.done _
  · have hempty : gridRunEvents
        ([] : List (GridStepLabel × List KernelMemEvent)) = [] := rfl
    rw [hempty]
    intro e₁ h₁
    cases h₁

theorem gridDrfSc_refused : GridDrfScRefusedAussage := by
  refine ⟨tripleKernel, tripleDispatch,
    [.branch (.laneLess 4) [.op (.subgroup .shuffle 0 1 2 3 7)] []],
    writeEv ⟨0, 0, 0⟩ .group 5 1, readEv ⟨0, 0, 1⟩ .group 5 0,
    rfl, ?_, ?_⟩
  · have hle : perfBodyCost [.branch (.laneLess 4)
        [.op (.subgroup .shuffle 0 1 2 3 7)] []] ≤ 100 := by
      simp only [perfBodyCost, perfOpCost]
      omega
    have hdisc : perfBodyDisciplined [.branch (.laneLess 4)
        [.op (.subgroup .shuffle 0 1 2 3 7)] []] = true := by
      simp only [perfBodyDisciplined, perfStmtsDisciplined, perfOpIssue,
        perfOpWait, perfOpReads]
      rfl
    have hconv : perfBodyConvergent [.branch (.laneLess 4)
        [.op (.subgroup .shuffle 0 1 2 3 7)] []] = false := by
      simp only [perfBodyConvergent, perfStmtsConvergent,
        perfOpNeedsConvergence]
      rfl
    have hstatic : perfStaticSizesOk tripleKernel = true := rfl
    have hisAcc : perfDecisionAccepted
        (kernelDecision tripleKernel.base) = true := rfl
    exact perfCheck_nonConvergent _ _ _ 100 rfl rfl hstatic hisAcc hle
      hdisc hconv
  · refine ⟨rfl, rfl, ?_, rfl, Or.inl rfl⟩
    have h01 : (0 : Nat) ≠ 1 := by decide
    intro h
    exact absurd (congrArg KernelLaneId.lane h) h01

end Gabbro.Core.Ast.LowLevel.AccelRuns
