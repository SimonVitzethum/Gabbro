module

public import Core.Trusted.RunGuarantees
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Proofs.Ref.NonEmpty
public import Core.Trusted.Proofs.Ref.Satisfiable.BaseCore

/-
  Tools for the satisfiability of the guarantees of A on concrete runs: a run is checked step by step from the
  left; a run of one context is race-free, since program order orders any two of its steps; a run whose cells
  all have at most one word keeps its cells apart; and a run without a crash has no crash image to check.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The step is a crash. -/
def Step.isCrash : Step → Bool
  | .crash => true
  | _ => false

theorem noCrash_of_all {run : Run} (h : (run.all fun r => !r.isCrash) = true) : ∀ k : Nat, run[k]? ≠ some Step.crash := by
  intro k hk
  have hc := List.all_eq_true.mp h _ (List.mem_of_getElem? hk)
  cases hc

theorem oneCtx_of_all {run : Run} {c : Ctx} (h : (run.all fun r => r.ctx == c) = true) : ∀ r ∈ run, r.ctx = c :=
  fun r hr => Nat.eq_of_beq_eq_true (List.all_eq_true.mp h r hr)

/-- A step adds at most its duration to the elapsed time of a domain. -/
theorem elapsed_step (s : State) (r : Step) (d : Domain) : (r.apply s).elapsed d ≤ s.elapsed d + r.dur := by
  cases r with
  | tick c dur =>
    show (upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur)) d ≤ s.elapsed d + dur
    simp only [upd]
    split
    · next h =>
      subst h
      exact Nat.le_refl _
    · exact Nat.le_add_right _ _
  | spec c _ _ _ _ _ durSum =>
    show (upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + durSum)) d ≤ s.elapsed d + durSum
    simp only [upd]
    split
    · next h =>
      subst h
      exact Nat.le_refl _
    · exact Nat.le_add_right _ _
  | _ => exact Nat.le_add_right _ _

theorem elapsed_after (s : State) (run : Run) (d : Domain) :
    (s.after run).elapsed d ≤ s.elapsed d + (run.map Step.dur).sum := by
  induction run generalizing s with
  | nil => exact Nat.le_add_right _ _
  | cons r rest ih =>
    have h1 := ih (r.apply s)
    have h2 := elapsed_step s r d
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans h1 (by omega)

/-- A step adds at most its architectural duration to the architectural elapsed time of a domain. -/
theorem archElapsed_step (s : State) (r : Step) (d : Domain) :
    (r.apply s).archElapsed d ≤ s.archElapsed d + r.archDur := by
  cases r with
  | tick c dur =>
    show (upd s.archElapsed (s.dom c) (s.archElapsed (s.dom c) + dur)) d ≤ s.archElapsed d + dur
    simp only [upd]
    split
    · next h =>
      subst h
      exact Nat.le_refl _
    · exact Nat.le_add_right _ _
  | _ => exact Nat.le_add_right _ _

theorem archElapsed_after (s : State) (run : Run) (d : Domain) :
    (s.after run).archElapsed d ≤ s.archElapsed d + (run.map Step.archDur).sum := by
  induction run generalizing s with
  | nil => exact Nat.le_add_right _ _
  | cons r rest ih =>
    have h1 := ih (r.apply s)
    have h2 := archElapsed_step s r d
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans h1 (by omega)

theorem sum_take_le (run : Run) (k : Nat) : ((run.take k).map Step.dur).sum ≤ (run.map Step.dur).sum := by
  have h := congrArg (fun l : Run => (l.map Step.dur).sum) (List.take_append_drop k run)
  simp only [List.map_append, List.sum_append] at h
  omega

theorem sum_take_le_arch (run : Run) (k : Nat) :
    ((run.take k).map Step.archDur).sum ≤ (run.map Step.archDur).sum := by
  have h := congrArg (fun l : Run => (l.map Step.archDur).sum) (List.take_append_drop k run)
  simp only [List.map_append, List.sum_append] at h
  omega

theorem after_take_succ {init : State} {run : Run} {k : Nat} {st : Step} (hk : run[k]? = some st) :
    st.apply (init.after (run.take k)) = init.after (run.take (k + 1)) := by
  rw [List.take_succ, hk]
  simp only [State.after, Option.toList, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A run whose ticks add up to at most every declared budget meets its budgets. -/
theorem budgetsMet_of_total {budget : Domain → Option Nat} {init : State} {run : Run}
    (h0 : ∀ d, init.archElapsed d = 0) (hb : ∀ d b, budget d = some b → (run.map Step.archDur).sum ≤ b) :
    BudgetsMet budget init run := by
  intro d b hd j k _ _
  have h1 := archElapsed_after init (run.take k) d
  have h2 := sum_take_le_arch run k
  have h3 := hb d b hd
  rw [h0 d] at h1
  omega


/-- No step changes the durable region a state records. -/
theorem durRegion_after (s : State) (run : Run) : (s.after run).durRegion = s.durRegion := by
  induction run generalizing s with
  | nil => rfl
  | cons r rest ih =>
    show ((Step.apply s r).after rest).durRegion = s.durRegion
    rw [ih]
    cases r <;> rfl

/-- In a memory-safe run whose initial cells have positive layout widths, every cell present after
    `k` steps has positive layout widths: an allocation creates its cell with the layout the
    `memorySafeAt` clause of the allocation bounds below, and the steps that change a cell's state
    keep its layout. -/
theorem layout_pos_after {init : State} {run : Run} (h : MemorySafe init run)
    (hinit : ∀ b cell off ty w, init.cells b = some cell → cell.layout off = some (ty, w) → 0 < w) :
    ∀ k b cell, (init.after (run.take k)).cells b = some cell →
      ∀ off ty w, cell.layout off = some (ty, w) → 0 < w := by
  intro k
  induction k with
  | zero =>
    intro b cell hc off ty w hl
    simp only [List.take_zero, State.after, List.foldl_nil] at hc
    exact hinit b cell off ty w hc hl
  | succ k ih =>
    intro b cell hc off ty w hl
    cases hk : run[k]? with
    | none =>
      rw [List.take_succ, hk] at hc
      simp only [Option.toList_none, List.append_nil, State.after] at hc
      exact ih b cell hc off ty w hl
    | some st =>
      rw [← after_take_succ hk] at hc
      have hm := h k st hk
      cases st with
      | alloc c base size label kind purpose dur layout exec shp =>
        simp only [Step.apply, upd] at hc
        by_cases hb : b = base
        · subst hb
          rw [if_pos rfl] at hc
          simp only [Option.some.injEq] at hc
          subst hc
          exact hm.2.2.2.2.2.1 off ty w hl
        · rw [if_neg hb] at hc
          exact ih b cell hc off ty w hl
      | free c via dur shp =>
        simp only [Step.apply, upd] at hc
        by_cases hb : b = via.loc
        · subst hb
          rw [if_pos rfl] at hc
          cases hold : (init.after (run.take k)).cells via.loc with
          | none => simp only [hold, Option.map_none] at hc; cases hc
          | some old =>
            simp only [hold, Option.map_some, Option.some.injEq] at hc
            subst hc
            exact ih via.loc old hold off ty w hl
        · rw [if_neg hb] at hc
          exact ih b cell hc off ty w hl
      | quarantine c via =>
        simp only [Step.apply, upd] at hc
        by_cases hb : b = via.loc
        · subst hb
          rw [if_pos rfl] at hc
          cases hold : (init.after (run.take k)).cells via.loc with
          | none => simp only [hold, Option.map_none] at hc; cases hc
          | some old =>
            simp only [hold, Option.map_some, Option.some.injEq] at hc
            subst hc
            exact ih via.loc old hold off ty w hl
        · rw [if_neg hb] at hc
          exact ih b cell hc off ty w hl
      | revoke c via =>
        simp only [Step.apply, upd] at hc
        by_cases hb : b = via.loc
        · subst hb
          rw [if_pos rfl] at hc
          cases hold : (init.after (run.take k)).cells via.loc with
          | none => simp only [hold, Option.map_none] at hc; cases hc
          | some old =>
            simp only [hold, Option.map_some, Option.some.injEq] at hc
            subst hc
            exact ih via.loc old hold off ty w hl
        · rw [if_neg hb] at hc
          exact ih b cell hc off ty w hl
      | crash =>
        simp only [Step.apply] at hc
        cases hold : (init.after (run.take k)).cells b with
        | none => simp only [hold, Option.map_none] at hc; cases hc
        | some old =>
          simp only [hold, Option.map_some, Option.some.injEq] at hc
          subst hc
          exact ih b old hold off ty w hl
      | _ =>
        simp only [Step.apply] at hc
        exact ih b cell hc off ty w hl

/-- The empty start has no cell whose layout width could fail to be positive. -/
theorem layout_pos_empty (dom : Ctx → Domain) :
    ∀ b cell off ty w, (State.empty dom).cells b = some cell → cell.layout off = some (ty, w) → 0 < w := by
  intro b cell off ty w hc
  cases hc

/-- A memory-safe run is typed, from an initial state whose cells have positive layout widths
    (the empty start in particular). -/
theorem typedRun_of_memorySafe {init : State} {run : Run} (h : MemorySafe init run)
    (hinit : ∀ b cell off ty w, init.cells b = some cell → cell.layout off = some (ty, w) → 0 < w) :
    TypedRun init run := by
  intro k st hk
  have hm := h k st hk
  cases st with
  | access c via ev a d =>
    obtain ⟨_, _, cell, h1, hlo, _, _, h5, h6, hle⟩ := hm
    exact ⟨cell, h1, hlo, h5, h6, layout_pos_after h hinit k via.loc cell h1 _ _ _ h5, hle⟩
  | free c via d shp => exact hm.2
  | erase c via => exact hm.2
  | _ => exact True.intro


/-- The step switches domain. -/
def Step.isSwitch : Step → Bool
  | .switchDomain .. => true
  | _ => false

/-- Without memory limits, a run whose ticks add up to at most every declared hold limit meets its bounds. -/
theorem boundsMet_of_total {decl : Decl} {init : State} {run : Run} (hm : ∀ d, decl.memLimit d = none)
    (h0 : ∀ d, init.archElapsed d = 0) (hh : ∀ l lim, decl.holdLimit l = some lim → (run.map Step.archDur).sum ≤ lim)
    (hsw : (run.all fun r => !r.isSwitch) = true) :
    BoundsMet decl init run := by
  intro k st hk
  refine ⟨fun d lim hd => ?_, fun l lim c rank hl _ => ?_, fun c d hr => ?_⟩
  rotate_right
  · subst hr
    have := List.all_eq_true.mp hsw _ (List.mem_of_getElem? hk)
    cases this
  · rw [hm d] at hd
    cases hd
  · rw [after_take_succ hk]
    have h1 := archElapsed_after init (run.take (k + 1)) ((init.after (run.take (k + 1))).dom c)
    have h1' := archElapsed_after init (run.take (k + 1)) ((init.after (run.take (k + 1))).acquiredDom l)
    have h2 := sum_take_le_arch run (k + 1)
    have h3 := hh l lim hl
    rw [h0] at h1 h1'
    exact ⟨by omega, by omega⟩

/-- The step takes a lock. -/
def Step.isLockAcquire : Step → Bool
  | .lockAcquire .. => true
  | _ => false

theorem noAcquire_of_all {run : Run} (h : (run.all fun r => !r.isLockAcquire) = true) :
    ∀ (k : Nat) c l r, run[k]? ≠ some (Step.lockAcquire c l r) := by
  intro k c l r hk
  have hc := List.all_eq_true.mp h _ (List.mem_of_getElem? hk)
  cases hc

/-- A layout fitting one word: word `0` has type `0` and width `1`, and every other word has no layout. -/
def oneWordLayout : Nat → Option (Nat × Nat) := fun off => if off < 1 then some (0, 1) else none

theorem oneWordLayout_fits : ∀ off ty w, oneWordLayout off = some (ty, w) → off + w ≤ 1 := by
  intro off ty w hl
  simp only [oneWordLayout] at hl
  split at hl
  · cases hl
    omega
  · cases hl

theorem oneWordLayout_pos : ∀ off ty w, oneWordLayout off = some (ty, w) → 0 < w := by
  intro off ty w hl
  simp only [oneWordLayout] at hl
  split at hl
  · cases hl
    omega
  · cases hl

/-- Allocate one word of label `1` in context `0`: a nonempty run in which a cell really is created. -/
def allocRun : Run := [.alloc 0 1 1 1 .data 0 0 oneWordLayout false 0]

theorem allocRun_memorySafe : MemorySafe (State.empty fun _ => 0) allocRun := by
  unfold MemorySafe allocRun
  exact allSteps_step ⟨fun _ _ h => (by cases h), fun _ h => (by cases h),
    fun h => (by cases h), by omega, by show (1 : Nat) + 1 ≤ 2 ^ 64; omega, oneWordLayout_pos,
    fun _ _ hd => (by first | cases hd | (rw [durRegion_after] at hd; cases hd))⟩
    (allSteps_done _)

theorem allocRun_crypto : CryptoHygienic (State.empty fun _ => 0) allocRun := by
  unfold CryptoHygienic allocRun
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact allSteps_step True.intro (allSteps_done _)
  · intro i j _ _ dest _ _ ev _ _ hi
    have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    cases i with
    | zero => cases hi
    | succ i =>
      change [Step.alloc 0 1 1 1 .data 0 0 oneWordLayout false 0][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  · intro i j _ _ dest _ a b _ hi
    have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    cases i with
    | zero => cases hi
    | succ i =>
      change [Step.alloc 0 1 1 1 .data 0 0 oneWordLayout false 0][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  · intro i j _ _ dest _ via hi
    have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    cases i with
    | zero => cases hi
    | succ i =>
      change [Step.alloc 0 1 1 1 .data 0 0 oneWordLayout false 0][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi

theorem allocRun_faithful : Faithful (State.empty fun _ => 0) allocRun := by
  unfold Faithful allocRun
  exact allSteps_step True.intro (allSteps_done _)

theorem allocRun_reads : ReadsFromRealRun (State.empty fun _ => 0) allocRun := by
  unfold ReadsFromRealRun allocRun
  exact allSteps_step True.intro (allSteps_done _)

/-- The allocation run, with no declared durable region, keeps crash scoping: its only step uses no handle
    and creates no cell overlapping a durable region that was not declared. -/
theorem allocRun_crashScoped :
    CrashScoped none trivialDecl.outside (State.empty fun _ => 0) allocRun := by
  unfold CrashScoped allocRun
  refine allSteps_step ?_ (allSteps_done _)
  refine ⟨fun _ cap hcap => ?_, fun c base size label kind purpose d ly ex _shp b n _ hd _ _ => ?_⟩
  · cases hcap
  · cases hd

/-- The one-step allocation run keeps the whole bundle of guarantees of A in the form the goal states them,
    together with crash scoping (for no durable region) and declared switches (it switches nothing). -/
theorem allocRun_form :
    RunGuarantees trivialDecl (State.empty fun _ => 0) allocRun hwZero ∧
      RunGuaranteesExtra (State.empty fun _ => 0) allocRun ∧
      ReleasesDeclared trivialDecl (State.empty fun _ => 0) allocRun ∧
      Gabbro.Core.Axiomatic.ProtocolsKept trivialDecl.protocol allocRun ∧
      ReachKept trivialDecl (State.empty fun _ => 0) allocRun ∧
      CrashScoped none trivialDecl.outside (State.empty fun _ => 0) allocRun ∧
      SwitchesDeclared trivialDecl (State.empty fun _ => 0) allocRun := by
  have hctx : ∀ r ∈ allocRun, r.ctx = 0 := oneCtx_of_all rfl
  refine ⟨⟨allocRun_memorySafe, ?_, ?_, ?_, allocRun_crypto, ?_, ?_, ?_, ?_, ?_,
      raceFree_of_oneCtx hctx, budgetsMet_none, ⟨?_, requiredOrdered_of_all rfl⟩, ?_,
      crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, allocRun_faithful, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      typedRun_of_memorySafe allocRun_memorySafe (layout_pos_empty _), ?_, ?_,
      allSteps_step True.intro (allSteps_done _), ?_, allocRun_reads⟩, ?_, protocolsKept_none, ?_,
    allocRun_crashScoped, ?_⟩
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals exact True.intro

/-- The abstract conjunct form of the guarantees of A, with crash scoping and declared switches, is jointly
    satisfiable on a run in which the form really occurs: the one-step allocation run above. -/
theorem aGuaranteesForm_erfuellbar :
    ∃ decl hw init dur, RunGuarantees decl init allocRun hw ∧ RunGuaranteesExtra init allocRun ∧
      ReleasesDeclared decl init allocRun ∧ Gabbro.Core.Axiomatic.ProtocolsKept decl.protocol allocRun ∧
      ReachKept decl init allocRun ∧ CrashScoped dur decl.outside init allocRun ∧
      SwitchesDeclared decl init allocRun :=
  ⟨trivialDecl, hwZero, State.empty (fun _ => 0), none, allocRun_form⟩

end Gabbro.Core.Ref
