module

public import Core.Trusted.RunGuarantees
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Proofs.Ref.NonEmpty
public import Core.Trusted.Proofs.Ref.Satisfiable.BaseCore
public import Core.Trusted.Proofs.AB.Inv.Cells
public import Core.Trusted.Proofs.AB.Read.Forward

/-
  Tools for the satisfiability of the guarantees of A on concrete runs: a run is checked step by step from the
  left; a run of one context is race-free, since program order orders any two of its steps; a run whose cells
  all have at most one word keeps its cells apart; and a run without a crash has no crash image to check.
-/

@[expose] public section

namespace Gabbro.Core.Ref


/-- The duration a step charges to a budget or hold limit: only a tick charges. -/
def Step.archDur : Step → Nat
  | .tick _ d _ => d
  | _ => 0
/-- The step is a crash. -/
def Step.isCrash : Step → Bool
  | .crash => true
  | .crashWarm => true
  | _ => false

theorem noCrash_of_all {run : Run} (h : (run.all fun r => !r.isCrash) = true) :
    ∀ k : Nat, run[k]? ≠ some Step.crash ∧ run[k]? ≠ some Step.crashWarm := by
  intro k
  constructor <;> intro hk <;>
    (have hc := List.all_eq_true.mp h _ (List.mem_of_getElem? hk); cases hc)

theorem oneCtx_of_all {run : Run} {c : Ctx} (h : (run.all fun r => r.ctx == c) = true) : ∀ r ∈ run, r.ctx = c :=
  fun r hr => Nat.eq_of_beq_eq_true (List.all_eq_true.mp h r hr)

/-- A step adds at most its duration to the elapsed time of a domain. -/
theorem elapsed_step (s : State) (r : Step) (d : Domain) (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (r.apply s).elapsed d ≤ s.elapsed d + r.dur := by
  cases r with
  | restore snap => exact absurd rfl (hr snap)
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

theorem elapsed_after (s : State) (run : Run) (d : Domain)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    (s.after run).elapsed d ≤ s.elapsed d + (run.map Step.dur).sum := by
  revert hres
  induction run generalizing s with
  | nil =>
    intro _
    exact Nat.le_add_right _ _
  | cons r rest ih =>
    intro hres
    have h1 := ih (r.apply s) (fun snap hmem => hres snap (List.mem_cons_of_mem r hmem))
    have h2 := elapsed_step s r d (fun snap heq => hres snap (heq ▸ List.mem_cons_self))
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans h1 (by omega)

/-- A step adds at most its architectural duration to the architectural elapsed time of a domain. -/
theorem archElapsed_step (s : State) (r : Step) (d : Domain)
    (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (r.apply s).archElapsed d ≤ s.archElapsed d + r.archDur := by
  cases r with
  | restore snap => exact absurd rfl (hr snap)
  | tick c dur =>
    show (upd s.archElapsed (s.dom c) (s.archElapsed (s.dom c) + dur)) d ≤ s.archElapsed d + dur
    simp only [upd]
    split
    · next h =>
      subst h
      exact Nat.le_refl _
    · exact Nat.le_add_right _ _
  | _ => exact Nat.le_add_right _ _

theorem archElapsed_after (s : State) (run : Run) (d : Domain)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    (s.after run).archElapsed d ≤ s.archElapsed d + (run.map Step.archDur).sum := by
  revert hres
  induction run generalizing s with
  | nil =>
    intro _
    exact Nat.le_add_right _ _
  | cons r rest ih =>
    intro hres
    have h1 := ih (r.apply s) (fun snap hmem => hres snap (List.mem_cons_of_mem r hmem))
    have h2 := archElapsed_step s r d (fun snap heq => hres snap (heq ▸ List.mem_cons_self))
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
    (h0 : ∀ d, init.archElapsed d = 0) (hb : ∀ d b, budget d = some b → (run.map Step.archDur).sum ≤ b)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    BudgetsMet budget init run := by
  intro d b hd j k _ _
  have h1 := archElapsed_after init (run.take k) d
    (fun snap hmem => hres snap (List.mem_of_mem_take hmem))
  have h2 := sum_take_le_arch run k
  have h3 := hb d b hd
  rw [h0 d] at h1
  omega

/-- No step changes the durable region a state records. -/
theorem durRegion_after (s : State) (run : Run) (hres : ∀ snap : Snap, .restore snap ∉ run) :
    (s.after run).durRegion = s.durRegion := by
  revert hres
  induction run generalizing s with
  | nil =>
    intro _
    rfl
  | cons r rest ih =>
    intro hres
    show ((Step.apply s r).after rest).durRegion = s.durRegion
    rw [ih (Step.apply s r) (fun snap hmem => hres snap (List.mem_cons_of_mem r hmem))]
    cases r with
    | restore snap => exact absurd (List.mem_cons_self) (hres snap)
    | _ => rfl

/-- A memory-safe run from the empty start state is typed: every cell in it was allocated by the
    run, so its layout widths are positive by the allocation clause of memory safety. -/
theorem typedRun_of_memorySafe {dom : Ctx → Domain} {run : Run}
    (h : MemorySafe (State.empty dom) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) : TypedRun (State.empty dom) run := by
  intro k st hk
  have hm := h k st hk
  cases st with
  | access c via ev a d =>
    obtain ⟨_, _, cell, h1, hlo, hlt, _, h5, h6, h7⟩ := hm
    have hklt : k < run.length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨n, c', du, shp', hnlt, hev⟩ :=
      Gabbro.Core.AB.cells_created_kind dom run hres k (Nat.le_of_lt hklt) via.loc cell h1
    have hposw : ∀ off ty w, off < cell.size → cell.layout off = some (ty, w) → 0 < w := by
      rcases hev with hev | ⟨content, hev⟩
      · obtain ⟨hnl, hsn⟩ := Gabbro.Core.AB.reading_at hev
        have hmsn := Gabbro.Core.AB.allSteps_at h hnl
        revert hsn hmsn
        generalize run[n] = rn
        intro hsn hmsn
        cases rn with
        | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _
          rw [hly0]
          intro off ty w hoff hl
          exact (hmsn.2.2.2.2.2.1 off ty w (hs0.symm ▸ hoff) hl).1
        | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp content0 =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _ _
          rw [hly0]
          intro off ty w _ hl
          exact hmsn.2.2.2.2.2.1 off ty w hl
        | _ => cases hsn
      · obtain ⟨hnl, hsn⟩ := Gabbro.Core.AB.reading_at hev
        have hmsn := Gabbro.Core.AB.allSteps_at h hnl
        revert hsn hmsn
        generalize run[n] = rn
        intro hsn hmsn
        cases rn with
        | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _
          rw [hly0]
          intro off ty w hoff hl
          exact (hmsn.2.2.2.2.2.1 off ty w (hs0.symm ▸ hoff) hl).1
        | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp content0 =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _ _
          rw [hly0]
          intro off ty w _ hl
          exact hmsn.2.2.2.2.2.1 off ty w hl
        | _ => cases hsn
    exact ⟨cell, h1, hlo, h5, h6, hposw (ev.loc - via.loc) ev.ty ev.width ((Nat.sub_lt_iff_lt_add' hlo).mpr hlt) h5, h7⟩
  | devWrite c via ev =>
    obtain ⟨_, _, _, cell, h1, hlo, hlt, _, h5, h6, h7⟩ := hm
    have hklt : k < run.length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨n, c', du, shp', hnlt, hev⟩ :=
      Gabbro.Core.AB.cells_created_kind dom run hres k (Nat.le_of_lt hklt) via.loc cell h1
    have hposw : ∀ off ty w, off < cell.size → cell.layout off = some (ty, w) → 0 < w := by
      rcases hev with hev | ⟨content, hev⟩
      · obtain ⟨hnl, hsn⟩ := Gabbro.Core.AB.reading_at hev
        have hmsn := Gabbro.Core.AB.allSteps_at h hnl
        revert hsn hmsn
        generalize run[n] = rn
        intro hsn hmsn
        cases rn with
        | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _
          rw [hly0]
          intro off ty w hoff hl
          exact (hmsn.2.2.2.2.2.1 off ty w (hs0.symm ▸ hoff) hl).1
        | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp content0 =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _ _
          rw [hly0]
          intro off ty w _ hl
          exact hmsn.2.2.2.2.2.1 off ty w hl
        | _ => cases hsn
      · obtain ⟨hnl, hsn⟩ := Gabbro.Core.AB.reading_at hev
        have hmsn := Gabbro.Core.AB.allSteps_at h hnl
        revert hsn hmsn
        generalize run[n] = rn
        intro hsn hmsn
        cases rn with
        | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _
          rw [hly0]
          intro off ty w hoff hl
          exact (hmsn.2.2.2.2.2.1 off ty w (hs0.symm ▸ hoff) hl).1
        | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp content0 =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _ _
          rw [hly0]
          intro off ty w _ hl
          exact hmsn.2.2.2.2.2.1 off ty w hl
        | _ => cases hsn
    exact ⟨cell, h1, hlo, h5, fun _ => h6, hposw (ev.loc - via.loc) ev.ty ev.width ((Nat.sub_lt_iff_lt_add' hlo).mpr hlt) h5, h7⟩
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
    (hsw : (run.all fun r => !r.isSwitch) = true)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    BoundsMet decl init run := by
  intro k st hk
  refine ⟨fun d lim hd => ?_, fun l lim c rank hl _ => ?_, fun c d shp hr => ?_⟩
  rotate_right
  · subst hr
    have := List.all_eq_true.mp hsw _ (List.mem_of_getElem? hk)
    cases this
  · rw [hm d] at hd
    cases hd
  · rw [after_take_succ hk]
    have h1 := archElapsed_after init (run.take (k + 1)) ((init.after (run.take (k + 1))).dom c)
      (fun snap hmem => hres snap (List.mem_of_mem_take hmem))
    have h1' := archElapsed_after init (run.take (k + 1)) ((init.after (run.take (k + 1))).acquiredDom l)
      (fun snap hmem => hres snap (List.mem_of_mem_take hmem))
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
  have hres : ∀ snap : Snap, .restore snap ∉ allocRun := fun snap hmem => by
    simp only [allocRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hmem
  unfold MemorySafe allocRun
  exact allSteps_step ⟨fun _ _ h => (by cases h), fun _ h => (by cases h),
    fun h => (by cases h), by omega, by show (1 : Nat) + 1 ≤ 2 ^ 64; omega,
    fun off ty w _ hl => ⟨oneWordLayout_pos off ty w hl, oneWordLayout_fits off ty w hl⟩,
    fun _ _ hd => (by first | cases hd | (rw [durRegion_after _ _ hres] at hd; cases hd))⟩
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
      raceFree_of_oneCtx hctx (noDrain_of_all rfl), budgetsMet_none, ⟨?_, requiredOrdered_of_all rfl⟩, ?_,
      crashImages_of_noCrash (noCrash_of_all rfl), ?_, boundsMet_trivial, allocRun_faithful, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      typedRun_of_memorySafe allocRun_memorySafe (by intro snap hmem; simp only [allocRun, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, reduceCtorEq] at hmem), ?_, ?_,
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
