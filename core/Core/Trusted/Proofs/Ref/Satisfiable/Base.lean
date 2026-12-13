module

public import Core.Trusted.RunGuarantees
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Proofs.Ref.NonEmpty

/-
  Tools for the satisfiability of the guarantees of A on concrete runs: a run is checked step by step from the
  left; a run of one context is race-free, since program order orders any two of its steps; a run whose cells
  all have at most one word keeps its cells apart; and a run without a crash has no crash image to check.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The bundle of guarantees the satisfiability witnesses below establish for a run of A: the nineteen
    guarantees of `RunGuarantees`, its explicit forms of the guarantees B states separately
    (`RunGuaranteesExtra`), declared releases, protocols and reach. The goal states two further conjuncts
    for a run of A (`CrashScoped` and `SwitchesDeclared`, in `CodeModel.AGuarantees`), which this bundle
    does not claim; `aGuaranteesForm_erfuellbar` below witnesses the abstract conjunct form of that bundle
    jointly satisfiable (on the one-step allocation run below, with a plain instead of the device-extended decl
    for reach). -/
def ABundle (decl : Decl) (hw : Hw) (init : State) (run : Run) : Prop :=
  RunGuarantees decl init run hw ∧ RunGuaranteesExtra init run ∧ ReleasesDeclared decl init run ∧
    Gabbro.Core.Axiomatic.ProtocolsKept decl.protocol run ∧ ReachKept decl init run

theorem allSteps_done {P : State → Step → Prop} (s : State) : AllSteps s [] P := by
  intro k st hk
  cases hk

theorem allSteps_step {P : State → Step → Prop} {s : State} {r : Step} {rs : Run}
    (h0 : P s r) (h1 : AllSteps (r.apply s) rs P) : AllSteps s (r :: rs) P := by
  intro k st hk
  cases k with
  | zero =>
    have hr : r = st := Option.some.inj hk
    subst hr
    exact h0
  | succ k => exact h1 k st hk

theorem lt_of_getElem?_some {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length := by
  apply Nat.lt_of_not_le
  intro hn
  rw [List.getElem?_eq_none hn] at h
  cases h

theorem some_of_bind_some {α β : Type} {o : Option α} {f : α → Option β} {b : β} (h : o.bind f = some b) :
    ∃ a, o = some a := by
  cases ho : o with
  | none =>
    rw [ho] at h
    cases h
  | some a => exact ⟨a, rfl⟩

/-- In a run of one context, program order orders every step of the context before a later one. -/
theorem stepHb_of_oneCtx {run : Run} {c : Ctx} (h : ∀ r ∈ run, r.ctx = c) {i j : Nat} {a b : Step}
    (hij : i < j) (hi : run[i]? = some a) (hj : run[j]? = some b) (ha : a.ofHw = false) (hb : b.ofHw = false) :
    StepHb run i j :=
  StepHb.po hij hi hj (by rw [h _ (List.mem_of_getElem? hi), h _ (List.mem_of_getElem? hj)]) ha hb

theorem ofHw_of_capUsed {r : Step} {u : Cap} (h : r.capUsed = some u) : r.ofHw = false := by
  cases r <;> first | rfl | cases h

theorem ofHw_of_capEnded {r : Step} {e : Cap} (h : r.capEnded = some e) : r.ofHw = false := by
  cases r <;> first | rfl | cases h

theorem ofHw_of_touchStep {r : Step} {l : Loc} (h : r.ReadsMem l ∨ r.WritesMem l) : r.ofHw = false := by
  cases r <;> first | rfl | (rcases h with h | h <;> cases h)

/-- A run of one context is race-free. -/
theorem raceFree_of_oneCtx {init : State} {run : Run} {c : Ctx} (h : ∀ r ∈ run, r.ctx = c) :
    RaceFree init run := by
  refine ⟨fun i j hr => ?_, fun i f c' cap e hi _ he _ _ hfi => ?_, fun i c' d' z cz e hi hz hzi _ =>
    stepHb_of_oneCtx h hzi hz hi rfl rfl, fun w z c' v ev a d cz e hw _ hz hwz _ _ _ =>
    stepHb_of_oneCtx h hwz hw hz rfl rfl⟩
  · rcases hr with ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hi, hj, hc, _, hn1, hn2⟩ |
      ⟨u, e, hu, he, _, _, hij, hn⟩ | ⟨c', key, dest, e, hi', he, _, hij, hn⟩ |
      ⟨c', v, ev, a, d, c'', e, hi4, hj, _, _, hn1, hn2⟩ |
      ⟨ri, l, c2, v2, e2, a2, d2, hri, htouch, hj5, _, _, hn1, hn2⟩ |
      ⟨ri, rj, l, hri, hrj, hw6, ht6, hne6, hn1, hn2⟩ |
      ⟨c', a, b, d, e, hi7, he, _, hij, hn⟩ |
      ⟨c', key, n, p, al, d, e, hi8, he, _, hij, hn⟩ |
      ⟨ri9, l9, c9, e9, hri9, ht9, hj9, _, _, hn1, hn2⟩
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hi hj rfl rfl)
      · subst heq
        rw [hi] at hj
        cases hj
        exact hc.2.1 rfl
      · exact hn2 (stepHb_of_oneCtx h hgt hj hi rfl rfl)
    · rcases some_of_bind_some hu with ⟨a, ha⟩
      rcases some_of_bind_some he with ⟨b, hb⟩
      rw [ha] at hu
      rw [hb] at he
      exact hn (stepHb_of_oneCtx h hij ha hb (ofHw_of_capUsed hu) (ofHw_of_capEnded he))
    · rcases some_of_bind_some he with ⟨b, hb⟩
      rw [hb] at he
      exact hn (stepHb_of_oneCtx h hij hi' hb rfl (ofHw_of_capEnded he))
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hi4 hj rfl rfl)
      · subst heq
        rw [hi4] at hj
        cases hj
      · exact hn2 (stepHb_of_oneCtx h hgt hj hi4 rfl rfl)
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hri hj5 (ofHw_of_touchStep htouch) rfl)
      · subst heq
        rw [hri] at hj5
        cases hj5
        rcases htouch with ht | ht <;> cases ht
      · exact hn2 (stepHb_of_oneCtx h hgt hj5 hri rfl (ofHw_of_touchStep htouch))
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hri hrj (ofHw_of_touchStep (Or.inr hw6)) (ofHw_of_touchStep ht6))
      · exact absurd heq hne6
      · exact hn2 (stepHb_of_oneCtx h hgt hrj hri (ofHw_of_touchStep ht6) (ofHw_of_touchStep (Or.inr hw6)))
    · rcases some_of_bind_some he with ⟨b', hb'⟩
      rw [hb'] at he
      exact hn (stepHb_of_oneCtx h hij hi7 hb' rfl (ofHw_of_capEnded he))
    · rcases some_of_bind_some he with ⟨b', hb'⟩
      rw [hb'] at he
      exact hn (stepHb_of_oneCtx h hij hi8 hb' rfl (ofHw_of_capEnded he))
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hri9 hj9 (ofHw_of_touchStep ht9) rfl)
      · subst heq
        rw [hri9] at hj9
        cases hj9
        rcases ht9 with ht | ht <;> cases ht
      · exact hn2 (stepHb_of_oneCtx h hgt hj9 hri9 rfl (ofHw_of_touchStep ht9))
  · rcases some_of_bind_some he with ⟨b, hb⟩
    rw [hb] at he
    exact stepHb_of_oneCtx h hfi hb hi (ofHw_of_capEnded he) rfl

/-- The step creates a cell of at most one word, or creates none. -/
def Step.smallCells : Step → Bool
  | .alloc _ base size .. => Nat.ble size 1 && Nat.ble 1 size && Nat.ble (base + size) (2 ^ 64)
  | _ => true

theorem cells_small_step {s : State} {r : Step} (hr : r.smallCells = true)
    (hs : ∀ b cell, s.cells b = some cell → 0 < cell.size ∧ cell.size ≤ 1 ∧ b + cell.size ≤ 2 ^ 64) :
    ∀ b cell, (r.apply s).cells b = some cell → 0 < cell.size ∧ cell.size ≤ 1 ∧ b + cell.size ≤ 2 ^ 64 := by
  intro b cell hb
  cases r with
  | alloc c base size label kind purpose dur layout exec =>
    simp only [Step.apply, upd] at hb
    by_cases hbeq : b = base
    · rw [if_pos hbeq] at hb
      cases hb
      subst hbeq
      show 0 < size ∧ size ≤ 1 ∧ b + size ≤ 2 ^ 64
      simp only [Step.smallCells, Bool.and_eq_true] at hr
      obtain ⟨⟨hleB, hgeB⟩, hbndB⟩ := hr
      exact ⟨by have hge := Nat.le_of_ble_eq_true hgeB; omega,
        Nat.le_of_ble_eq_true hleB, Nat.le_of_ble_eq_true hbndB⟩
    · rw [if_neg hbeq] at hb
      exact hs b cell hb
  | free c via dur =>
    simp only [Step.apply, upd] at hb
    by_cases hbeq : b = via.loc
    · rw [if_pos hbeq] at hb
      cases h : s.cells via.loc with
      | none =>
        rw [h] at hb
        cases hb
      | some x =>
        rw [h] at hb
        cases hb
        subst hbeq
        exact hs _ x h
    · rw [if_neg hbeq] at hb
      exact hs b cell hb
  | quarantine c via =>
    simp only [Step.apply, upd] at hb
    by_cases hbeq : b = via.loc
    · rw [if_pos hbeq] at hb
      cases h : s.cells via.loc with
      | none =>
        rw [h] at hb
        cases hb
      | some x =>
        rw [h] at hb
        cases hb
        subst hbeq
        exact hs _ x h
    · rw [if_neg hbeq] at hb
      exact hs b cell hb
  | revoke c via =>
    simp only [Step.apply, upd] at hb
    by_cases hbeq : b = via.loc
    · rw [if_pos hbeq] at hb
      cases h : s.cells via.loc with
      | none =>
        rw [h] at hb
        cases hb
      | some x =>
        rw [h] at hb
        cases hb
        subst hbeq
        exact hs _ x h
    · rw [if_neg hbeq] at hb
      exact hs b cell hb
  | crash =>
    simp only [Step.apply] at hb
    cases h : s.cells b with
    | none =>
      rw [h] at hb
      cases hb
    | some x =>
      rw [h] at hb
      cases hb
      exact hs _ x h
  | _ => exact hs b cell hb

theorem cells_small_after {s : State} {run : Run} (hr : run.all Step.smallCells = true)
    (hs : ∀ b cell, s.cells b = some cell → 0 < cell.size ∧ cell.size ≤ 1 ∧ b + cell.size ≤ 2 ^ 64) :
    ∀ b cell, (s.after run).cells b = some cell →
      0 < cell.size ∧ cell.size ≤ 1 ∧ b + cell.size ≤ 2 ^ 64 := by
  induction run generalizing s with
  | nil => exact hs
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hr
    exact ih (s := r.apply s) hr.2 (cells_small_step hr.1 hs)

/-- In a run whose cells have at most one word, distinct cells never overlap. -/
theorem disjointRun_of_small {init : State} {run : Run} (hr : run.all Step.smallCells = true)
    (hs : ∀ b cell, init.cells b = some cell → 0 < cell.size ∧ cell.size ≤ 1 ∧ b + cell.size ≤ 2 ^ 64) :
    DisjointRun init run := by
  have ht : ∀ n, (run.take n).all Step.smallCells = true := fun n =>
    List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hr x (List.mem_of_mem_take hx)
  refine ⟨?_, ?_⟩
  · intro n _ b cell hb
    have hcell := cells_small_after (ht n) hs b cell hb
    exact ⟨hcell.1, hcell.2.2⟩
  · intro n _ b b' cell cell' hb hb' hne _ _
    have h1 := (cells_small_after (ht n) hs b cell hb).2.1
    have h2 := (cells_small_after (ht n) hs b' cell' hb').2.1
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl (Nat.le_trans (Nat.add_le_add_left h1 b) (Nat.succ_le_of_lt h))
    · exact Or.inr (Nat.le_trans (Nat.add_le_add_left h2 b') (Nat.succ_le_of_lt h))

/-- A run without a crash has no crash image to check. -/
theorem crashImages_of_noCrash {decl : Decl} {init : State} {run : Run} (h : ∀ k : Nat, run[k]? ≠ some Step.crash) :
    CrashImages decl init run := fun k hk => absurd hk (h k)

/-- A run without a lock acquisition keeps every lock exclusive. -/
theorem lockExclusive_of_noAcquire {run : Run} (h : ∀ (k : Nat) c l r, run[k]? ≠ some (Step.lockAcquire c l r)) :
    LockExclusiveRun run := fun i _ c _ l r _ _ hi _ => absurd hi (h i c l r)

/-- Without a declared protocol every run keeps its protocols. -/
theorem protocolsKept_none {run : Run} : Gabbro.Core.Axiomatic.ProtocolsKept (fun _ => none) run := by
  intro _ _ h
  cases h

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

/-- A memory-safe run is typed. -/
theorem typedRun_of_memorySafe {init : State} {run : Run} (h : MemorySafe init run) : TypedRun init run := by
  intro k st hk
  have hm := h k st hk
  cases st with
  | access c via ev a d =>
    obtain ⟨_, _, cell, h1, hlo, _, _, h5, h6, _⟩ := hm
    exact ⟨cell, h1, hlo, h5, h6⟩
  | free c via d => exact hm.2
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
def allocRun : Run := [.alloc 0 1 1 1 .data 0 0 oneWordLayout false]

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
      change [Step.alloc 0 1 1 1 .data 0 0 oneWordLayout false][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  · intro i j _ _ dest _ a b _ hi
    have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    cases i with
    | zero => cases hi
    | succ i =>
      change [Step.alloc 0 1 1 1 .data 0 0 oneWordLayout false][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  · intro i j _ _ dest _ via hi
    have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    cases i with
    | zero => cases hi
    | succ i =>
      change [Step.alloc 0 1 1 1 .data 0 0 oneWordLayout false][i + 1]? = some _ at hi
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
  refine ⟨fun _ cap hcap => ?_, fun c base size label kind purpose d ly ex b n _ hd _ _ => ?_⟩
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
      typedRun_of_memorySafe allocRun_memorySafe, ?_, ?_,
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
