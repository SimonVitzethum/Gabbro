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

/-- A run in which no comparison is told keeps the count of revealed comparisons. -/
theorem releasesDeclared_of_silent {decl : Decl} {init : State} {steps : Run}
    (h : AllSteps init steps (releaseDeclaredAt decl))
    (hs : steps.all (fun r => match r with | .ctEq _ _ _ _ (some _) => false | _ => true) = true) :
    ReleasesDeclared decl init steps := by
  refine ⟨h, fun c i j _ => Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun k _ hk => ?_)) (Nat.zero_le _)⟩
  have hk2 := (Bool.and_eq_true_iff.mp hk).2
  cases hr : steps[k]? with
  | none => rw [hr] at hk2; cases hk2
  | some r =>
    rw [hr] at hk2
    have ha := List.all_eq_true.mp hs r (List.mem_of_getElem? hr)
    have ht : Step.tells c r = true := hk2
    cases r with
    | ctEq c' a b d told => cases told with
      | none => cases ht
      | some v => cases ha
    | _ => cases ht

/-- A run that releases nothing, neither by a send nor by a comparison, keeps what is declared to be released. -/
theorem releasesDeclared_of_quiet {decl : Decl} {init : State} {steps : Run}
    (hs : steps.all (fun r => match r with
      | .ctEq _ _ _ _ (some _) => false
      | .send _ _ _ released _ => !released
      | _ => true) = true) :
    ReleasesDeclared decl init steps := by
  refine releasesDeclared_of_silent ?_ (List.all_eq_true.mpr fun r hr => ?_)
  · induction steps generalizing init with
    | nil => exact allSteps_done _
    | cons r rs ih =>
      have ha := List.all_eq_true.mp hs
      refine allSteps_step ?_ (ih (List.all_eq_true.mpr fun q hq => ha q (List.mem_cons_of_mem _ hq)))
      have h1 := ha r List.mem_cons_self
      cases r with
      | send c m ch released a => cases released with
        | false => exact fun h => by cases h
        | true => cases h1
      | _ => exact True.intro
  · have ha := List.all_eq_true.mp hs r hr
    cases r with
    | ctEq c' a b d told => cases told with
      | none => rfl
      | some v => cases ha
    | _ => rfl

/-- A run of one context is race-free. -/
def Step.noDrain : Step → Bool
  | .drainDev _ => false
  | .drainDevTo .. => false
  | _ => true

theorem noDrain_of_all {run : Run} (h : (run.all Step.noDrain) = true) :
    ∀ l, Step.drainDev l ∉ run := by
  intro l hl
  have hd := List.all_eq_true.mp h _ hl
  cases hd

theorem noDrainTo_of_all {run : Run} (h : (run.all Step.noDrain) = true) :
    ∀ c v e val, Step.drainDevTo c v e val ∉ run := by
  intro c v e val hl
  have hd := List.all_eq_true.mp h _ hl
  cases hd

theorem raceFree_of_oneCtx {init : State} {run : Run} {c : Ctx} (h : ∀ r ∈ run, r.ctx = c)
    (hdrain : ∀ l, Step.drainDev l ∉ run)
    (hdrainTo : ∀ c v e val, Step.drainDevTo c v e val ∉ run) :
    RaceFree init run := by
  refine ⟨fun i j hr => ?_, fun i f c' cap e _shp hi _ he _ _ hfi => ?_, fun i c' d' z cz e _shp hi hz hzi _ =>
    Or.inl (stepHb_of_oneCtx h hzi hz hi rfl rfl), fun w z c' v ev a d cz e hw _ _ _ hz hwz _ _ _ =>
    stepHb_of_oneCtx h hwz hw hz rfl rfl, fun i f c' d' cap e _shp hi _ he _ _ hfi => ?_,
    fun i f via cz e hi hf hfi _ => ?_⟩
  · rcases hr with ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hi, hj, hc, _, hn1, hn2⟩ |
      ⟨u, e, hu, he, _, _, hij, hn⟩ | ⟨c', key, dest, e, hi', he, _, hij, hn⟩ |
      ⟨c', v, ev, a, d, c'', e, hi4, hj, _, _, _, _, hn1, hn2⟩ |
      ⟨ri, l, c2, v2, e2, a2, d2, hri, htouch, hj5, _, _, hn1, hn2⟩ |
      ⟨ri, rj, l, hri, hrj, hw6, ht6, hne6, hn1, hn2⟩ |
      ⟨c', a, b, d, t, e, hi7, he, _, hij, hn⟩ |
      ⟨c', key, n, p, al, d, e, hi8, he, _, hij, hn⟩ |
      ⟨ri9, l9, c9, e9, hri9, ht9, hj9, _, _, hn1, hn2⟩ |
      ⟨c10, v10, ev10, a10, d10, l10, cw10, vw10, ew10, hi10, hj10, _, _, _, _, hn1, hn2⟩ |
      ⟨l11, cw11, vw11, ew11, c11, v11, ev11, a11, d11, hi11, hj11, _, _, _, _, hn1, hn2⟩ |
      ⟨c12, v12, ev12, c12', e12, hi12, hj12, _, _, _, _, hn1, hn2⟩ |
      ⟨l13, cw13, vw13, ew13, c13, e13, hi13, hj13, _, _, _, _, _, _, hn1, hn2⟩ |
      ⟨c14, v14, ev14, a14, d14, cw14, vw14, ew14, val14, hi14, hj14, _, _, hn1, hn2⟩ |
      ⟨cw15, vw15, ew15, val15, c15, v15, ev15, a15, d15, hi15, hj15, _, _, hn1, hn2⟩ |
      ⟨cw16, vw16, ew16, val16, c16, e16, hi16, hj16, _, _, _, _, _, hn1, hn2⟩ |
      ⟨_, _, _, _, _, hi17, hj17, _, _, hij, hn⟩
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
    · exact (hdrain l10 (List.mem_of_getElem? hj10)).elim
    · exact (hdrain l11 (List.mem_of_getElem? hi11)).elim
    · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact hn1 (stepHb_of_oneCtx h hlt hi12 hj12 rfl rfl)
      · subst heq
        rw [hi12] at hj12
        cases hj12
      · exact hn2 (stepHb_of_oneCtx h hgt hj12 hi12 rfl rfl)
    · exact (hdrain l13 (List.mem_of_getElem? hi13)).elim
    · exact (hdrainTo cw14 vw14 ew14 val14 (List.mem_of_getElem? hj14)).elim
    · exact (hdrainTo cw15 vw15 ew15 val15 (List.mem_of_getElem? hi15)).elim
    · exact (hdrainTo cw16 vw16 ew16 val16 (List.mem_of_getElem? hi16)).elim
    · exact hn (stepHb_of_oneCtx h hij hi17 hj17 rfl rfl)
  · rcases some_of_bind_some he with ⟨b, hb⟩
    rw [hb] at he
    exact stepHb_of_oneCtx h hfi hb hi (ofHw_of_capEnded he) rfl
  · rcases some_of_bind_some he with ⟨b, hb⟩
    rw [hb] at he
    exact stepHb_of_oneCtx h hfi hb hi (ofHw_of_capEnded he) rfl
  · rcases some_of_bind_some hi with ⟨b, hb⟩
    rw [hb] at hi
    exact stepHb_of_oneCtx h hfi hf hb rfl (ofHw_of_capEnded hi)

/-- The step creates a cell of at most one word, or creates none. A `restore` is `false` here (not
    `true`): it rewinds to an arbitrary earlier state, whose cells need not be small, so excluding it is
    the stricter, realistic reading of the premise bundle. -/
def Step.smallCells : Step → Bool
  | .alloc _ base size .. => Nat.ble size 1 && Nat.ble 1 size && Nat.ble (base + size) (2 ^ 64)
  | .allocFresh _ base size .. => Nat.ble size 1 && Nat.ble 1 size && Nat.ble (base + size) (2 ^ 64)
  | .restore _ => false
  | _ => true

theorem cells_small_step {s : State} {r : Step} (hr : r.smallCells = true)
    (hs : ∀ b cell, s.cells b = some cell → 0 < cell.size ∧ cell.size ≤ 1 ∧ b + cell.size ≤ 2 ^ 64) :
    ∀ b cell, (r.apply s).cells b = some cell → 0 < cell.size ∧ cell.size ≤ 1 ∧ b + cell.size ≤ 2 ^ 64 := by
  intro b cell hb
  cases r with
  | alloc c base size label kind purpose dur layout exec shp =>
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
  | free c via dur shp =>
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
  | restore snap =>
    simp only [Step.smallCells] at hr
    cases hr
  | allocFresh c base size label kind purpose dur layout exec shp content =>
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
  | crashWarm =>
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
theorem crashImages_of_noCrash {decl : Decl} {init : State} {run : Run} {atomic : Bool}
    (h : ∀ k : Nat, run[k]? ≠ some Step.crash ∧ run[k]? ≠ some Step.crashWarm) :
    CrashImages decl init run atomic := fun k hk => by
  rcases hk with hk | hk
  · exact absurd hk (h k).1
  · exact absurd hk (h k).2

/-- A run without a lock acquisition keeps every lock exclusive. -/
theorem lockExclusive_of_noAcquire {run : Run} (h : ∀ (k : Nat) c l r, run[k]? ≠ some (Step.lockAcquire c l r)) :
    LockExclusiveRun run := fun i _ c _ l r _ _ hi _ => absurd hi (h i c l r)

/-- Without a declared protocol every run keeps its protocols. -/
theorem protocolsKept_none {run : Run} : Gabbro.Core.Axiomatic.ProtocolsKept (fun _ => none) run := by
  intro _ _ h
  cases h

end Gabbro.Core.Ref
