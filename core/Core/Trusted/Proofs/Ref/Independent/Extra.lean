module

public import Core.Trusted.Proofs.Ref.Independent.Tools

/-
  The explicit forms of `RunGuaranteesExtra` follow from the guarantees of a run from the start: typed
  accesses from memory safety, questions asked once from answer provenance, contexts spawned once and shares
  confined from confinement, stores within the label from no downward flow, reads from real writes from
  faithful events, cells kept apart from memory safety, and exclusive locks from lock discipline. They are
  stated beside the others so that each guarantee of B has its form in A, not because A needs them.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem askOnce_of_provenance {init : State} {run : Run} (h : AskProvenance init run) : AskOnceRun init run := by
  intro k st hk
  have hm := h k st hk
  cases st with
  | ask c q => exact hm
  | _ => exact True.intro

theorem spawnOnce_of_confinement {init : State} {run : Run} (h : Confinement init run) : SpawnOnceRun init run := by
  intro k st hk
  have hm := h k st hk
  cases st with
  | spawn c c' d => exact hm
  | _ => exact True.intro

theorem shares_of_confinement {init : State} {run : Run} (h : Confinement init run) :
    SharesConfinedRun init run := by
  intro k st hk
  have hm := h k st hk
  cases st with
  | share c d cap => exact hm
  | _ => exact True.intro

theorem stores_of_noDownFlow {chan : Nat → Nat} {init : State} {run : Run} (h : NoDownFlow chan init run) :
    StoresWithinLabelRun init run := by
  intro k st hk
  have hm := h k st hk
  cases st with
  | access c via ev a d => exact hm
  | devWrite c via ev => exact hm
  | _ => exact True.intro

theorem reads_of_faithful {init : State} {run : Run} (h : Faithful init run) : ReadsFromRealRun init run := by
  intro k st hk
  have hm := h k st hk
  cases st with
  | access c via ev a d =>
      intro i hi
      obtain ⟨w, h1, h2, h3, h4, _, h5, _⟩ := hm.2.1 i hi
      exact ⟨w, h1, h2, h3, h4, h5⟩
  | _ => exact True.intro

/-- The cells not freed lie apart. -/
def CellsApart (cells : Loc → Option Cell) : Prop :=
  ∀ b b' cell cell', cells b = some cell → cells b' = some cell' → b ≠ b' → cell.state ≠ .freed →
    cell'.state ≠ .freed → b + cell.size ≤ b' ∨ b' + cell'.size ≤ b

/-- A cell turned quarantined keeps its place and its size. -/
theorem cellsApart_mark {cells : Loc → Option Cell} {loc : Loc} {x : Cell} (hs : CellsApart cells)
    (hx : cells loc = some x) (hlive : x.state = .live) (st : CellState) :
    CellsApart (upd cells loc (some { x with state := st })) := by
  intro b b' cell cell' hb hb' hne hf hf'
  simp only [upd] at hb hb'
  have hxf : x.state ≠ .freed := by rw [hlive]; exact fun h => by cases h
  split at hb <;> split at hb'
  · next h1 h2 => exact absurd (h1.trans h2.symm) hne
  · next h1 _ =>
    cases hb
    subst h1
    exact hs _ _ x cell' hx hb' hne hxf hf'
  · next _ h2 =>
    cases hb'
    subst h2
    exact hs _ _ cell x hb hx hne hf hxf
  · exact hs _ _ cell cell' hb hb' hne hf hf'

theorem cellsApart_step {s : State} {r : Step} (hs : CellsApart s.cells) (hm : memorySafeAt s r)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    CellsApart (r.apply s).cells := by
  cases r with
  | restore snap => exact absurd rfl (hres snap)
  | alloc c base size label kind purpose dur layout exec shp =>
    intro b b' cell cell' hb hb' hne hf hf'
    simp only [Step.apply, upd] at hb hb'
    split at hb <;> split at hb'
    · next h1 h2 => exact absurd (h1.trans h2.symm) hne
    · next h1 _ =>
      cases hb
      subst h1
      exact (hm.1 b' cell' hb' hf').symm
    · next _ h2 =>
      cases hb'
      subst h2
      exact hm.1 b cell hb hf
    · exact hs _ _ cell cell' hb hb' hne hf hf'
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    intro b b' cell cell' hb hb' hne hf hf'
    simp only [Step.apply, upd] at hb hb'
    split at hb <;> split at hb'
    · next h1 h2 => exact absurd (h1.trans h2.symm) hne
    · next h1 _ =>
      cases hb
      subst h1
      exact (hm.1 b' cell' hb' hf').symm
    · next _ h2 =>
      cases hb'
      subst h2
      exact hm.1 b cell hb hf
    · exact hs _ _ cell cell' hb hb' hne hf hf'
  | free c via dur shp =>
    intro b b' cell cell' hb hb' hne hf hf'
    simp only [Step.apply, upd] at hb hb'
    split at hb
    · cases hx : s.cells via.loc with
      | none =>
        rw [hx] at hb
        cases hb
      | some x =>
        rw [hx] at hb
        cases hb
        exact absurd rfl hf
    · split at hb'
      · cases hx : s.cells via.loc with
        | none =>
          rw [hx] at hb'
          cases hb'
        | some x =>
          rw [hx] at hb'
          cases hb'
          exact absurd rfl hf'
      · exact hs _ _ cell cell' hb hb' hne hf hf'
  | quarantine c via =>
    obtain ⟨_, x, hx, hlive, _⟩ := hm
    show CellsApart (upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with state := .quarantined }))
    rw [hx]
    exact cellsApart_mark hs hx hlive .quarantined
  | revoke c via =>
    obtain ⟨_, x, hx, hlive, _⟩ := hm
    show CellsApart (upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with state := .quarantined }))
    rw [hx]
    exact cellsApart_mark hs hx hlive .quarantined
  | crash =>
    intro b b' cell cell' hb _ _ hf _
    change ((s.cells b).map fun cell => { cell with state := .freed }) = some cell at hb
    cases hc : s.cells b with
    | none => rw [hc] at hb; cases hb
    | some x =>
      rw [hc] at hb
      cases hb
      exact absurd rfl hf
  | crashWarm =>
    intro b b' cell cell' hb _ _ hf _
    change ((s.cells b).map fun cell => { cell with state := .freed }) = some cell at hb
    cases hc : s.cells b with
    | none => rw [hc] at hb; cases hb
    | some x =>
      rw [hc] at hb
      cases hb
      exact absurd rfl hf
  | _ => exact hs

/-- A memory-safe step keeps recorded cells positive in size within the address word, and a cell it
    creates is so by its own safety clause. -/
theorem cells_ok_step {s : State} {r : Step} (hm : memorySafeAt s r)
    (hs : ∀ b cell, s.cells b = some cell → 0 < cell.size ∧ b + cell.size ≤ 2 ^ 64)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    ∀ b cell, (r.apply s).cells b = some cell → 0 < cell.size ∧ b + cell.size ≤ 2 ^ 64 := by
  intro b cell hb
  cases r with
  | restore snap => exact absurd rfl (hres snap)
  | alloc c base size label kind purpose dur layout exec shp =>
    obtain ⟨_, _, _, hpos, hbnd, _, _⟩ := hm
    simp only [Step.apply, upd] at hb
    by_cases hbeq : b = base
    · rw [if_pos hbeq] at hb
      cases hb
      subst hbeq
      exact ⟨hpos, hbnd⟩
    · rw [if_neg hbeq] at hb
      exact hs b cell hb
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    obtain ⟨_, _, _, hpos, hbnd, _, _⟩ := hm
    simp only [Step.apply, upd] at hb
    by_cases hbeq : b = base
    · rw [if_pos hbeq] at hb
      cases hb
      subst hbeq
      exact ⟨hpos, hbnd⟩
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

/-- In a memory-safe run from the start, cells not freed never overlap. -/
theorem disjointRun_of_memorySafe {dom : Ctx → Domain} {run : Run} (h : MemorySafe (State.empty dom) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    DisjointRun (State.empty dom) run := by
  have key : ∀ n, n ≤ run.length → CellsApart ((State.empty dom).after (run.take n)).cells := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ hb => by cases hb
    | succ n ih =>
      intro hn
      have hst : run[n]? = some run[n] := List.getElem?_eq_getElem (by omega)
      rw [← after_take_succ hst]
      exact cellsApart_step (ih (by omega)) (h n _ hst)
        (fun snap heq => hres snap (List.mem_of_getElem? (heq ▸ hst)))
  have keyOk : ∀ n, n ≤ run.length → ∀ b cell,
      ((State.empty dom).after (run.take n)).cells b = some cell →
      0 < cell.size ∧ b + cell.size ≤ 2 ^ 64 := by
    intro n
    induction n with
    | zero => intro _ b cell hb; cases hb
    | succ n ih =>
      intro hn b cell hb
      have hst : run[n]? = some run[n] := List.getElem?_eq_getElem (by omega)
      rw [← after_take_succ hst] at hb
      exact cells_ok_step (h n _ hst) (ih (by omega))
        (fun snap heq => hres snap (List.mem_of_getElem? (heq ▸ hst))) b cell hb
  refine ⟨?_, ?_⟩
  · intro n hn b cell hb
    exact keyOk n hn b cell hb
  · intro n hn b b' cell cell' hb hb' hne hf hf'
    exact key n hn b b' cell cell' hb hb' hne hf hf'

/-- A lock held by `c` stays held by it over a step that keeps lock discipline, unless `c` releases it or the
    machine crashes. -/
theorem locks_keep {s : State} {st : Step} {c : Ctx} {l : Lock} {r : Nat} (hl : s.locks l = some (c, r))
    (hd : lockDisciplineAt s st) (hrel : st ≠ .lockRelease c l) (hcr : st ≠ .crash ∧ st ≠ .crashWarm)
    (hres : ∀ snap : Snap, st ≠ .restore snap) :
    (st.apply s).locks l = some (c, r) := by
  cases st with
  | restore snap => exact absurd rfl (hres snap)
  | lockAcquire c' l' r' =>
    show upd s.locks l' (some (c', r')) l = some (c, r)
    simp only [upd]
    split
    · next h =>
      subst h
      rw [hd.2.1] at hl
      cases hl
    · exact hl
  | lockRelease c' l' =>
    show (if l = l' ∧ (s.locks l').map Prod.fst = some c' then none else s.locks l) = some (c, r)
    split
    · next h =>
      obtain ⟨hll, -⟩ := h
      subst hll
      obtain ⟨r', hr'⟩ := hd
      rw [hl] at hr'
      cases hr'
      exact absurd rfl hrel
    · exact hl
  | crash => exact absurd rfl hcr.1
  | crashWarm => exact absurd rfl hcr.2
  | _ => exact hl

/-- Under lock discipline, of two acquisitions of one lock the holder of the first releases it in between, or
    the machine crashes in between. -/
theorem lockExclusive_of_discipline {init : State} {run : Run} (h : LockDiscipline init run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    LockExclusiveRun run := by
  intro i j c c' l r r' hij hi hj
  refine Classical.byContradiction fun hno => ?_
  have hjl := lt_of_getElem?_some hj
  have key : ∀ m, i < m → m ≤ j → (init.after (run.take m)).locks l = some (c, r) := by
    intro m
    induction m with
    | zero => exact fun h0 => absurd h0 (Nat.not_lt_zero _)
    | succ m ih =>
      intro him hmj
      rcases Nat.lt_or_ge i m with hlt | hge
      · have hst : run[m]? = some run[m] := List.getElem?_eq_getElem (by omega)
        rw [← after_take_succ hst]
        have hrel : run[m] ≠ Step.lockRelease c l :=
          fun he => hno (Or.inl ⟨m, hlt, by omega, he ▸ hst⟩)
        have hcr1 : run[m] ≠ Step.crash :=
          fun he => hno (Or.inr ⟨m, hlt, by omega, Or.inl (he ▸ hst)⟩)
        have hcr2 : run[m] ≠ Step.crashWarm :=
          fun he => hno (Or.inr ⟨m, hlt, by omega, Or.inr (he ▸ hst)⟩)
        refine locks_keep (ih hlt (by omega)) (h m _ hst) hrel ⟨hcr1, hcr2⟩
          (fun snap heq => hres snap (List.mem_of_getElem? (heq ▸ hst)))
      · have hmi : m = i := by omega
        subst hmi
        rw [← after_take_succ hi]
        show (if l = l then some (c, r) else _) = some (c, r)
        exact if_pos rfl
  have hfree := (h j _ hj).2.1
  rw [key j hij (Nat.le_refl _)] at hfree
  cases hfree

/-- A crypto-hygienic run contains no restore step: a restore is never hygienic. -/
theorem not_mem_restore_of_cryptoHygienic {init : State} {run : Run}
    (h : CryptoHygienic init run) (snap : Snap) : .restore snap ∉ run := by
  intro hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  exact h.1 k _ hk

/-- The explicit forms follow from the guarantees of a run from the start. -/
theorem extra_of_guarantees {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (h : RunGuarantees decl (State.empty dom) run hw) (hcoh : hw.dmaCoherent = true) :
    RunGuaranteesExtra (State.empty dom) run :=
  ⟨disjointRun_of_memorySafe h.memorySafe (not_mem_restore_of_cryptoHygienic h.cryptoHygienic),
    lockExclusive_of_discipline h.lockDiscipline (not_mem_restore_of_cryptoHygienic h.cryptoHygienic),
    typedRun_of_memorySafe h.memorySafe (not_mem_restore_of_cryptoHygienic h.cryptoHygienic), askOnce_of_provenance h.askProvenance,
    spawnOnce_of_confinement h.confinement, stores_of_noDownFlow h.noDownFlow,
    shares_of_confinement h.confinement, reads_of_faithful (h.faithful hcoh)⟩

end Gabbro.Core.Ref
