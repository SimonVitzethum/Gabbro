module

public import Core.Trusted.Proofs.AB.Inv.Visible

/-
  Every step of A keeps `VisInv` and `CovInv` between its state and the events read so far: a step that touches no
  word leaves both; a write moves the update its word shows; an allocation or erasure sets its words to zero in
  memory and in their durable contents; a persist makes the shown updates of its cell durable; a crash makes the
  durable updates the shown ones. An erasure or persist needs the extent of its cell among the events read so far
  (`hcell`), which memory safety provides.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The extent A erases or persists through a handle. -/
def capSize (s : State) (via : Cap) : Nat := (s.cells via.loc).elim 1 fun cell => cell.size

/-- The value of a queued device write. -/
theorem updatesIn_last {evs : List Ev} {e : Ev} {l : Loc} :
    updatesIn (evs ++ [e]) l evs.length =
      match e with
      | .access _ ev _ _ => ev.kind.writes && decide (ev.loc = l)
      | .devWrite _ _ => false
      | .undWrite l' _ => decide (l' = l)
      | _ => setsIn (evs ++ [e]) l evs.length := by
  unfold updatesIn
  rw [get_snoc_eq]
  cases e <;> rfl

theorem zeroesIn_last {evs : List Ev} {e : Ev} {l : Loc} :
    zeroesIn (evs ++ [e]) l evs.length =
      match e with
      | .alloc _ base size _ _ _ _ _ _ _ _ => decide (base ≤ l) && decide (l < base + size)
      | .allocFresh _ base size _ _ _ _ _ _ _ _ _ => decide (base ≤ l) && decide (l < base + size)
      | .resetDev d => resetZeroes (evs ++ [e]) d l evs.length
      | .erase _ h => coversIn (evs ++ [e]) h l
      | _ => false := by
  unfold zeroesIn
  rw [get_snoc_eq]
  cases e <;> rfl

theorem faultsIn_last {evs : List Ev} {e : Ev} {l : Loc} :
    faultsIn (evs ++ [e]) l evs.length =
      match e with
      | .fault l' _ => decide (l' = l)
      | _ => false := by
  unfold faultsIn
  rw [get_snoc_eq]
  cases e <;> rfl

theorem undWritesIn_last {evs : List Ev} {e : Ev} {l : Loc} :
    undWritesIn (evs ++ [e]) l evs.length =
      match e with
      | .undWrite l' _ => decide (l' = l)
      | _ => false := by
  unfold undWritesIn
  rw [get_snoc_eq]
  cases e <;> rfl

theorem vis_keep {s s' : State} {evs : List Ev} {e : Ev} (hv : VisInv s evs) (hcov : CovInv evs) {l : Loc}
    (hw : s'.word l = s.word l) (hd : s'.durable l = s.durable l)
    (hu : updatesIn (evs ++ [e]) l evs.length = false ∨ keepsIn s.durRegion (evs ++ [e]) evs.length = true)
    (hdrain : drainedAt (evs ++ [e]) l evs.length = false)
    (hp : persistsIn (evs ++ [e]) l (some e) = false)
    (hc : isCrash (some e) = false) :
    s'.word l = valueIn l (evs ++ [e]) (visibleUpdate s.durRegion (evs ++ [e]) l) ∧
      s'.durable l = valueIn l (evs ++ [e]) (durableUpdate s.durRegion (evs ++ [e]) l) := by
  obtain ⟨h1, h2⟩ := snoc_neutral hcov hu hdrain hp hc
  rw [h1, h2, hw, hd, valueIn_snoc (fun u h => visibleUpdate_lt h), valueIn_snoc (fun u h => durableUpdate_lt h)]
  exact ⟨hv.word l, hv.durable l⟩

theorem vis_zero {s' : State} {evs : List Ev} {e : Ev} {l : Loc} {dur : Option (Nat × Nat)}
    (hw : s'.word l = 0) (hd : s'.durable l = 0)
    (hu : updatesIn (evs ++ [e]) l evs.length = true) (hz : zeroesIn (evs ++ [e]) l evs.length = true)
    (hval : valueIn l (evs ++ [e]) (some evs.length) = 0) (hk : keepsIn dur (evs ++ [e]) evs.length = false) :
    s'.word l = valueIn l (evs ++ [e]) (visibleUpdate dur (evs ++ [e]) l) ∧
      s'.durable l = valueIn l (evs ++ [e]) (durableUpdate dur (evs ++ [e]) l) := by
  rw [snoc_update_visible (by rw [hu, Bool.true_or]) hk, snoc_zero_durable hu hk (by unfold setsIn; rw [hz]; rfl), hw, hd, hval]
  exact ⟨rfl, rfl⟩

theorem vis_fresh {s' : State} {evs : List Ev} {e : Ev} {l : Loc} {dur : Option (Nat × Nat)} {v : Nat}
    (hw : s'.word l = v) (hd : s'.durable l = v)
    (hu : updatesIn (evs ++ [e]) l evs.length = true) (hz : zeroesIn (evs ++ [e]) l evs.length = true)
    (hval : valueIn l (evs ++ [e]) (some evs.length) = v) (hk : keepsIn dur (evs ++ [e]) evs.length = false) :
    s'.word l = valueIn l (evs ++ [e]) (visibleUpdate dur (evs ++ [e]) l) ∧
      s'.durable l = valueIn l (evs ++ [e]) (durableUpdate dur (evs ++ [e]) l) := by
  rw [snoc_update_visible (by rw [hu, Bool.true_or]) hk, snoc_zero_durable hu hk (by unfold setsIn; rw [hz]; rfl), hw, hd, hval]
  exact ⟨rfl, rfl⟩

theorem coversIn_cap {evs : List Ev} {s : State} {via : Cap}
    (h : cellSizeIn evs (toHandle via) = some (capSize s via)) (l : Loc) :
    coversIn evs (toHandle via) l = (decide (via.loc ≤ l) && decide (l < via.loc + capSize s via)) := by
  unfold coversIn
  rw [h]
  rfl

theorem decide_range (a b l : Nat) :
    (decide (a ≤ l) && decide (l < a + b)) = decide (a ≤ l ∧ l < a + b) := by
  cases h1 : decide (a ≤ l) <;> cases h2 : decide (l < a + b)
  · exact (decide_eq_false fun h => by rw [decide_eq_true h.1] at h1; cases h1).symm
  · exact (decide_eq_false fun h => by rw [decide_eq_true h.1] at h1; cases h1).symm
  · exact (decide_eq_false fun h => by rw [decide_eq_true h.2] at h2; cases h2).symm
  · exact (decide_eq_true ⟨decide_eq_true_iff.mp h1, decide_eq_true_iff.mp h2⟩).symm

theorem apply_durRegion {s : State} {r : Step} (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (Step.apply s r).durRegion = s.durRegion := by
  cases r with
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

/-- A step keeps the label of the cell A records at `b`, but the creation of a cell there, which records its
    label, as the event it reads as says. -/
theorem labels_step (s : State) (evs : List Ev) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (b : Nat) :
    ((Step.apply s r).cells b).map cellKey =
      if allocAt b (some (readStep s evs r)) = true then allocKey (some (readStep s evs r))
      else (s.cells b).map cellKey := by
  cases r with
  | restore snap => exact absurd rfl (hr snap)
  | alloc c base size label kind purpose dur layout exec shp =>
    show ((upd s.cells base _) b).map cellKey =
      if decide (base = b) = true then some (label, s.dom c, toCellKind kind exec) else _
    unfold upd
    by_cases hb : b = base
    · subst hb
      rw [if_pos rfl, if_pos (decide_eq_true rfl)]
      rfl
    · rw [if_neg hb, if_neg (fun h => hb (decide_eq_true_iff.mp h).symm)]
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    show ((upd s.cells base _) b).map cellKey =
      if decide (base = b) = true then some (label, s.dom c, toCellKind kind exec) else _
    unfold upd
    by_cases hb : b = base
    · subst hb
      rw [if_pos rfl, if_pos (decide_eq_true rfl)]
      rfl
    · rw [if_neg hb, if_neg (fun h => hb (decide_eq_true_iff.mp h).symm)]
  | free c via d shp =>
    show ((upd s.cells via.loc _) b).map cellKey = (s.cells b).map cellKey
    unfold upd
    split
    · next h => subst h; cases s.cells via.loc <;> rfl
    · rfl
  | quarantine c via =>
    show ((upd s.cells via.loc _) b).map cellKey = (s.cells b).map cellKey
    unfold upd
    split
    · next h => subst h; cases s.cells via.loc <;> rfl
    · rfl
  | revoke c via =>
    show ((upd s.cells via.loc _) b).map cellKey = (s.cells b).map cellKey
    unfold upd
    split
    · next h => subst h; cases s.cells via.loc <;> rfl
    · rfl
  | crash =>
    show ((s.cells b).map fun cell => { cell with state := .freed }).map cellKey = (s.cells b).map cellKey
    cases s.cells b <;> rfl
  | crashWarm =>
    show ((s.cells b).map fun cell => { cell with state := .freed }).map cellKey = (s.cells b).map cellKey
    cases s.cells b <;> rfl
  | drainDev l => rfl
  | _ => rfl

/-- Two kinds of A read as the same kind of B exactly when they agree, and, for data, agree in
    executability. -/
theorem toCellKind_eq_iff (k k' : Kind) (e e' : Bool) :
    toCellKind k e = toCellKind k' e' ↔ k = k' ∧ (k' = .data → e = e') := by
  cases k <;> cases k' <;> cases e <;> cases e' <;> decide

/-- B's comparison of label, owner and kind is A's `Cell.keepsFor`. -/
theorem keyFlowsInto_cellKey (cell : Cell) (owner : Domain) (label : Label) (kind : Kind) (exec : Bool) :
    keyFlowsInto (some (cellKey cell)) (some (label, owner, toCellKind kind exec)) =
      cell.keepsFor owner label kind exec := by
  show (decide (Flows cell.label label) &&
      decide ((cell.owner, toCellKind cell.kind cell.exec) = (owner, toCellKind kind exec)) &&
      decide (toCellKind cell.kind cell.exec = toCellKind kind exec)) =
    (decide (Flows cell.label label) && decide (cell.owner = owner) && decide (cell.kind = kind) &&
      decide (kind = .data → cell.exec = exec))
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, toCellKind_eq_iff]
  tauto

/-- A step keeps the creator and extent `lastCreationAt` records for the cell at `b`, but a creation
    there, which records the creating context and extent. -/
theorem creator_step (s : State) (evs : List Ev) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (b : Nat) :
    ((Step.apply s r).cells b).map (fun cell => ((Step.apply s r).creator b cell.gen, cell.size)) =
      match readStep s evs r with
      | .alloc c b' size .. => if b' = b then some (c, size)
          else (s.cells b).map (fun cell => (s.creator b cell.gen, cell.size))
      | .allocFresh c b' size .. => if b' = b then some (c, size)
          else (s.cells b).map (fun cell => (s.creator b cell.gen, cell.size))
      | _ => (s.cells b).map (fun cell => (s.creator b cell.gen, cell.size)) := by
  cases r with
  | alloc c base size label kind purpose dur layout exec shp =>
    by_cases hb : b = base
    · subst hb
      simp only [Step.apply, readStep, upd, Option.map_some, eq_self_iff_true, true_and, ↓reduceIte]
    · simp only [Step.apply, readStep, upd, Option.map_some, hb, Ne.symm hb, false_and, ↓reduceIte]
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    by_cases hb : b = base
    · subst hb
      simp only [Step.apply, readStep, upd, Option.map_some, eq_self_iff_true, true_and, ↓reduceIte]
    · simp only [Step.apply, readStep, upd, Option.map_some, hb, Ne.symm hb, false_and, ↓reduceIte]
  | free c via d shp =>
    show ((upd s.cells via.loc _) b).map _ = (s.cells b).map _
    unfold upd
    split
    · next h => subst h; cases s.cells via.loc <;> rfl
    · rfl
  | quarantine c via =>
    show ((upd s.cells via.loc _) b).map _ = (s.cells b).map _
    unfold upd
    split
    · next h => subst h; cases s.cells via.loc <;> rfl
    · rfl
  | revoke c via =>
    show ((upd s.cells via.loc _) b).map _ = (s.cells b).map _
    unfold upd
    split
    · next h => subst h; cases s.cells via.loc <;> rfl
    · rfl
  | crash =>
    show ((s.cells b).map fun cell => { cell with state := .freed }).map _ = (s.cells b).map _
    cases s.cells b <;> rfl
  | crashWarm =>
    show ((s.cells b).map fun cell => { cell with state := .freed }).map _ = (s.cells b).map _
    cases s.cells b <;> rfl
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

/-- The reading counts the creation of a cell as the durable cell created again exactly when A keeps its
    contents. -/
theorem keepsIn_alloc {s : State} {evs : List Ev}
    (hl : ∀ b, (s.cells b).map cellKey = lastKeyAt evs b evs.length)
    (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (purpose dur : Nat)
    (layout : Nat → Option (Nat × Nat)) (exec : Bool) (shp : Nat) :
    keepsIn s.durRegion (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec shp)])
      evs.length = s.keeps c base size label kind exec := by
  unfold State.keeps
  rcases hd : s.durRegion with _ | ⟨b, n⟩
  · rfl
  · show (allocAt b (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec shp)])[evs.length]? &&
        decide (allocExtent (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec shp)])[evs.length]? =
          some n) &&
        keyFlowsInto (lastKeyAt (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec shp)]) b
          evs.length)
          (allocKey (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec shp)])[evs.length]?)) = _
    rw [get_snoc_eq, lastKeyAt_snoc (Nat.le_refl _), ← hl b]
    show (decide (base = b) && decide (some size = some n) &&
      keyFlowsInto ((s.cells b).map cellKey) (some (label, s.dom c, toCellKind kind exec))) = _
    by_cases hb : base = b
    · subst hb
      cases hc : s.cells base with
      | none =>
        show (decide (base = base) && decide (some size = some n) && false) = false
        rw [Bool.and_false]
      | some cell =>
        show (decide (base = base) && decide (some size = some n) &&
          keyFlowsInto (some (cellKey cell)) (some (label, s.dom c, toCellKind kind exec))) =
          (decide (base = base) && decide (size = n) && cell.keepsFor (s.dom c) label kind exec)
        rw [keyFlowsInto_cellKey]
        by_cases hsn : size = n
        · rw [decide_eq_true (congrArg some hsn), decide_eq_true hsn]
        · rw [decide_eq_false (fun h => hsn (Option.some.inj h)), decide_eq_false hsn]
    · rw [decide_eq_false hb, Bool.false_and, Bool.false_and]
      cases s.cells base with
      | none => rfl
      | some cell =>
        show false = (decide (base = b) && decide (size = n) && cell.keepsFor (s.dom c) label kind exec)
        rw [decide_eq_false hb, Bool.false_and, Bool.false_and]

/-- The word and durable contents of `l` after a step of A follow the updates of the events read so far. -/
theorem keepsIn_allocFresh {s : State} {evs : List Ev}
    (hl : ∀ b, (s.cells b).map cellKey = lastKeyAt evs b evs.length)
    (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (purpose dur : Nat)
    (layout : Nat → Option (Nat × Nat)) (exec : Bool) (shp : Nat) (content : Loc → Nat) :
    keepsIn s.durRegion (evs ++ [readStep s evs (.allocFresh c base size label kind purpose dur layout exec shp content)])
      evs.length = s.keeps c base size label kind exec := by
  unfold State.keeps
  rcases hd : s.durRegion with _ | ⟨b, n⟩
  · rfl
  · show (allocAt b (evs ++ [readStep s evs (.allocFresh c base size label kind purpose dur layout exec shp content)])[evs.length]? &&
        decide (allocExtent (evs ++ [readStep s evs (.allocFresh c base size label kind purpose dur layout exec shp content)])[evs.length]? =
          some n) &&
        keyFlowsInto (lastKeyAt (evs ++ [readStep s evs (.allocFresh c base size label kind purpose dur layout exec shp content)]) b
          evs.length)
          (allocKey (evs ++ [readStep s evs (.allocFresh c base size label kind purpose dur layout exec shp content)])[evs.length]?)) = _
    rw [get_snoc_eq, lastKeyAt_snoc (Nat.le_refl _), ← hl b]
    show (decide (base = b) && decide (some size = some n) &&
      keyFlowsInto ((s.cells b).map cellKey) (some (label, s.dom c, toCellKind kind exec))) = _
    by_cases hb : base = b
    · subst hb
      cases hc : s.cells base with
      | none =>
        show (decide (base = base) && decide (some size = some n) && false) = false
        rw [Bool.and_false]
      | some cell =>
        show (decide (base = base) && decide (some size = some n) &&
          keyFlowsInto (some (cellKey cell)) (some (label, s.dom c, toCellKind kind exec))) =
          (decide (base = base) && decide (size = n) && cell.keepsFor (s.dom c) label kind exec)
        rw [keyFlowsInto_cellKey]
        by_cases hsn : size = n
        · rw [decide_eq_true (congrArg some hsn), decide_eq_true hsn]
        · rw [decide_eq_false (fun h => hsn (Option.some.inj h)), decide_eq_false hsn]
    · rw [decide_eq_false hb, Bool.false_and, Bool.false_and]
      cases s.cells base with
      | none => rfl
      | some cell =>
        show false = (decide (base = b) && decide (size = n) && cell.keepsFor (s.dom c) label kind exec)
        rw [decide_eq_false hb, Bool.false_and, Bool.false_and]

/-- The word and durable contents of `l` after a step of A follow the updates of the events read so far. -/
theorem visInv_point {s : State} {evs : List Ev} (r : Step) (hv : VisInv s evs) (hcov : CovInv evs)
    (hcell : ∀ c via, (r = .erase c via ∨ r = .persist c via) →
      cellSizeIn evs (toHandle via) = some (capSize s via))
    (hdev : ∀ l, r = .drainDev l → ∃ c via ev, (c, via, ev) ∈ s.devPending ∧ ev.loc = l)
    (hres : ∀ snap : Snap, r ≠ .restore snap)
    (huw : ∀ l v, r ≠ .undWrite l v) (l : Loc) :
    (Step.apply s r).word l =
        valueIn l (evs ++ [readStep s evs r]) (visibleUpdate s.durRegion (evs ++ [readStep s evs r]) l) ∧
      (Step.apply s r).durable l =
        valueIn l (evs ++ [readStep s evs r]) (durableUpdate s.durRegion (evs ++ [readStep s evs r]) l) := by
  cases r with
  | access c via ev a d =>
    by_cases hw : ev.kind.writes = true ∧ ev.loc = l
    · have hu : updatesIn (evs ++ [readStep s evs (.access c via ev a d)]) l
          evs.length = true := by
        rw [updatesIn_last]
        show (ev.kind.writes && decide (ev.loc = l)) = true
        rw [hw.1, decide_eq_true hw.2]
        rfl
      have hu2 : (updatesIn (evs ++ [readStep s evs (.access c via ev a d)]) l
          evs.length ||
          drainedAt (evs ++ [readStep s evs (.access c via ev a d)]) l evs.length) = true :=
        (by rw [hu, Bool.true_or])
      rw [snoc_update_visible hu2 (keepsIn_last_of rfl), snoc_write_durable hcov (by simp only [setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, readStep, Bool.false_or]) rfl]
      refine ⟨?_, ?_⟩
      · show (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) l = _
        rw [if_pos hw.1]
        simp only [valueIn, get_snoc_eq]
        show (if l = ev.loc then ev.value else s.word l) = ev.value
        rw [if_pos hw.2.symm]
      · show s.durable l = _
        rw [valueIn_snoc (fun u h => durableUpdate_lt h)]
        exact hv.durable l
    · refine vis_keep hv hcov ?_ ?_ (Or.inl ?_) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) l = s.word l
        split
        · next hk =>
          show (if l = ev.loc then ev.value else s.word l) = s.word l
          rw [if_neg (fun he => hw ⟨hk, he.symm⟩)]
        · rfl
      · rfl
      · rw [updatesIn_last]
        show (ev.kind.writes && decide (ev.loc = l)) = false
        cases hk : ev.kind.writes
        · rfl
        · rw [decide_eq_false (fun he => hw ⟨hk, he⟩)]
          rfl
  | alloc c base size label kind purpose dur layout exec shp =>
    have hk := keepsIn_alloc hv.labels c base size label kind purpose dur layout exec shp
    cases hkeep : s.keeps c base size label kind exec with
    | true =>
      rw [hkeep] at hk
      refine vis_keep hv hcov ?_ ?_ (Or.inr hk) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l) = s.word l
        rw [hkeep, if_neg (fun h => Bool.noConfusion h.1)]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l) = s.durable l
        rw [hkeep, if_neg (fun h => Bool.noConfusion h.1)]
    | false =>
    rw [hkeep] at hk
    by_cases hin : base ≤ l ∧ l < base + size
    · have hz : zeroesIn (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec shp)]) l
          evs.length = true := by
        rw [zeroesIn_last]
        show (decide (base ≤ l) && decide (l < base + size)) = true
        rw [decide_eq_true hin.1, decide_eq_true hin.2]
        rfl
      refine vis_zero ?_ ?_ (by rw [updatesIn_last]; show setsIn _ l _ = true; unfold setsIn; rw [hz]; rfl) hz ?_ hk
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l) = 0
        rw [if_pos ⟨hkeep, hin⟩]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l) = 0
        rw [if_pos ⟨hkeep, hin⟩]
      · show valueIn l (evs ++ [_]) (some evs.length) = 0
        simp only [valueIn, get_snoc_eq] <;> rfl
    · have hz : zeroesIn (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec shp)]) l
          evs.length = false := by
        rw [zeroesIn_last]
        show (decide (base ≤ l) && decide (l < base + size)) = false
        rw [decide_range]
        exact decide_eq_false hin
      refine vis_keep hv hcov ?_ ?_ (Or.inl (by rw [updatesIn_last]; show setsIn _ l _ = false; unfold setsIn; rw [hz]; simp only [faultsIn_last, undWritesIn_last, readStep, Bool.false_or, Bool.or_false])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l) = s.word l
        rw [if_neg (fun h => hin h.2)]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l) = s.durable l
        rw [if_neg (fun h => hin h.2)]
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    have hk := keepsIn_allocFresh hv.labels c base size label kind purpose dur layout exec shp content
    cases hkeep : s.keeps c base size label kind exec with
    | true =>
      rw [hkeep] at hk
      refine vis_keep hv hcov ?_ ?_ (Or.inr hk) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.word l) = s.word l
        rw [hkeep, if_neg (fun h => Bool.noConfusion h.1)]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.durable l) = s.durable l
        rw [hkeep, if_neg (fun h => Bool.noConfusion h.1)]
    | false =>
    rw [hkeep] at hk
    by_cases hin : base ≤ l ∧ l < base + size
    · have hz : zeroesIn (evs ++ [readStep s evs (.allocFresh c base size label kind purpose dur layout exec shp content)]) l
          evs.length = true := by
        rw [zeroesIn_last]
        show (decide (base ≤ l) && decide (l < base + size)) = true
        rw [decide_eq_true hin.1, decide_eq_true hin.2]
        rfl
      refine vis_fresh (v := content l) ?_ ?_ (by rw [updatesIn_last]; show setsIn _ l _ = true; unfold setsIn; rw [hz]; rfl) hz ?_ hk
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.word l) = content l
        rw [if_pos ⟨hkeep, hin⟩]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.durable l) = content l
        rw [if_pos ⟨hkeep, hin⟩]
      · show valueIn l (evs ++ [_]) (some evs.length) = content l
        simp only [valueIn, get_snoc_eq, readStep]
    · have hz : zeroesIn (evs ++ [readStep s evs (.allocFresh c base size label kind purpose dur layout exec shp content)]) l
          evs.length = false := by
        rw [zeroesIn_last]
        show (decide (base ≤ l) && decide (l < base + size)) = false
        rw [decide_range]
        exact decide_eq_false hin
      refine vis_keep hv hcov ?_ ?_ (Or.inl (by rw [updatesIn_last]; show setsIn _ l _ = false; unfold setsIn; rw [hz]; simp only [faultsIn_last, undWritesIn_last, readStep, Bool.false_or, Bool.or_false])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.word l) = s.word l
        rw [if_neg (fun h => hin h.2)]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.durable l) = s.durable l
        rw [if_neg (fun h => hin h.2)]
  | erase c via =>
    have hs := hcell c via (Or.inl rfl)
    have hcov' : coversIn (evs ++ [readStep s evs (.erase c via)]) (toHandle via) l =
        decide (via.loc ≤ l ∧ l < via.loc + capSize s via) := by
      rw [coversIn_snoc (by rw [hs]; rfl), coversIn_cap hs, decide_range]
    by_cases hin : via.loc ≤ l ∧ l < via.loc + capSize s via
    · have hz : zeroesIn (evs ++ [readStep s evs (.erase c via)]) l evs.length = true := by
        rw [zeroesIn_last]
        show coversIn (evs ++ [readStep s evs (.erase c via)]) (toHandle via) l = true
        rw [hcov']
        exact decide_eq_true hin
      refine vis_zero ?_ ?_ (by rw [updatesIn_last]; show setsIn _ l _ = true; unfold setsIn; rw [hz]; rfl) hz ?_ (keepsIn_last_of rfl)
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.word l) = 0
        rw [if_pos hin]
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.durable l) = 0
        rw [if_pos hin]
      · show valueIn l (evs ++ [_]) (some evs.length) = 0
        simp only [valueIn, get_snoc_eq] <;> rfl
    · have hz : zeroesIn (evs ++ [readStep s evs (.erase c via)]) l evs.length = false := by
        rw [zeroesIn_last]
        show coversIn (evs ++ [readStep s evs (.erase c via)]) (toHandle via) l = false
        rw [hcov']
        exact decide_eq_false hin
      refine vis_keep hv hcov ?_ ?_ (Or.inl (by rw [updatesIn_last]; show setsIn _ l _ = false; unfold setsIn; rw [hz]; simp only [faultsIn_last, undWritesIn_last, readStep, Bool.false_or, Bool.or_false])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.word l) = s.word l
        rw [if_neg hin]
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.durable l) = s.durable l
        rw [if_neg hin]
  | persist c via =>
    have hs := hcell c via (Or.inr rfl)
    have hcov' : coversIn (evs ++ [readStep s evs (.persist c via)]) (toHandle via) l =
        decide (via.loc ≤ l ∧ l < via.loc + capSize s via) := by
      rw [coversIn_snoc (by rw [hs]; rfl), coversIn_cap hs, decide_range]
    by_cases hin : via.loc ≤ l ∧ l < via.loc + capSize s via
    · have hp : persistsIn (evs ++ [readStep s evs (.persist c via)]) l (some (readStep s evs (.persist c via))) = true := by
        show coversIn (evs ++ [readStep s evs (.persist c via)]) (toHandle via) l = true
        rw [hcov']
        exact decide_eq_true hin
      have hv' := snoc_visible_keep (dur := s.durRegion) (e := readStep s evs (.persist c via)) hcov (l := l) (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl
      rw [hv', snoc_persist hcov (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or]) hp rfl, valueIn_snoc (fun u h => visibleUpdate_lt h)]
      refine ⟨hv.word l, ?_⟩
      show (if via.loc ≤ l ∧ l < via.loc + capSize s via then s.word l else s.durable l) = _
      rw [if_pos hin]
      exact hv.word l
    · have hp : persistsIn (evs ++ [readStep s evs (.persist c via)]) l (some (readStep s evs (.persist c via))) = false := by
        show coversIn (evs ++ [readStep s evs (.persist c via)]) (toHandle via) l = false
        rw [hcov']
        exact decide_eq_false hin
      refine vis_keep hv hcov rfl ?_ (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) hp rfl
      show (if via.loc ≤ l ∧ l < via.loc + capSize s via then s.word l else s.durable l) = s.durable l
      rw [if_neg hin]
  | crash =>
    show s.durable l = valueIn l (evs ++ [Ev.crash]) (visibleUpdate s.durRegion (evs ++ [Ev.crash]) l) ∧
      s.durable l = valueIn l (evs ++ [Ev.crash]) (durableUpdate s.durRegion (evs ++ [Ev.crash]) l)
    rw [snoc_crash_visible hcov, snoc_crash_durable hcov, valueIn_snoc (fun u h => durableUpdate_lt h)]
    exact ⟨hv.durable l, hv.durable l⟩
  | crashWarm =>
    show s.durable l = valueIn l (evs ++ [Ev.crashWarm]) (visibleUpdate s.durRegion (evs ++ [Ev.crashWarm]) l) ∧
      s.durable l = valueIn l (evs ++ [Ev.crashWarm]) (durableUpdate s.durRegion (evs ++ [Ev.crashWarm]) l)
    rw [snoc_crashWarm_visible hcov, snoc_crashWarm_durable hcov, valueIn_snoc (fun u h => durableUpdate_lt h)]
    exact ⟨hv.durable l, hv.durable l⟩
  | fault l' v =>
    by_cases hl : l' = l
    · subst hl
      have hu : updatesIn (evs ++ [readStep s evs (.fault l' v)]) l' evs.length = true := by
        rw [updatesIn_last]
        show (zeroesIn (evs ++ [Ev.fault l' v]) l' evs.length || faultsIn (evs ++ [Ev.fault l' v]) l' evs.length ||
          undWritesIn (evs ++ [Ev.fault l' v]) l' evs.length) = true
        simp only [zeroesIn_last, faultsIn_last, undWritesIn_last]
        rfl
      have hu2 : (updatesIn (evs ++ [readStep s evs (.fault l' v)]) l'
          evs.length ||
          drainedAt (evs ++ [readStep s evs (.fault l' v)]) l' evs.length) = true :=
        (by rw [hu, Bool.true_or])
      rw [snoc_update_visible hu2 (keepsIn_last_of rfl), snoc_zero_durable hu (keepsIn_last_of rfl) (by have h2 := hu; rw [updatesIn_last] at h2; exact h2)]
      refine ⟨?_, ?_⟩
      · show (if l' = l' then v else s.word l') = valueIn l' (evs ++ [Ev.fault l' v]) (some evs.length)
        rw [if_pos rfl]
        simp only [valueIn, get_snoc_eq]
      · show (if l' = l' then v else s.durable l') = valueIn l' (evs ++ [Ev.fault l' v]) (some evs.length)
        rw [if_pos rfl]
        simp only [valueIn, get_snoc_eq]
    · refine vis_keep hv hcov ?_ ?_ (Or.inl ?_) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if l = l' then v else s.word l) = s.word l
        rw [if_neg (fun h => hl h.symm)]
      · show (if l = l' then v else s.durable l) = s.durable l
        rw [if_neg (fun h => hl h.symm)]
      · rw [updatesIn_last]
        show (zeroesIn (evs ++ [Ev.fault l' v]) l evs.length || faultsIn (evs ++ [Ev.fault l' v]) l evs.length ||
          undWritesIn (evs ++ [Ev.fault l' v]) l evs.length) = false
        simp only [zeroesIn_last, faultsIn_last, undWritesIn_last]
        rw [decide_eq_false hl]
        rfl
  | writeBack l' =>
    by_cases hl : l' = l
    · subst hl
      have hp : persistsIn (evs ++ [readStep s evs (.writeBack l')]) l' (some (readStep s evs (.writeBack l'))) =
          true := by
        show decide (l' = l') = true
        exact decide_eq_true rfl
      have hv' := snoc_visible_keep (dur := s.durRegion) (e := readStep s evs (.writeBack l')) hcov (l := l') (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl
      rw [hv', snoc_persist hcov (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or]) hp rfl, valueIn_snoc (fun u h => visibleUpdate_lt h)]
      refine ⟨hv.word l', ?_⟩
      show (if l' = l' then s.word l' else s.durable l') = _
      rw [if_pos rfl]
      exact hv.word l'
    · have hp : persistsIn (evs ++ [readStep s evs (.writeBack l')]) l (some (readStep s evs (.writeBack l'))) =
          false := by
        show decide (l' = l) = false
        exact decide_eq_false hl
      refine vis_keep hv hcov rfl ?_ (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) hp rfl
      show (if l = l' then s.word l' else s.durable l) = s.durable l
      rw [if_neg (fun h => hl h.symm)]
  | drainDev l' =>
    by_cases hl : l' = l
    · subst hl
      obtain ⟨c0, via0, e0, hc0, hloc0⟩ := hdev l' rfl
      cases hf : s.devPending.find? (fun p => p.2.2.loc = l') with
      | none =>
        exfalso
        have h1 := List.find?_eq_none.mp hf (c0, via0, e0) hc0
        exact h1 (decide_eq_true hloc0)
      | some p0 =>
        have hpred := List.find?_some hf
        have hploc : p0.2.2.loc = l' := decide_eq_true_iff.mp hpred
        have hf' : s.devPending.find? (fun p => p.2.2.loc = l') = some p0 := hf
        obtain ⟨w, _hh, e, hw, hkind, hloc, hval, hmax, hnod, hnoc, hnoR⟩ := hv.pending l' p0.1 p0.2.1 p0.2.2 hf'
        have hlt : w < evs.length := (List.getElem?_eq_some_iff.mp hw).1
        have hwr : e.kind.writes = true := hkind
        have hu : (updatesIn (evs ++ [readStep s evs (.drainDev l')] ) l'
            evs.length ||
            drainedAt (evs ++ [readStep s evs (.drainDev l')]) l' evs.length) = true := by
          have hdtrue : drainedAt (evs ++ [readStep s evs (.drainDev l')]) l' evs.length = true := by
            unfold drainedAt
            rw [get_snoc_eq]
            simp only [readStep]
            show (true && _) = true
            rw [Bool.true_and]
            apply List.any_eq_true.mpr
            refine ⟨w, List.mem_range.mpr hlt, ?_⟩
            rw [get_snoc_lt hlt, hw]
            show (e.kind.writes && decide (e.loc = l') &&
                (List.range evs.length).all _ && (List.range evs.length).all _) = true
            simp only [Bool.and_eq_true]
            refine ⟨⟨⟨hwr, decide_eq_true hloc⟩, ?h1⟩, ?h2⟩
            case h1 =>
              apply List.all_eq_true.mpr
              intro w' hw'
              rw [List.mem_range] at hw'
              rw [get_snoc_lt hw']
              cases hev' : evs[w']? with
              | none => rfl
              | some x =>
                cases x with
                | devWrite h2 e' =>
                  dsimp only
                  by_cases hlt2 : w < w'
                  · simp only [decide_eq_true hlt2, Bool.true_and]
                    rcases hmax w' h2 e' hlt2 hev' with hloc2 | hw2
                    · simp only [decide_eq_false hloc2, Bool.and_false, Bool.not_false]
                    · cases hkw : e'.kind.writes with
                      | false => simp only [hkw, Bool.false_and, Bool.not_false]
                      | true => exact absurd hkw hw2
                  · simp only [decide_eq_false hlt2, Bool.false_and, Bool.not_false]
                | _ => rfl
            case h2 =>
              apply List.all_eq_true.mpr
              intro k hk
              rw [List.mem_range] at hk
              by_cases hkw : w < k
              · simp only [decide_eq_true hkw, Bool.true_and]
                unfold consumesAt
                rw [get_snoc_lt hk]
                cases hev' : evs[k]? with
                | none => rfl
                | some x =>
                  cases x with
                  | drainDev l'' =>
                    dsimp only
                    by_cases hl'' : l'' = l'
                    · subst hl''
                      exact absurd hev' (hnod k hkw hk)
                    · simp only [decide_eq_false hl'', Bool.not_false]
                  | crash => exact absurd hev' (hnoc k hkw hk)
                  | resetDev d' => exact absurd hev' (hnoR k hkw hk d')
                  | _ => rfl
              · simp only [decide_eq_false hkw, Bool.false_and, Bool.not_false]
          rw [hdtrue, Bool.or_true]
        rw [snoc_update_visible hu (keepsIn_last_of rfl), snoc_write_durable hcov (by simp only [setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, readStep, Bool.false_or]) rfl]
        refine ⟨?_, ?_⟩
        · have hword : (Step.apply s (.drainDev l')).word l' = p0.2.2.value := by
            show (if l' = l' then
              (s.devPending.find? (fun p => p.2.2.loc = l')).elim (s.word l') (fun p => p.2.2.value)
              else s.word l') = p0.2.2.value
            rw [if_pos rfl, hf]
            rfl
          rw [hword]
          show p0.2.2.value = valueIn l' (evs ++ [readStep s evs (.drainDev l')]) (some evs.length)
          simp only [valueIn, get_snoc_eq, readStep]
          have hlw : lastWhere evs.length (fun k => match (evs ++ [Ev.drainDev l'])[k]? with
              | some (.devWrite _ ee) => ee.kind.writes && decide (ee.loc = l') | _ => false) = some w := by
            apply lastWhere_of hlt
            · rw [get_snoc_lt hlt, hw]
              show (e.kind.writes && decide (e.loc = l')) = true
              simp only [hwr, decide_eq_true hloc, Bool.and_true]
            · intro v hv1 hv2
              rw [get_snoc_lt (by omega)]
              cases hv' : evs[v]? with
              | none => rfl
              | some e2 =>
                cases e2 with
                | devWrite h2 e' =>
                  show (e'.kind.writes && decide (e'.loc = l')) = false
                  rcases hmax v h2 e' hv1 hv' with h | h
                  · rw [decide_eq_false h, Bool.and_false]
                  · cases hkw : e'.kind.writes with
                    | false => rfl
                    | true => exact (h hkw).elim
                | _ => rfl
          show p0.2.2.value = ((lastWhere evs.length (fun k => match (evs ++ [Ev.drainDev l'])[k]? with
              | some (.devWrite _ ee) => ee.kind.writes && decide (ee.loc = l') | x => false)).bind
            (fun k => match (evs ++ [Ev.drainDev l'])[k]? with
              | some (.devWrite _ ee) => some ee.value | _ => none)).getD 0
          rw [hlw]
          show p0.2.2.value = (match (evs ++ [Ev.drainDev l'])[w]? with | some (.devWrite _ ee) => some ee.value | _ => none).getD 0
          rw [get_snoc_lt hlt, hw]
          exact hval.symm
        · rw [valueIn_snoc (fun u h => durableUpdate_lt h)]
          exact hv.durable l'
    · refine vis_keep hv hcov ?_ rfl (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) ?_ rfl rfl
      · show (if l = l' then
          (s.devPending.find? (fun p => p.2.2.loc = l')).elim (s.word l) (fun p => p.2.2.value)
          else s.word l) = s.word l
        rw [if_neg (fun h => hl h.symm)]
      · unfold drainedAt
        rw [get_snoc_eq]
        simp only [readStep]
        rw [decide_eq_false hl]
        rfl
  | resetDev d =>
    have hcz : ∀ b, lastCreationAt (evs ++ [readStep s evs (.resetDev d)]) b evs.length =
        lastCreationAt evs b evs.length := fun b => lastCreationAt_snoc (Nat.le_refl _)
    by_cases hz : resetZeroes (evs ++ [readStep s evs (.resetDev d)]) d l evs.length = true
    · have hdevCell : (List.range (l + 1)).any (fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
          | none => false) = true := by
        simp only [resetZeroes] at hz
        rw [List.any_eq_true] at hz ⊢
        obtain ⟨b, hb, hb2⟩ := hz
        refine ⟨b, hb, ?_⟩
        rw [hcz b, ← hv.creator b] at hb2
        cases hc : s.cells b with
        | none =>
          simp only [hc, Option.map_none] at hb2
          cases hb2
        | some cell =>
          simp only [hc, Option.map_some, Option.some.injEq] at hb2
          simp only [Bool.and_eq_true] at hb2
          obtain ⟨h1, h2⟩ := hb2
          exact decide_eq_true ⟨decide_eq_true_iff.mp h1, decide_eq_true_iff.mp h2⟩
      refine vis_zero ?_ ?_ ?_ ?_ ?_ (keepsIn_last_of rfl)
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) then 0 else s.word l) = 0
        rw [if_pos hdevCell]
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) then 0 else s.durable l) = 0
        rw [if_pos hdevCell]
      · rw [updatesIn_last]
        show setsIn _ l _ = true
        unfold setsIn
        rw [zeroesIn_last]
        show (resetZeroes (evs ++ [readStep s evs (Step.resetDev d)]) d l evs.length ||
          faultsIn (evs ++ [readStep s evs (Step.resetDev d)]) l evs.length ||
          undWritesIn (evs ++ [readStep s evs (Step.resetDev d)]) l evs.length) = true
        rw [hz]
        simp only [faultsIn_last, undWritesIn_last, readStep, Bool.true_or]
      · rw [zeroesIn_last]
        exact hz
      · show valueIn l (evs ++ [_]) (some evs.length) = 0
        simp only [valueIn, get_snoc_eq, readStep]
    · have hdevCell : (List.range (l + 1)).any (fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
          | none => false) = false := by
        by_cases hc : (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) = true
        · rw [List.any_eq_true] at hc
          obtain ⟨b, hb, hb2⟩ := hc
          exfalso
          apply hz
          simp only [resetZeroes, List.any_eq_true]
          refine ⟨b, hb, ?_⟩
          rw [hcz b, ← hv.creator b]
          cases hc2 : s.cells b with
          | none =>
            simp only [hc2, Option.map_none] at hb2
            cases hb2
          | some cell =>
            simp only [hc2, Option.map_some, Option.some.injEq] at hb2
            obtain ⟨h1, h2⟩ := decide_eq_true_iff.mp hb2
            show (decide (s.creator b cell.gen = d) && decide (l < b + cell.size)) = true
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨h1, h2⟩
        · exact Bool.eq_false_iff.mpr hc
      refine vis_keep hv hcov ?_ ?_ (Or.inl ?_) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) then 0 else s.word l) = s.word l
        rw [if_neg (fun h => by rw [hdevCell] at h; cases h)]
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) then 0 else s.durable l) = s.durable l
        rw [if_neg (fun h => by rw [hdevCell] at h; cases h)]
      · rw [updatesIn_last]
        show setsIn _ l _ = false
        unfold setsIn
        rw [zeroesIn_last]
        simp only [faultsIn_last, undWritesIn_last, readStep, Bool.false_or, Bool.or_false]
        cases hrz : resetZeroes (evs ++ [Ev.resetDev d]) d l evs.length with
        | false => rfl
        | true => exact absurd hrz hz
  | clockJump c d =>
    exact vis_keep hv hcov rfl rfl (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
  | undWrite l' v' => exact absurd rfl (huw l' v')
  | restore snap => exact absurd rfl (hres snap)
  | _ => exact vis_keep hv hcov rfl rfl (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl

end Gabbro.Core.AB
