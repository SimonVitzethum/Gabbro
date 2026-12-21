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

/-- The access case of `visInv_point`: a writing access moves the word to the written value, a
    non-writing or other-word access leaves both contents following the updates. -/
theorem visInv_access {s : State} {evs : List Ev} {c : Ctx} {via : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} (hv : VisInv s evs) (hcov : CovInv evs) (l : Loc) :
    (Step.apply s (.access c via ev a d)).word l =
        valueIn l (evs ++ [readStep s evs (.access c via ev a d)])
          (visibleUpdate s.durRegion (evs ++ [readStep s evs (.access c via ev a d)]) l) ∧
      (Step.apply s (.access c via ev a d)).durable l =
        valueIn l (evs ++ [readStep s evs (.access c via ev a d)])
          (durableUpdate s.durRegion (evs ++ [readStep s evs (.access c via ev a d)]) l) := by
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

end Gabbro.Core.AB
