module

public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/- Event-list checks for the execution read from a list: each clause, cell creation and
  labelled store of an event list, kept by evaluation. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {evs : List Ev} {dom : Ctx → Nat} {outside : Ctx → Bool}

theorem mem_of_event {i : Nat} {e : Ev} (h : (Execution.ofList evs dom).event i = some e) : e ∈ evs :=
  List.mem_of_getElem? h

theorem lt_of_event {i : Nat} {e : Ev} (h : (Execution.ofList evs dom).event i = some e) : i < evs.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- Every checked clause holds. -/
def clausesOk (evs : List Ev) : Bool := evs.all fun e => match e with
  | .clause _ h => h
  | _ => true

theorem clausesKept_of (h : clausesOk evs = true) : ClausesKept (Execution.ofList evs dom) := by
  intro i c b he
  exact List.all_eq_true.mp h _ (mem_of_event he)

/-- The event creates the cell of `h`. -/
def isAllocOf (h : Handle) : Ev → Bool
  | .alloc _ b _ g _ _ _ _ _ _ shp => decide (b = h.base) && decide (g = h.gen)
  | .allocFresh _ b _ g _ _ _ _ _ _ shp _ => decide (b = h.base) && decide (g = h.gen)
  | _ => false

/-- The event, if it creates a cell, gives it a label into which `lb` flows. -/
def labelAbove (lb : Nat) : Ev → Bool
  | .alloc _ _ _ _ _ l _ _ _ _ shp => decide (lb &&& l = lb)
  | .allocFresh _ _ _ _ _ l _ _ _ _ _ _ => decide (lb &&& l = lb)
  | _ => true

/-- The event allocates at `base`, frees the cell at `base`, or crashes: it replaces the recorded cell
    there or frees it. A quarantine or revoke keeps its size and generation and only quarantines it. -/
def replacesAt (base : Nat) : Ev → Bool
  | .alloc _ b _ _ _ _ _ _ _ _ _ => decide (b = base)
  | .allocFresh _ b _ _ _ _ _ _ _ _ _ _ => decide (b = base)
  | .free _ h _ _ => decide (h.base = base)
  | .crash => true
  | .crashWarm => true
  | _ => false

/-- Every write stores data whose label flows into the label of its cell: zero, or a label below that of every
    creation of the cell in the whole list, with some creation of the cell before the write still the recorded
    cell at its base then (no later allocation there, free there or crash before the write). -/
def writesFit (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
  | some (.access h ev _ _) => !ev.kind.writes || decide (ev.label = 0) ||
      (((List.range i).any fun j => (evs[j]?).elim false fun a =>
          isAllocOf h a && (List.range i).all fun k =>
            (evs[k]?).elim true fun b => !(decide (j < k) && replacesAt h.base b)) &&
        (evs.all fun a => !isAllocOf h a || labelAbove ev.label a))
  | some (.devWrite h ev) => !ev.kind.writes || decide (ev.label = 0) ||
      (((List.range i).any fun j => (evs[j]?).elim false fun a =>
          isAllocOf h a && (List.range i).all fun k =>
            (evs[k]?).elim true fun b => !(decide (j < k) && replacesAt h.base b)) &&
        (evs.all fun a => !isAllocOf h a || labelAbove ev.label a))
  | some _ => true
  | none => true

/-- A creation still recorded at its base before a later index: allocations, frees and crashes in between
    would replace or free it, quarantines and revokes only quarantine it. -/
theorem cellsAt_alloc_current {j : Nat} {base size gen : Nat}
    {c owner label purpose dur shp : Nat} {kk : CellKind} {ly' : Nat → Option (Nat × Nat)}
    (halloc : evs[j]? = some (.alloc c base size gen owner label kk purpose dur ly' shp)) :
    ∀ {i : Nat}, j < i →
      (∀ k, j < k → k < i → ∀ b, evs[k]? = some b → replacesAt base b = false) →
      ∃ st, (Execution.ofList evs dom).cellsAt i base = some (size, gen, st) ∧
        st ≠ CellState.freed := by
  intro i
  induction i with
  | zero => intro hji; omega
  | succ i ih =>
    intro hji hbad
    by_cases hji' : j = i
    · subst hji'
      refine ⟨CellState.live, ?_, by decide⟩
      show Execution.cellsStep (evs[j]?) _ base = some (size, gen, CellState.live)
      simp only [Execution.cellsStep, halloc, ↓reduceIte]
    · have hlt : j < i := by omega
      obtain ⟨st, hist, hst⟩ := ih hlt (fun k hjk hki b hb => hbad k hjk (by omega) b hb)
      cases hbi : evs[i]? with
      | none =>
        refine ⟨st, ?_, hst⟩
        show Execution.cellsStep (evs[i]?) _ base = _
        simp only [hbi, Execution.cellsStep]
        exact hist
      | some b =>
        have hrep := hbad i hlt (by omega) b hbi
        cases b with
        | alloc c' b' sz' g' o' l' k' pu' du' ly'' shp' =>
          simp only [replacesAt, decide_eq_false_iff_not] at hrep
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep, if_neg (show ¬base = b' from fun h => hrep h.symm)]
          exact hist
        | allocFresh c' b' sz' g' o' l' k' pu' du' ly'' shp' cv' =>
          simp only [replacesAt, decide_eq_false_iff_not] at hrep
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep, if_neg (show ¬base = b' from fun h => hrep h.symm)]
          exact hist
        | free c' h' du' shp' =>
          simp only [replacesAt, decide_eq_false_iff_not] at hrep
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep, if_neg (show ¬base = h'.base from fun h => hrep h.symm)]
          exact hist
        | quarantine c' h' =>
          by_cases hb : h'.base = base
          · refine ⟨CellState.quarantined, ?_, by decide⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, hb, ↓reduceIte, hist, Option.map_some]
          · refine ⟨st, ?_, hst⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, if_neg (show ¬base = h'.base from fun h => hb h.symm)]
            exact hist
        | revoke c' h' =>
          by_cases hb : h'.base = base
          · refine ⟨CellState.quarantined, ?_, by decide⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, hb, ↓reduceIte, hist, Option.map_some]
          · refine ⟨st, ?_, hst⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, if_neg (show ¬base = h'.base from fun h => hb h.symm)]
            exact hist
        | crash =>
          simp only [replacesAt] at hrep
          cases hrep
        | crashWarm =>
          simp only [replacesAt] at hrep
          cases hrep
        | _ =>
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep]
          exact hist

theorem cellsAt_allocFresh_current {j : Nat} {base size gen : Nat}
    {c owner label purpose dur shp : Nat} {kk : CellKind} {ly' : Nat → Option (Nat × Nat)} {content : Loc → Nat}
    (halloc : evs[j]? = some (.allocFresh c base size gen owner label kk purpose dur ly' shp content)) :
    ∀ {i : Nat}, j < i →
      (∀ k, j < k → k < i → ∀ b, evs[k]? = some b → replacesAt base b = false) →
      ∃ st, (Execution.ofList evs dom).cellsAt i base = some (size, gen, st) ∧
        st ≠ CellState.freed := by
  intro i
  induction i with
  | zero => intro hji; omega
  | succ i ih =>
    intro hji hbad
    by_cases hji' : j = i
    · subst hji'
      refine ⟨CellState.live, ?_, by decide⟩
      show Execution.cellsStep (evs[j]?) _ base = some (size, gen, CellState.live)
      simp only [Execution.cellsStep, halloc, ↓reduceIte]
    · have hlt : j < i := by omega
      obtain ⟨st, hist, hst⟩ := ih hlt (fun k hjk hki b hb => hbad k hjk (by omega) b hb)
      cases hbi : evs[i]? with
      | none =>
        refine ⟨st, ?_, hst⟩
        show Execution.cellsStep (evs[i]?) _ base = _
        simp only [hbi, Execution.cellsStep]
        exact hist
      | some b =>
        have hrep := hbad i hlt (by omega) b hbi
        cases b with
        | alloc c' b' sz' g' o' l' k' pu' du' ly'' shp' =>
          simp only [replacesAt, decide_eq_false_iff_not] at hrep
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep, if_neg (show ¬base = b' from fun h => hrep h.symm)]
          exact hist
        | allocFresh c' b' sz' g' o' l' k' pu' du' ly'' shp' cv' =>
          simp only [replacesAt, decide_eq_false_iff_not] at hrep
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep, if_neg (show ¬base = b' from fun h => hrep h.symm)]
          exact hist
        | free c' h' du' shp' =>
          simp only [replacesAt, decide_eq_false_iff_not] at hrep
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep, if_neg (show ¬base = h'.base from fun h => hrep h.symm)]
          exact hist
        | quarantine c' h' =>
          by_cases hb : h'.base = base
          · refine ⟨CellState.quarantined, ?_, by decide⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, hb, ↓reduceIte, hist, Option.map_some]
          · refine ⟨st, ?_, hst⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, if_neg (show ¬base = h'.base from fun h => hb h.symm)]
            exact hist
        | revoke c' h' =>
          by_cases hb : h'.base = base
          · refine ⟨CellState.quarantined, ?_, by decide⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, hb, ↓reduceIte, hist, Option.map_some]
          · refine ⟨st, ?_, hst⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, if_neg (show ¬base = h'.base from fun h => hb h.symm)]
            exact hist
        | crash =>
          simp only [replacesAt] at hrep
          cases hrep
        | crashWarm =>
          simp only [replacesAt] at hrep
          cases hrep
        | _ =>
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep]
          exact hist

theorem storesWithinLabel_of (h : writesFit evs = true) : StoresWithinLabel (Execution.ofList evs dom) := by
  refine ⟨?_, ?_⟩
  intro i hh e a d he hw lb hcl
  have hi : evs[i]? = some (.access hh e a d) := he
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr (lt_of_event he))
  rw [hi] at hc
  change (!e.kind.writes || decide (e.label = 0) ||
    (((List.range i).any fun j => (evs[j]?).elim false fun a =>
        isAllocOf hh a && (List.range i).all fun k =>
          (evs[k]?).elim true fun b => !(decide (j < k) && replacesAt hh.base b)) &&
      (evs.all fun a => !isAllocOf hh a || labelAbove e.label a))) = true at hc
  rw [hw, Bool.not_true, Bool.false_or] at hc
  show e.label &&& lb = e.label
  rcases Bool.or_eq_true_iff.mp hc with h0 | h1
  · rw [decide_eq_true_eq] at h0
    rw [h0, Nat.zero_and]
  · rw [Bool.and_eq_true] at h1
    obtain ⟨hany, hall⟩ := h1
    obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.mp hany
    have hji : j < i := List.mem_range.mp hjmem
    cases hja : evs[j]? with
    | none => simp only [hja, Option.elim_none, Bool.false_eq_true] at hj
    | some ja =>
      rw [hja] at hj
      simp only [Option.elim_some] at hj
      rw [Bool.and_eq_true] at hj
      obtain ⟨hallocOf, hrange⟩ := hj
      cases ja with
      | alloc c b size g owner l kind purpose dur ly shp =>
        simp only [isAllocOf, Bool.and_eq_true, decide_eq_true_eq] at hallocOf
        obtain ⟨hb, hg⟩ := hallocOf
        subst hb
        subst hg
        have hbad : ∀ k, j < k → k < i → ∀ b, evs[k]? = some b → replacesAt hh.base b = false := by
          intro k hjk hki b hb
          have hk := List.all_eq_true.mp hrange k (List.mem_range.mpr hki)
          rw [hb] at hk
          simp only [Option.elim_some, hjk, decide_true, Bool.true_and] at hk
          cases hre : replacesAt hh.base b with
          | false => rfl
          | true => rw [hre] at hk; cases hk
        obtain ⟨st, hcells, hst⟩ := cellsAt_alloc_current (j := j) (base := hh.base) (size := size)
          (gen := hh.gen) hja hji hbad
        rcases hcl with ⟨n, size', owner, kind', purpose, st', -, hcr, hcells',
          hst'⟩ | ⟨hnone, hlb⟩
        · rcases hcr with ⟨c', dur', ly', _, hn⟩ | ⟨c', dur', ly', _, cv, hn⟩ <;>
            (have hthis := List.all_eq_true.mp hall _ (mem_of_event hn)
             simp only [isAllocOf, labelAbove, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
               decide_eq_true_eq] at hthis
             exact hthis)
        · exfalso
          exact hnone j size owner l kind purpose st ⟨hji, Or.inl ⟨c, dur, ly, shp, hja⟩, hcells, hst⟩
      | allocFresh c b size g owner l kind purpose dur ly shp content =>
        simp only [isAllocOf, Bool.and_eq_true, decide_eq_true_eq] at hallocOf
        obtain ⟨hb, hg⟩ := hallocOf
        subst hb
        subst hg
        have hbad : ∀ k, j < k → k < i → ∀ b, evs[k]? = some b → replacesAt hh.base b = false := by
          intro k hjk hki b hb
          have hk := List.all_eq_true.mp hrange k (List.mem_range.mpr hki)
          rw [hb] at hk
          simp only [Option.elim_some, hjk, decide_true, Bool.true_and] at hk
          cases hre : replacesAt hh.base b with
          | false => rfl
          | true => rw [hre] at hk; cases hk
        obtain ⟨st, hcells, hst⟩ := cellsAt_allocFresh_current (j := j) (base := hh.base) (size := size)
          (gen := hh.gen) hja hji hbad
        rcases hcl with ⟨n, size', owner, kind', purpose, st', -, hcr, hcells',
          hst'⟩ | ⟨hnone, hlb⟩
        · rcases hcr with ⟨c', dur', ly', _, hn⟩ | ⟨c', dur', ly', _, cv, hn⟩ <;>
            (have hthis := List.all_eq_true.mp hall _ (mem_of_event hn)
             simp only [isAllocOf, labelAbove, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
               decide_eq_true_eq] at hthis
             exact hthis)
        · exfalso
          exact hnone j size owner l kind purpose st ⟨hji, Or.inr ⟨c, dur, ly, shp, content, hja⟩, hcells, hst⟩
      | _ => cases hallocOf
  · intro i hh e he hw lb hcl
    have hi : evs[i]? = some (.devWrite hh e) := he
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (lt_of_event he))
    rw [hi] at hc
    change (!e.kind.writes || decide (e.label = 0) ||
      (((List.range i).any fun j => (evs[j]?).elim false fun a =>
          isAllocOf hh a && (List.range i).all fun k =>
            (evs[k]?).elim true fun b => !(decide (j < k) && replacesAt hh.base b)) &&
        (evs.all fun a => !isAllocOf hh a || labelAbove e.label a))) = true at hc
    rw [hw, Bool.not_true, Bool.false_or] at hc
    show e.label &&& lb = e.label
    rcases Bool.or_eq_true_iff.mp hc with h0 | h1
    · rw [decide_eq_true_eq] at h0
      rw [h0, Nat.zero_and]
    · rw [Bool.and_eq_true] at h1
      obtain ⟨hany, hall⟩ := h1
      obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.mp hany
      have hji : j < i := List.mem_range.mp hjmem
      cases hja : evs[j]? with
      | none => simp only [hja, Option.elim_none, Bool.false_eq_true] at hj
      | some ja =>
        rw [hja] at hj
        simp only [Option.elim_some] at hj
        rw [Bool.and_eq_true] at hj
        obtain ⟨hallocOf, hrange⟩ := hj
        cases ja with
        | alloc c b size g owner l kind purpose dur ly shp =>
          simp only [isAllocOf, Bool.and_eq_true, decide_eq_true_eq] at hallocOf
          obtain ⟨hb, hg⟩ := hallocOf
          subst hb
          subst hg
          have hbad : ∀ k, j < k → k < i → ∀ b, evs[k]? = some b → replacesAt hh.base b = false := by
            intro k hjk hki b hb
            have hk := List.all_eq_true.mp hrange k (List.mem_range.mpr hki)
            rw [hb] at hk
            simp only [Option.elim_some, hjk, decide_true, Bool.true_and] at hk
            cases hre : replacesAt hh.base b with
            | false => rfl
            | true => rw [hre] at hk; cases hk
          obtain ⟨st, hcells, hst⟩ := cellsAt_alloc_current (j := j) (base := hh.base) (size := size)
            (gen := hh.gen) hja hji hbad
          rcases hcl with ⟨n, size', owner, kind', purpose, st', -, hcr, hcells',
            hst'⟩ | ⟨hnone, hlb⟩
          · rcases hcr with ⟨c', dur', ly', _, hn⟩ | ⟨c', dur', ly', _, cv, hn⟩ <;>
              (have hthis := List.all_eq_true.mp hall _ (mem_of_event hn)
               simp only [isAllocOf, labelAbove, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
                 decide_eq_true_eq] at hthis
               exact hthis)
          · exfalso
            exact hnone j size owner l kind purpose st ⟨hji, Or.inl ⟨c, dur, ly, shp, hja⟩, hcells, hst⟩
        | allocFresh c b size g owner l kind purpose dur ly shp content =>
          simp only [isAllocOf, Bool.and_eq_true, decide_eq_true_eq] at hallocOf
          obtain ⟨hb, hg⟩ := hallocOf
          subst hb
          subst hg
          have hbad : ∀ k, j < k → k < i → ∀ b, evs[k]? = some b → replacesAt hh.base b = false := by
            intro k hjk hki b hb
            have hk := List.all_eq_true.mp hrange k (List.mem_range.mpr hki)
            rw [hb] at hk
            simp only [Option.elim_some, hjk, decide_true, Bool.true_and] at hk
            cases hre : replacesAt hh.base b with
            | false => rfl
            | true => rw [hre] at hk; cases hk
          obtain ⟨st, hcells, hst⟩ := cellsAt_allocFresh_current (j := j) (base := hh.base) (size := size)
            (gen := hh.gen) hja hji hbad
          rcases hcl with ⟨n, size', owner, kind', purpose, st', -, hcr, hcells',
            hst'⟩ | ⟨hnone, hlb⟩
          · rcases hcr with ⟨c', dur', ly', _, hn⟩ | ⟨c', dur', ly', _, cv, hn⟩ <;>
              (have hthis := List.all_eq_true.mp hall _ (mem_of_event hn)
               simp only [isAllocOf, labelAbove, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
                 decide_eq_true_eq] at hthis
               exact hthis)
          · exfalso
            exact hnone j size owner l kind purpose st ⟨hji, Or.inr ⟨c, dur, ly, shp, content, hja⟩, hcells, hst⟩
        | _ => simp only [isAllocOf, Bool.false_eq_true] at hallocOf

