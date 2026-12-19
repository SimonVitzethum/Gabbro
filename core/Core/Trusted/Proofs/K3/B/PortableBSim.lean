module

public import Core.Trusted.Proofs.K3.B.RunsB
public import Core.Trusted.Proofs.K3.B.NoiseB
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Helpers for the portability replay over machine B at `p0` (assignment K3-B5): the indexed
  event list of a built execution, the timing-cell state read off a prefix of it, and its
  domain. The replay drops crashes, transient runs, noise and write-backs and recomputes tick
  durations and touches under the new hardware choice; only the untimed threads are compared.
-/

/-- The events of a list with their indices, from `n` on. -/
def idxList : Nat → List Ev → List (Nat × Ev)
  | _, [] => []
  | n, e :: l => (n, e) :: idxList (n + 1) l

/-- Membership in an indexed list. -/
theorem mem_idxList {n i : Nat} {l : List Ev} {e : Ev} :
    (i, e) ∈ idxList n l ↔ ∃ k, i = n + k ∧ l[k]? = some e := by
  induction l generalizing n with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨k, -, hk⟩
      have hk' : k < ([] : List Ev).length := (List.getElem_of_getElem? hk).1
      simp only [List.length_nil] at hk'
      omega
  | cons a l ih =>
    simp only [idxList, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨hi, rfl⟩ | h)
      · exact ⟨0, hi, List.getElem?_cons_zero⟩
      · obtain ⟨k, hi, hk⟩ := ih.mp h
        exact ⟨k + 1, by omega, by rw [List.getElem?_cons_succ]; exact hk⟩
    · rintro ⟨k, hi, hk⟩
      cases k with
      | zero =>
        left
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        exact ⟨hi, hk.symm⟩
      | succ k =>
        right
        apply ih.mpr
        refine ⟨k, by omega, ?_⟩
        rw [List.getElem?_cons_succ] at hk
        exact hk

/-- The timing-cell state a list of events leaves on cell `cell`, folded from `0`. -/
def cellFold (cell : Nat) (l : List Ev) : Nat :=
  l.foldl (fun w e => (e.setsCell).elim w (fun p => if p.1 = cell then p.2 else w)) 0

/-- The timing-cell state of an execution from a list at index `j` is the fold over its first
    `j` events. -/
theorem uarchAt_ofList_take (L : List Ev) (dom : Ctx → Nat) (dur : Option (Nat × Nat))
    (j cell : Nat) :
    (Execution.ofList L dom dur).uarchAt j cell =
      (L.take j).foldl (fun w e => (e.setsCell).elim w (fun p => if p.1 = cell then p.2 else w))
        0 := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    simp only [Execution.uarchAt, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [List.take_succ, List.foldl_append]
    have hih : ((List.range j).foldl
        (fun w i => (((Execution.ofList L dom dur).event i).bind Ev.setsCell).elim w
          (fun p => if p.1 = cell then p.2 else w)) 0) =
        (L.take j).foldl (fun w e => (e.setsCell).elim w
          (fun p => if p.1 = cell then p.2 else w)) 0 := ih L
    rw [hih, ofList_event]
    cases hLj : L[j]? with
    | none =>
      simp only [hLj, Option.toList_none, Option.bind_none, List.foldl_nil] <;> rfl
    | some e =>
      simp only [hLj, Option.toList_some, Option.bind_some, List.foldl_cons,
        List.foldl_nil] <;> rfl

/-- Folding a list whose events set no cell leaves the state unchanged. -/
theorem foldl_cell_none : ∀ (mid : List Ev) (w cell : Nat),
    (∀ e ∈ mid, e.setsCell = none) →
    mid.foldl (fun w e => (e.setsCell).elim w (fun p => if p.1 = cell then p.2 else w)) w = w := by
  intro mid
  induction mid with
  | nil =>
    intro w cell _
    rfl
  | cons e mid ih =>
    intro w cell hmid
    simp only [List.foldl_cons]
    have he : e.setsCell = none := hmid e List.mem_cons_self
    simp only [he, Option.elim_none]
    exact ih w cell (fun e' he' => hmid e' (List.mem_cons_of_mem _ he'))

/-- Appending events that set no cell leaves the folded state unchanged. -/
theorem cellFold_append_none {cell : Nat} {l mid : List Ev}
    (hmid : ∀ e ∈ mid, e.setsCell = none) : cellFold cell (l ++ mid) = cellFold cell l := by
  show (l ++ mid).foldl _ 0 = l.foldl _ 0
  rw [List.foldl_append]
  exact foldl_cell_none mid _ cell hmid

/-- Appending one event that sets no cell leaves the folded state unchanged. -/
theorem cellFold_append_single_none {cell : Nat} {l : List Ev} {e : Ev}
    (he : e.setsCell = none) : cellFold cell (l ++ [e]) = cellFold cell l :=
  cellFold_append_none (fun e' he' => by
    simp only [List.mem_singleton] at he'
    subst he'
    exact he)

/-- Context `0` is in domain `0` at every index of an execution from a list with no domain
    switch and no spawn. -/
theorem domainAt_p0_ofList {evs : List Ev}
    (hno : ∀ (i : Nat) (e : Ev), evs[i]? = some e → (∀ c d shp, e ≠ Ev.switchDomain c d shp) ∧
      ∀ c c' d, e ≠ Ev.spawn c c' d) (i : Nat) :
    (Execution.ofList evs (M0.initDom p0) none).DomainAt 0 i 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hdom, -⟩ := p0_declAt
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · intro s d' shp _ hsw
    exact ((hno s _ hsw).1 0 d' shp rfl).elim
  · intro s c0 d' hsp
    exact ((hno s _ hsp).2 c0 0 d' rfl).elim
  · show (M0.initDom p0) 0 = 0
    exact hdom 0

/-- An event the replay builds: the send, a tick, a touch, an answer at label `0` with a word
    payload, or a crash. -/
def YEvForm (e : Ev) : Prop :=
  e = sendEvN ∨ (∃ d _rd, e = .tick 0 d _rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
    (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ e = .crash

/-- Correspondence of the owed tick of an original control and a replayed one over the built
    list `lst` on timing cell `cell'`: both owe nothing, or both owe the same instruction with
    the same ticked flag, the replayed pending charged to the state `lst` has reached. -/
def PendCorr (cell' : Nat) (t tu : TCtl) (lst : List Ev) : Prop :=
  (t.owed = none ∧ tu.owed = none) ∨
  (∃ p p', t.owed = some p ∧ tu.owed = some p' ∧ p.ins = p'.ins ∧ p.ticked = p'.ticked ∧
    p'.w = cellFold cell' lst ∧ p'.cell = cell')

/-- A built event is no domain switch and no spawn. -/
theorem yEvForm_ne {e : Ev} (h : YEvForm e) :
    (∀ c d shp, e ≠ Ev.switchDomain c d shp) ∧ ∀ c c' d, e ≠ Ev.spawn c c' d := by
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl <;>
    refine ⟨fun c d shp hcontra => ?_, fun c c' d hcontra => ?_⟩ <;> cases hcontra

/-- Context `0` is in domain `0` at every index of an execution built from a list of built
    events. -/
theorem domainAt_ofForms {evs : List Ev} (hforms : ∀ e ∈ evs, YEvForm e) (i : Nat) :
    (Execution.ofList evs (M0.initDom p0) none).DomainAt 0 i 0 :=
  domainAt_p0_ofList (fun i e hi => yEvForm_ne (hforms e (List.mem_of_getElem? hi))) i

/-- The send of an invariant control emits the plain send event. -/
theorem emits_send_binv {y : Execution} {h' : Hw} {tu : TCtl} (hu : BInv tu) (w i : Nat) :
    Emits y h' (fun ins' => h'.dur ins' w ((tu.atJoin (M0.code p0).joinAt).view ins')) 0 i
      (tu.atJoin (M0.code p0).joinAt) (.send 0 0 0 0 false none) sendEvN
      ((tu.atJoin (M0.code p0).joinAt).next) := by
  obtain ⟨hreg, hlab, hrel, -, -, -, -, hctl, -⟩ := bInv_atJoin hu (M0.code p0).joinAt
  have hctlLab : (tu.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
    simp only [TCtl.ctlLab, hctl, List.foldl_nil]
  have hem := Emits.send (x := y) (hw := h')
    (dur := fun ins' => h'.dur ins' w ((tu.atJoin (M0.code p0).joinAt).view ins')) (c := 0)
    (i := i) (t := tu.atJoin (M0.code p0).joinAt) 0 0 0 0 false none none rfl
  simpa only [hreg 0, hlab 0, hctlLab, hrel 0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    ite_false, joinLabel, Nat.or_zero, Nat.zero_or, sendEvN] using hem

/-- The tick of a list built so far, read off its prefix in the final execution. -/
theorem uarchAt_append_take {L tail : List Ev} {cell : Nat} :
    (Execution.ofList (L ++ tail) (M0.initDom p0) none).uarchAt L.length cell =
      cellFold cell L := by
  rw [uarchAt_ofList_take]
  have htake : (L ++ tail).take L.length = L := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [htake]
  rfl

end Gabbro.Core.Goal
