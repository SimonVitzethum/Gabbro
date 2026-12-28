module

public import Core.Trusted.Properties2
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Axiomatic.OfEvents

/-
  The legs added for releases and for progress in B are not degenerate: a send marked as a release without a
  declaration breaks the release leg in A and in B and is seen by the observer; a set whose only execution
  has a context that acted and cannot act again breaks progress in B, and a set without such a context
  keeps it; an access to a cell whose layout declares no slot there breaks typed memory in B.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations without any release. -/
def noReleaseDecl : Decl :=
  { constDuration := none, budget := fun _ => none, memLimit := fun _ => none, holdLimit := fun _ => none,
    recover := fun _ => true, outside := fun _ => false, clearance := fun _ => 0, release := fun _ _ => false,
    level := fun _ => 0, deterministic := false,
    items := fun _ => false, random := fun _ => [], ends := [], terminates := fun _ => false, expected := fun _ => none,
    privacy := fun _ => none, guess := fun _ => none, protocol := fun _ => none, share := fun _ => none, session := fun _ => none, reach := fun _ => none, faults := none }

/-- A run of A whose only step is a send marked as a release breaks the release leg when nothing is
    declared. -/
theorem releasesDeclared_refutable :
    ¬ ReleasesDeclared noReleaseDecl (State.empty fun _ => 0) [.send 0 ⟨0, 0, 0⟩ 0 true none] := by
  intro h
  exact Bool.false_ne_true (h.1 0 _ List.getElem?_cons_zero rfl)

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An execution whose only event is a send marked as a release breaks the release leg of B when nothing is
    declared. -/
theorem execution_releasesDeclared_refutable :
    ¬ (Execution.ofList [.send 0 ⟨0, 0, 0⟩ 0 true none] fun _ => 0).ReleasesDeclared (fun _ _ => false) fun _ => 0 := by
  intro h
  exact Bool.false_ne_true (h.1 0 0 ⟨0, 0, 0⟩ 0 none List.getElem?_cons_zero)

/-- A send marked as a release on a channel without a declared release is an observation. -/
theorem obsOf_undeclared_release (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (chan : Nat → Nat) (ℓ i c : Nat) (m : Message) (ch : Nat) (a : Option Nat)
    (ho : outside c = false) (hch : Flows (chan ch) ℓ) (hr : release c ch = false) :
    x.obsOf hw outside conf clearance release chan ℓ i (some (.send c m ch true a)) =
      some (.sent c ch m.qid m.payload) := by
  show ite _ _ _ = _
  rw [if_pos ⟨ho, hch⟩, if_neg (fun h => Bool.false_ne_true (hr ▸ h.2))]

/-- The execution in which context `0` reaches a point and nothing else happens. -/
def markOnly : Execution := Execution.ofList [.mark 0 0] fun _ => 0

/-- Without code no context waits for the outside. -/
theorem waitingB_noCode {x : Execution} {hw : Hw} {dev : Ctx → Bool} {c : Ctx} :
    ¬ x.WaitingB { instr := fun _ => none, entry := fun _ => 0 } hw dev c := fun h =>
  match h with
  | .answer _ _ _ _ _ hi _ => by cases hi
  | .lock _ _ _ _ _ hi _ _ => by cases hi
  | .join _ _ _ _ _ hi _ _ _ => by cases hi
  | .poll _ _ _ _ _ hi _ _ _ _ _ _ _ _ _ _ => by cases hi
  | .pollAsked _ _ _ _ _ hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by cases hi
  | .preempt _ _ _ _ _ hi _ _ => by cases hi

/-- Progress in B can fail: in the set whose only execution is `markOnly`, context `0` acted, has not ended
    and cannot act again. -/
theorem progressesB_refutable (hw : Hw) :
    ¬ ProgressesB (fun x => x = markOnly) { instr := fun _ => none, entry := fun _ => 0 } hw (fun _ => false) (fun _ => false) := by
  intro h
  replace h := h.1
  have hend : ∀ i shp, markOnly.event i ≠ some (.endCtx 0 shp) := by
    intro i shp hi
    cases i with
    | zero =>
      change [Ev.mark 0 0][0]? = some _ at hi
      rw [List.getElem?_cons_zero] at hi
      cases hi
    | succ i =>
      change [Ev.mark 0 0][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  have hext : markOnly.Extends markOnly :=
    ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  have hnc : ∀ i, markOnly.size ≤ i → markOnly.event i ≠ some .crash := by
    intro i hi hc
    cases i with
    | zero => cases hi
    | succ i =>
      change [Ev.mark 0 0][i + 1]? = some _ at hc
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hc
      cases hc
  obtain ⟨y, hy, _, _, i, hi, e, he, _⟩ := (h markOnly rfl 0 rfl (Or.inl rfl) markOnly rfl hext
    (fun i hi => ⟨hnc i hi, fun hc => by
      cases i with
      | zero => change [Ev.mark 0 0][0]? = some _ at hc; rw [List.getElem?_cons_zero] at hc; cases hc
      | succ i =>
        change [Ev.mark 0 0][i + 1]? = some _ at hc
        rw [List.getElem?_cons_succ, List.getElem?_nil] at hc
        cases hc⟩)
    (fun i shp hi => by
      rcases hi with hi | ⟨_, _, _, hi⟩
      · exact absurd hi (hend i shp)
      · cases i with
        | zero =>
          change [Ev.mark 0 0][0]? = some _ at hi
          rw [List.getElem?_cons_zero] at hi
          cases hi
        | succ i =>
          change [Ev.mark 0 0][i + 1]? = some _ at hi
          rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
          cases hi)).resolve_left waitingB_noCode
  subst hy
  have hsize : markOnly.size = 1 := rfl
  cases i with
  | zero => omega
  | succ i =>
    change [Ev.mark 0 0][i + 1]? = some _ at he
    rw [List.getElem?_cons_succ, List.getElem?_nil] at he
    cases he

/-- An execution whose one cell declares no slot and is read. -/
def untypedAccess : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0,
    .access ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0] fun _ => 0

/-- Typed memory can fail: the access goes to a cell whose layout declares no slot. -/
theorem typed_refutable : ¬ Typed untypedAccess := by
  intro h
  obtain ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, hn, _, _, hly, _⟩ :=
    h.1 1 ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0 rfl
  cases n with
  | zero =>
    have h0 : untypedAccess.event 0 = some (Ev.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0) := rfl
    rcases hn with hn | ⟨cv, hn⟩
    · rw [h0] at hn
      cases hn
      change none = some (0, 1) at hly
      cases hly
    · rw [h0] at hn
      cases hn
  | succ n =>
    cases n with
    | zero =>
      have h1 : untypedAccess.event 1 =
          some (Ev.access ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0) := rfl
      rcases hn with hn | ⟨cv, hn⟩ <;> rw [h1] at hn <;> cases hn
    | succ n =>
      rcases hn with hn | ⟨cv, hn⟩
      · change ([Ev.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0,
          Ev.access ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0] :
          List Ev)[n + 2]? = some _ at hn
        rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at hn
        cases hn
      · change ([Ev.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0,
          Ev.access ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0] :
          List Ev)[n + 2]? = some _ at hn
        rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at hn
        cases hn

end Gabbro.Core.Axiomatic
