module

public import Core.Trusted.Proofs.Runs.SecureAStates
public import Core.Trusted.Proofs.Axiomatic.SecrecySatisfiable
public import Core.Trusted.Proofs.Runs.SecureAReadReach
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-
  The observations of the secret run of `SecureAStates` and of its zeroed match: over A the two runs have
  the same timed inputs (none at level `0`), the same timed observations (the question at time `1` and the
  send of `0` at time `101`), the same changes of the shared timing cells (none are shared), no transient
  start or register fault, and the same changes of the contexts that can act (context `0` throughout);
  their lengths and per-step enabledness lists differ. So the premises of `CodeModel.SecureA`'s matching
  clause hold of this pair with the change-list form, and with no per-step or length form.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- The state of the secret run after `j` choices. -/
noncomputable def aSState : Nat → CSys
  | 0 => aU0
  | 1 => aSU1
  | 2 => aSU2
  | 3 => aSU3
  | 4 => aSU4
  | 5 => aSU5
  | 6 => aSU6
  | _ => aSU7

/-- The state of the zeroed run after `j` choices. -/
noncomputable def aZState : Nat → CSys
  | 0 => aU0
  | 1 => aZU1
  | 2 => aZU2
  | 3 => aZU3
  | 4 => aZU4
  | 5 => aZU5
  | 6 => aZU6
  | 7 => aZU7
  | 8 => aZU8
  | 9 => aZU9
  | _ => aZU10

/-- A step labelled by an action of `c` starts from a state in which `c` is started: only `CStep.act`
    produces such a label. -/
theorem started_of_act {u : CSys} {c : Ctx} {r : Option Step} {v : Bool} {d cell w : Nat} {rd : Bool} {t : CSys}
    (h : CStep aCode aDecl aHw u (some (.act c r v d cell w rd)) t) : u.ref.started c = true := by
  cases h with
  | act hfin hout hstarted hend hinstr hex => exact hstarted

/-- The take action available from the state after the ask (for enabledness there; the traces take
    the answer first). -/
noncomputable def aSTake1 : CSys := ⟨Step.apply (applyOpt aSU1.ref none) (.tick 0 (aDur (.take 0 0) aSU1) true), upd aSU1.ctl 0 { ((aSU1.ctl 0).atJoin aCode) with msg := upd ((aSU1.ctl 0).atJoin aCode).msg 0 (newestReceived aSU1.ref 0 (((aSU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aSU1.ctl 0).atJoin aCode).lab 0) ((aSU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU1.ctl 0).atJoin aCode).taken 0 aSU1.ref.received.length, pc := ((aSU1.ctl 0).atJoin aCode).pc + 1 }, upd aSU1.uarch (aHw.timingCell (aSU1.ref.dom 0)) (aHw.touch (aSU1.uarch (aHw.timingCell (aSU1.ref.dom 0))) (.take 0 0) (touchOf aSU1.ref (aSU1.ctl 0) { ((aSU1.ctl 0).atJoin aCode) with msg := upd ((aSU1.ctl 0).atJoin aCode).msg 0 (newestReceived aSU1.ref 0 (((aSU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aSU1.ctl 0).atJoin aCode).lab 0) ((aSU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU1.ctl 0).atJoin aCode).taken 0 aSU1.ref.received.length, pc := ((aSU1.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))), aSU1.timeline ++ [(0, 0, aDur (.take 0 0) aSU1)]⟩

theorem aStepSTake1 : CStep aCode aDecl aHw aSU1 (some (.act 0 none (visibleTo aSU1.ref none) (aDur (.take 0 0) aSU1) (aHw.timingCell (aSU1.ref.dom 0)) (aHw.touch (aSU1.uarch (aHw.timingCell (aSU1.ref.dom 0))) (.take 0 0) (touchOf aSU1.ref (aSU1.ctl 0) { ((aSU1.ctl 0).atJoin aCode) with msg := upd ((aSU1.ctl 0).atJoin aCode).msg 0 (newestReceived aSU1.ref 0 (((aSU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aSU1.ctl 0).atJoin aCode).lab 0) ((aSU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU1.ctl 0).atJoin aCode).taken 0 aSU1.ref.received.length, pc := ((aSU1.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aSTake1 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_missing rfl)

/-- The take action available from the state after the ask (for enabledness there; the traces take
    the answer first). -/
noncomputable def aZTake1 : CSys := ⟨Step.apply (applyOpt aZU1.ref none) (.tick 0 (aDur (.take 0 0) aZU1) true), upd aZU1.ctl 0 { ((aZU1.ctl 0).atJoin aCode) with msg := upd ((aZU1.ctl 0).atJoin aCode).msg 0 (newestReceived aZU1.ref 0 (((aZU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aZU1.ctl 0).atJoin aCode).lab 0) ((aZU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU1.ctl 0).atJoin aCode).taken 0 aZU1.ref.received.length, pc := ((aZU1.ctl 0).atJoin aCode).pc + 1 }, upd aZU1.uarch (aHw.timingCell (aZU1.ref.dom 0)) (aHw.touch (aZU1.uarch (aHw.timingCell (aZU1.ref.dom 0))) (.take 0 0) (touchOf aZU1.ref (aZU1.ctl 0) { ((aZU1.ctl 0).atJoin aCode) with msg := upd ((aZU1.ctl 0).atJoin aCode).msg 0 (newestReceived aZU1.ref 0 (((aZU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aZU1.ctl 0).atJoin aCode).lab 0) ((aZU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU1.ctl 0).atJoin aCode).taken 0 aZU1.ref.received.length, pc := ((aZU1.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))), aZU1.timeline ++ [(0, 0, aDur (.take 0 0) aZU1)]⟩

theorem aStepZTake1 : CStep aCode aDecl aHw aZU1 (some (.act 0 none (visibleTo aZU1.ref none) (aDur (.take 0 0) aZU1) (aHw.timingCell (aZU1.ref.dom 0)) (aHw.touch (aZU1.uarch (aHw.timingCell (aZU1.ref.dom 0))) (.take 0 0) (touchOf aZU1.ref (aZU1.ctl 0) { ((aZU1.ctl 0).atJoin aCode) with msg := upd ((aZU1.ctl 0).atJoin aCode).msg 0 (newestReceived aZU1.ref 0 (((aZU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aZU1.ctl 0).atJoin aCode).lab 0) ((aZU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU1.ctl 0).atJoin aCode).taken 0 aZU1.ref.received.length, pc := ((aZU1.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aZTake1 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_missing rfl)

/-- At every state of the aSState run, context `0` and no other can act: the next instruction is
    always there, and no other context is started. -/
theorem enabled_aSState (j : Nat) (hj : j ≤ 7) (c : Ctx) :
    Enabled aCode aDecl aHw (aSState j) c ↔ c = 0 := by
  interval_cases j
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepS1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepSTake1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepS3⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepS4⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepS5⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepS6⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepS7⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepSFin⟩
/-- At every state of the aZState run, context `0` and no other can act: the next instruction is
    always there, and no other context is started. -/
theorem enabled_aZState (j : Nat) (hj : j ≤ 10) (c : Ctx) :
    Enabled aCode aDecl aHw (aZState j) c ↔ c = 0 := by
  interval_cases j
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZ1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZTake1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZ3⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZ4⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZ5⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZ6⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZ7⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZ8⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZ9⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZ10⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
      have hs := started_of_act hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, _, aStepZFin⟩
open Classical in
/-- One unfolding of `changesOf`, as `changesB_cons_step` over B. -/
theorem changesOf_cons_step {α : Type} (a : α × Nat) (l : List (α × Nat)) :
    changesOf (a :: l) = match changesOf l with
      | [] => [a]
      | x :: rest => if a.1 = x.1 then a :: rest else a :: x :: rest := by
  show List.foldr (fun a acc => match acc with
        | b :: rest => if a.1 = b.1 then a :: rest else a :: acc
        | [] => [a]) [] (a :: l) =
      match List.foldr (fun a acc => match acc with
        | b :: rest => if a.1 = b.1 then a :: rest else a :: acc
        | [] => [a]) [] l with
      | [] => [a]
      | x :: rest => if a.1 = x.1 then a :: rest else a :: x :: rest
  rw [List.foldr_cons]
  cases h : List.foldr (fun a acc => match acc with
      | b :: rest => if a.1 = b.1 then a :: rest else a :: acc
      | [] => [a]) [] l with
  | nil => rfl
  | cons x rest => rfl

/-- A list whose entries all have first component `f` has the one change `(f, first time)`. -/
theorem changesOf_const_head {α : Type} {f : α} (a : α × Nat) (l : List (α × Nat))
    (h : ∀ x ∈ a :: l, x.1 = f) : changesOf (a :: l) = [(f, a.2)] := by
  induction l generalizing a with
  | nil =>
    have haf : a.1 = f := h a (List.mem_cons_self)
    rw [show changesOf [a] = [a] from rfl, show a = (f, a.2) from Prod.ext haf rfl]
  | cons b l ih =>
    have haf : a.1 = f := h a (List.mem_cons_self)
    rw [changesOf_cons_step, ih b (fun x hx => h x (List.mem_cons_of_mem a hx))]
    dsimp only
    rw [if_pos haf, show a = (f, a.2) from Prod.ext haf rfl]

/-- The changes of a bounded constant range, as over B. -/
theorem changesOf_map_range_const_le {α : Type} {f : α} {n : Nat} (g : Nat → α × Nat)
    (h : ∀ j, j ≤ n → (g j).1 = f) : changesOf ((List.range (n + 1)).map g) = [(f, (g 0).2)] := by
  induction n generalizing g with
  | zero =>
    rw [show (List.range (0 + 1)).map g = [g 0] from rfl,
      show changesOf [g 0] = [g 0] from rfl,
      show g 0 = (f, (g 0).2) from Prod.ext (h 0 (Nat.zero_le 0)) rfl]
  | succ n ih =>
    rw [Gabbro.Core.Axiomatic.map_range_succ_cons]
    refine changesOf_const_head (g 0) _ (fun x hx => ?_)
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h 0 (Nat.zero_le _)
    · rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact h (j + 1) (by have hj' : j < n + 1 := List.mem_range.mp hj; omega)

/-- The state after `j` secret choices is the `j`-th named state. -/
theorem lastState_aTrS (j : Nat) (hj : j ≤ 7) : lastState aU0 (aTrS.take j) = aSState j := by
  interval_cases j <;> rfl

/-- The state after `j` zeroed choices is the `j`-th named state. -/
theorem lastState_aTrZ (j : Nat) (hj : j ≤ 10) : lastState aU0 (aTrZ.take j) = aZState j := by
  interval_cases j <;> rfl



/-- The execution of B that the secret run reads as, as `CodeModel.readOf` reads it. -/
def aReadOf (tr : List (Option CEv × CSys)) : Execution :=
  Execution.ofList (AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit (tr.map Prod.fst)))
    (fun _ => 0) none


/-- No timed input at level `0` in the secret run: its only answer is above `0`. -/
theorem aReadS_lowInputs :
    (aReadOf aTrS).lowInputs aDecl.outside aDecl.clearance aHw.wall aHw.isolated 0 = [] := rfl

/-- No timed input at level `0` in the zeroed run. -/
theorem aReadZ_lowInputs :
    (aReadOf aTrZ).lowInputs aDecl.outside aDecl.clearance aHw.wall aHw.isolated 0 = [] := rfl

/-- The timed observations at level `0` agree: the question at time `1`, the send of `0` at time `101`. -/
theorem aRead_lowOutputs_eq :
    (aReadOf aTrZ).lowOutputs aHw aDecl.outside aHw.confined aDecl.clearance aDecl.release aDecl.channelLevel aDecl.level
        aHw.isolated 0 =
      (aReadOf aTrS).lowOutputs aHw aDecl.outside aHw.confined aDecl.clearance aDecl.release aDecl.channelLevel aDecl.level
        aHw.isolated 0 := by
  unfold aReadOf
  rw [aReadZ_events, aReadS_events]
  rfl

/-- No transient start or register fault in the secret run. -/
theorem aTrS_noise : noiseOf aTrS = [] := rfl

/-- No transient start or register fault in the zeroed run. -/
theorem aTrZ_noise : noiseOf aTrZ = [] := rfl

/-- The zeroed run has zero secrets at level `0`: its only answer carries payload `0`, and no outside
    party writes. -/
theorem aReadZ_secretsZero : (aReadOf aTrZ).SecretsZero aDecl.outside aDecl.clearance 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hi _
    unfold aReadOf at hi
    rw [aReadZ_events] at hi
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hlt21 : i < 21 := hlt
    interval_cases i <;> cases hi <;> rfl
  · intro i h e a d _ hout
    exact (Bool.false_ne_true hout).elim
  · intro i c b sz g o l k pu du ly shp hev hout _
    exact (Bool.false_ne_true hout).elim
  · intro i c b sz g o l k pu du ly shp cv hev hout _
    exact (Bool.false_ne_true hout).elim
  · intro i c d hh a shp hev hout _ _
    exact (Bool.false_ne_true hout).elim
  · intro i c d hh shp hev hout _
    exact (Bool.false_ne_true hout).elim

/-- The shared timing cells never change in the secret run: no cell is shared, and the one entry is at
    time `1`. -/
theorem aSharedSeenS : sharedSeen aHw aTrS = [(fun _ => none, 1)] := by
  unfold sharedSeen
  show changesOf [(sharedView aHw aSU1, aHw.wall aSU1.wallTimeline), (sharedView aHw aSU2, aHw.wall aSU2.wallTimeline), (sharedView aHw aSU3, aHw.wall aSU3.wallTimeline), (sharedView aHw aSU4, aHw.wall aSU4.wallTimeline), (sharedView aHw aSU5, aHw.wall aSU5.wallTimeline), (sharedView aHw aSU6, aHw.wall aSU6.wallTimeline), (sharedView aHw aSU7, aHw.wall aSU7.wallTimeline)] = [(fun _ => none, 1)]
  rw [changesOf_const_head _ _ (fun x hx => by fin_cases hx <;> rfl)]
  rfl

/-- The same in the zeroed run. -/
theorem aSharedSeenZ : sharedSeen aHw aTrZ = [(fun _ => none, 1)] := by
  unfold sharedSeen
  show changesOf [(sharedView aHw aZU1, aHw.wall aZU1.wallTimeline), (sharedView aHw aZU2, aHw.wall aZU2.wallTimeline), (sharedView aHw aZU3, aHw.wall aZU3.wallTimeline), (sharedView aHw aZU4, aHw.wall aZU4.wallTimeline), (sharedView aHw aZU5, aHw.wall aZU5.wallTimeline), (sharedView aHw aZU6, aHw.wall aZU6.wallTimeline), (sharedView aHw aZU7, aHw.wall aZU7.wallTimeline), (sharedView aHw aZU8, aHw.wall aZU8.wallTimeline), (sharedView aHw aZU9, aHw.wall aZU9.wallTimeline), (sharedView aHw aZU10, aHw.wall aZU10.wallTimeline)] = [(fun _ => none, 1)]
  rw [changesOf_const_head _ _ (fun x hx => by fin_cases hx <;> rfl)]
  rfl

/-- The observer time of `aHw` at level `0` is the wall time. -/
theorem obsTimeA_aHw (u : CSys) : obsTimeA aDecl aHw 0 u = aHw.wall u.wallTimeline :=
  rfl

/-- The change list of the secret run: context `0` can act at every prefix, from time `0`. -/
theorem aEnabledChangesS :
    enabledChanges aCode aDecl aHw aU0 0 aTrS = [((fun c => c = 0), 0)] := by
  have hmem : ∀ j, j ≤ 7 →
      ((fun c => Enabled aCode aDecl aHw (lastState aU0 (aTrS.take j)) c),
        aHw.wall (lastState aU0 (aTrS.take j)).wallTimeline).1 = (fun c => c = 0) := by
    intro j hj
    funext c
    show Enabled aCode aDecl aHw (lastState aU0 (aTrS.take j)) c = (c = 0)
    rw [lastState_aTrS j hj]
    exact propext (enabled_aSState j hj c)
  unfold enabledChanges enabledSeen
  simp only [obsTimeA_aHw]
  show changesOf ((List.range (7 + 1)).map
      fun j => ((fun c => Enabled aCode aDecl aHw (lastState aU0 (aTrS.take j)) c),
        aHw.wall (lastState aU0 (aTrS.take j)).wallTimeline)) = [((fun c => c = 0), 0)]
  rw [changesOf_map_range_const_le _ hmem]
  rfl

/-- The same change list for the zeroed run, however many more steps it takes. -/
theorem aEnabledChangesZ :
    enabledChanges aCode aDecl aHw aU0 0 aTrZ = [((fun c => c = 0), 0)] := by
  have hmem : ∀ j, j ≤ 10 →
      ((fun c => Enabled aCode aDecl aHw (lastState aU0 (aTrZ.take j)) c),
        aHw.wall (lastState aU0 (aTrZ.take j)).wallTimeline).1 = (fun c => c = 0) := by
    intro j hj
    funext c
    show Enabled aCode aDecl aHw (lastState aU0 (aTrZ.take j)) c = (c = 0)
    rw [lastState_aTrZ j hj]
    exact propext (enabled_aZState j hj c)
  unfold enabledChanges enabledSeen
  simp only [obsTimeA_aHw]
  show changesOf ((List.range (10 + 1)).map
      fun j => ((fun c => Enabled aCode aDecl aHw (lastState aU0 (aTrZ.take j)) c),
        aHw.wall (lastState aU0 (aTrZ.take j)).wallTimeline)) = [((fun c => c = 0), 0)]
  rw [changesOf_map_range_const_le _ hmem]
  rfl

/-- The per-step enabledness lists differ: the zeroed run has more prefixes. -/
theorem aNotEnabledSeen :
    ¬ enabledSeen aCode aDecl aHw aU0 0 aTrZ = enabledSeen aCode aDecl aHw aU0 0 aTrS := by
  intro h
  have hlen := congrArg List.length h
  change (11 : Nat) = 8 at hlen
  omega

/-- The premises of the matching clause of `CodeModel.SecureA` hold of the secret run with its zeroed
    match, in the change-list form: same timed inputs, transient starts, timed observations, shared
    timing cells and changes of enabled contexts, with different lengths and different per-step
    enabledness lists. -/
theorem secureA_secretSteps_erfuellbar :
    ∃ tr tr', Trace (CStep aCode aDecl aHw) aU0 tr ∧ Trace (CStep aCode aDecl aHw) aU0 tr' ∧
      (aReadOf tr').SecretsZero aDecl.outside aDecl.clearance 0 ∧
      (aReadOf tr').lowInputs aDecl.outside aDecl.clearance aHw.wall aHw.isolated 0 =
        (aReadOf tr).lowInputs aDecl.outside aDecl.clearance aHw.wall aHw.isolated 0 ∧
      noiseOf tr' = noiseOf tr ∧
      (aReadOf tr').lowOutputs aHw aDecl.outside aHw.confined aDecl.clearance aDecl.release aDecl.channelLevel aDecl.level
          aHw.isolated 0 =
        (aReadOf tr).lowOutputs aHw aDecl.outside aHw.confined aDecl.clearance aDecl.release aDecl.channelLevel aDecl.level
          aHw.isolated 0 ∧
      sharedSeen aHw tr' = sharedSeen aHw tr ∧
      enabledChanges aCode aDecl aHw aU0 0 tr' = enabledChanges aCode aDecl aHw aU0 0 tr ∧
      ¬ enabledSeen aCode aDecl aHw aU0 0 tr' = enabledSeen aCode aDecl aHw aU0 0 tr ∧
      tr'.length ≠ tr.length :=
  ⟨aTrS, aTrZ, aTraceS, aTraceZ, aReadZ_secretsZero,
    by rw [aReadZ_lowInputs, aReadS_lowInputs], by rw [aTrZ_noise, aTrS_noise], aRead_lowOutputs_eq,
    by rw [aSharedSeenZ, aSharedSeenS], by rw [aEnabledChangesZ, aEnabledChangesS], aNotEnabledSeen,
    by show (10 : Nat) ≠ 7; omega⟩

end Gabbro.Core.Ref
