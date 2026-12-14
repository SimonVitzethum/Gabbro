module

public import Core.Trusted.Proofs.K3.PG.PrefixB
public import Core.Trusted.Proofs.K3.B.RunsB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Controls related by the state an unticked owed instruction names, and two small facts about
  the events a thread appends first (assignment K3-PG).
-/

/-- Two controls related by at most the state named by an unticked owed instruction. -/
def CtrlRel (t tu : TCtl) : Prop :=
  tu = t ∨ ∃ p p', t.owed = some p ∧ tu.owed = some p' ∧ p.ins = p'.ins ∧
    p.ticked = p'.ticked ∧ p.view = p'.view ∧ p.touch = p'.touch ∧ p.cell = p'.cell ∧
    tu = { t with owed := some p' } ∧ (p.ticked = true → p'.w = p.w)

/-- Related controls with nothing owed in the first are equal. -/
theorem ctrlRel_of_owed_none {t tu : TCtl} (h : t.owed = none) (hr : CtrlRel t tu) :
    tu = t := by
  rcases hr with rfl | ⟨p, -, hp, -, -, -, -, -, -, -⟩
  · rfl
  · rw [h] at hp
    cases hp

/-- Related controls from the starting control are equal to it. -/
theorem ctrlRel_init {tu : TCtl} {code : Code} {c : Ctx}
    (hr : CtrlRel (TCtl.init code c) tu) : tu = TCtl.init code c :=
  ctrlRel_of_owed_none rfl hr

/-- The send event acts. -/
theorem acts_sendEvN_pg : sendEvN.acts = true := rfl

/-- A tick event acts. -/
theorem acts_tick_pg (d : Nat) (rd : Bool) : (Ev.tick 0 d rd).acts = true := rfl

/-- Every event of the event list of an execution of `p0` has the classified form. -/
theorem bform_evList {h : Hw} (hrows : M0.rowsHold p0 h) {y : Execution}
    (hyE : M0.execsB p0 h y) : ∀ e ∈ evList y, BEventForm e := by
  intro e he
  obtain ⟨i, -, hi⟩ := mem_evList hyE.1.1 he
  exact b_class hrows hyE i e hi


end Gabbro.Core.Goal
