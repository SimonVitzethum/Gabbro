module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Kinds.Crew
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Events

/-
  Operations of the image that runs of accepted texts make on S.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- An operation of the kind of `o` occurs in a run of an accepted text on S. -/
def OpSeen (o : S.SOpV) : Prop :=
  ∃ p os hw, ∃ tr : S.STrace, ∃ i, ∃ o' : S.SOpV, stage.accepts p ∧ stage.hwOkS p hw ∧ S.OsOk (stage.scontract p) os ∧
    S.Runs (stage.simage p) os hw tr ∧ tr.op (stage.simage p) i = some o' ∧ o'.ctorIdx = o.ctorIdx

/-- The walk makes an operation of kind `c`. -/
def makes (c : Nat) (ms : List Foot) : Bool := ms.any fun x => x.2.any fun o => o.ctorIdx == c

/-- **An operation the walk of the first thread makes occurs.** -/
theorem Leads.makes {k : KCode} {p : String} (L : Leads k p) (ha : stage.accepts p) {n : Nat} {o : S.SOpV}
    (h : Sees k n (fun _ ms => makes o.ctorIdx ms) true) : OpSeen o := by
  obtain ⟨tr, s, u, m, x, M, H, h1⟩ := L.sees h
  obtain ⟨⟨e, a⟩, h2, h3⟩ := List.any_eq_true.mp h1
  obtain ⟨o', h4, h5⟩ := (Option.any_eq_true ..).mp h3
  obtain ⟨i, h6⟩ := List.getElem?_of_mem h2
  refine ⟨p, _, _, tr, i, o', ha, open_ok ha, host_ok stage _, ⟨⟨s, run_open H.run M.plain⟩, inner_keeps M.inner⟩, ?_,
    beq_iff_eq.mp h5⟩
  rw [M.op, h6]
  exact h4

/-- The lines of `Prog.sayer` without the last. -/
def sayerTree : KCode :=
  .set 0 (.lit 1) <| .set 1 (.bin .eq (.reg 0) (.lit 1)) <| .atom (.assert 1) <| .set 2 (.reg 0) <| .set 3 (.lit 1) <|
  .atom (.send 3 2 1) .done

theorem sayer_leads : Leads sayerTree Prog.sayer.text := lone_leads sayer_ok rfl

/-- The kinds of operations not shown to occur. -/
def opRest : S.SOpV → Bool
  | .alloc .. | .clause .. | .acquire .. | .shared => false
  | _ => true

/-- **Every other kind of operation occurs in a run of an accepted text on S.** -/
theorem ops_occur (o : S.SOpV) (hl : opRest o = false) : OpSeen o := by
  cases o with
  | alloc => exact locker_leads.makes Prog.locker_ok.accepts (n := 18) rfl
  | clause => exact sayer_leads.makes sayer_ok.accepts (n := 28) rfl
  | acquire => exact locker_leads.makes Prog.locker_ok.accepts (n := 26) rfl
  | shared => exact locker_leads.makes Prog.locker_ok.accepts (n := 40) rfl
  | _ => cases hl

end Gabbro.Core.Lang.M0a
