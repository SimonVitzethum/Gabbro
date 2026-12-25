module

public import Core.Lang.M0a.Proofs.A.Legs
public import Core.Lang.M0a.Proofs.B.Lock.Under
public import Core.Lang.M0a.Proofs.Crew.Alive

/-
  A program of several contexts on machine B: beside each of its executions stands a run of A in which each context does
  the same, and the place of each lock shows what was last left in it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {x : Execution}
  {ua : Nat → Nat} {l w u₀ j : Nat}

section

variable (hG : G.Ok code decl hw ρ t W) (h0 : G.Alive code decl hw (fun _ => []) (codeInit code G.dom none))

include hG h0

/-- Every run of the program on A is one of the stage. -/
theorem Rig.Ok.mildly {es : List (Option CEv)} {v : CSys} (hr : ReachesBy (CStep code decl hw)
    (codeInit code G.dom none)
    es v) : Mildly decl.outside G.links G.questions (State.empty G.dom none) (emitted CEv.emit es) :=
  ⟨h0.tidy, (Rig.Alive.run hG hr h0).2.2.1⟩

theorem Rig.Ok.safeOnA : SafeOnA code decl hw G.dom := fun es u hr _ =>
  ⟨(hG.mildly h0 hr).all fun _ _ => Mild.safe, (hG.mildly h0 hr).all fun _ _ _ => Mild.confined⟩

theorem Rig.Ok.noRaceOnA : NoRaceOnA code decl hw G.dom := fun _ _ hr _ =>
  ((hG.mildly h0 hr).raceFree (fun _ => rfl) fun _ => rfl).1

/-- On B the place of a lock lies under its lock, up to any access of it: whoever reads or writes it holds the lock, and
    so did whoever changed it before. -/
theorem Rig.Ok.lockedWord (hx : ExecutionOfFrom code hw decl.outside decl.device decl.clearance G.dom (TCtl.init code)
    (fun _ => 0) ua x) (hd : x.durRegion = none) (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded)
    (ha : x.Alone decl.outside) (hm : x.Heeds decl) (hp : Pages decl hw) (hpl : Placed x l w u₀ j) {h : Handle}
    {e : Ref.Event} {a : Option Nat} {d : Nat} (hj : x.event j = some (.access h e a d)) (hl : e.loc = w) :
    LockedWord x l w u₀ j := by
  have S := hx.several hd hc ha hm hG.calm.zeroes hp (hG.safeOnA h0) (hG.noRaceOnA h0)
  obtain ⟨u, run, ix, L, H⟩ := hx.whole S
  obtain ⟨es, h1, h2, rfl⟩ := H.reached.by_
  exact (hG.mildly h0 h1).lockedWord (fun _ => rfl) H.track S.wf S.plain
    (H.track.orders S.wf S.handoff H.neat S.plain (S.safe es u h1 h2).1 (S.free es u h1 h2)) hd S.own hpl hj hl

/-- On B a lock shows the value last left: a read of its place names one update, which was done under the lock; every
    other update comes before that one or after the read, and the read gives the value the named update left. -/
theorem Rig.Ok.lock_shows (hx : ExecutionOfFrom code hw decl.outside decl.device decl.clearance G.dom (TCtl.init code)
    (fun _ => 0) ua x) (hd : x.durRegion = none) (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded)
    (ha : x.Alone decl.outside) (hm : x.Heeds decl) (hp : Pages decl hw) (hpl : Placed x l w u₀ j) {h : Handle}
    {e : Ref.Event} {a : Option Nat} {d : Nat} (hj : x.event j = some (.access h e a d)) (hl : e.loc = w)
    (hk : e.kind = .read) :
    UnderLock x l j ∧ ∃ m, e.rf = some m ∧ x.Updates m w ∧ UnderLock x l m ∧ Hb x m j ∧ LeavesB x m w e.value ∧
      ∀ u, x.Updates u w → u = m ∨ Hb x u m ∨ Hb x j u := by
  have K := hG.lockedWord h0 hx hd hc ha hm hp hpl hj hl
  have S := hx.several hd hc ha hm hG.calm.zeroes hp (hG.safeOnA h0) (hG.noRaceOnA h0)
  exact ⟨K.reads, K.shows S.wf S.rt hj hl hk (S.plain _ _ hj).2.2.2.1 fun ⟨k, hk, _⟩ => by
    rcases hk with hk | hk <;> exact (S.plain _ _ hk).elim⟩

end

end Gabbro.Core.Lang.M0a
