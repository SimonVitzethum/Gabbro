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
  {img ua : Nat → Nat} {t0 : Ctx → TCtl} {l w u₀ j : Nat}

section

variable (hG : G.Ok code decl hw ρ t W)

include hG

/-- The first start is one of the rig, whatever the loader leaves in the registers. -/
theorem Rig.Ok.first {c₀ : Ctx → Ctl} (hc : RestartCtlOk code c₀) :
    G.Alive code decl hw (fun _ => []) (Root.first G.dom c₀) := by
  have none : ∀ b x, (Root.first G.dom c₀).ref.cells b = some x → x.state = .freed := fun b x hx => by cases hx
  obtain ⟨h1, h2⟩ := bare_world (decl := decl) (s := (Root.first G.dom c₀).ref) hG.calm.main (fun _ => rfl) rfl
    none (fun _ => rfl) rfl rfl (fun _ => rfl) hw.pageWords
  refine Rig.Alive.start hG h1 (fun c _ => ⟨.of_ctl (by cases c <;> rfl) (h2 c) (hc c) nofun fun _ => bare_place none,
    hc c⟩) rfl (empty_tidy hG.calm.main _) (empty_dom _ _) ⟨fun _ => rfl, fun _ _ => rfl, fun _ => bare_place none _⟩
    (fun _ => rfl) (fun _ _ _ => rfl) rfl

/-- Every start of a run of A is one of the rig. -/
theorem Rig.Ok.rooted {R : Root} (hR : Rooted code decl hw G.dom R) : ∃ see, G.Alive code decl hw see R.sys := by
  obtain ⟨es, h1, -⟩ := hR.by_
  exact (Rig.Alive.run hG h1 (hG.first hR.start)).1

/-- Every run of the program on A is one of the stage. -/
theorem Rig.Ok.mildly {R : Root} (hR : Rooted code decl hw G.dom R) {es : List (Option CEv)} {v : CSys}
    (hr : ReachesBy (CStep code decl hw) R.sys es v) :
    Mildly decl.outside G.links G.questions R.sys.ref (emitted CEv.emit es) := by
  obtain ⟨see, h⟩ := hG.rooted hR
  exact ⟨h.tidy, (Rig.Alive.run hG hr h).2.2.1⟩

theorem Rig.Ok.safeOnA : SafeOnA code decl hw G.dom := fun R hR es u hr _ =>
  ⟨(hG.mildly hR hr).all fun _ _ => Mild.safe, (hG.mildly hR hr).all fun _ _ _ => Mild.confined,
    (hG.mildly hR hr).switches⟩

theorem Rig.Ok.noRaceOnA : NoRaceOnA code decl hw G.dom := fun R hR _ _ hr _ =>
  ((hG.mildly hR hr).raceFree hR.fallow.cells hR.fallow.held).1

/-- On B the place of a lock lies under its lock, up to any access of it: whoever reads or writes it holds the lock, and
    so did whoever changed it before. -/
theorem Rig.Ok.lockedWord (hx : ExecutionOfFrom code hw decl.outside decl.device decl.clearance G.dom t0 img ua x)
    (h0 : ∀ c, RestartTCtlOk code c (t0 c)) (hd : x.durRegion = none)
    (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded)
    (ha : x.Alone decl.outside) (hm : x.Heeds decl) (hp : Pages decl hw) (hpl : Placed x l w u₀ j) {h : Handle}
    {e : Ref.Event} {a : Option Nat} {d : Nat} (hj : x.event j = some (.access h e a d)) (hl : e.loc = w) :
    LockedWord x l w u₀ j := by
  have S := hx.several hd hc ha hm hG.calm.zeroes hG.calm.pool hp hG.safeOnA hG.noRaceOnA
  obtain ⟨_, _, _, _, _, _, H', -⟩ := hx.beside S h0 (Nat.le_refl _)
  obtain ⟨k, R, u, run, ix, L, H, h1, h2⟩ := hx.upTo S h0 hj rfl
  obtain ⟨es, h3, h4, rfl⟩ := H.reached.by_
  obtain ⟨_, _, _, _, _, _, _, _, h5⟩ := hpl.made
  exact (hG.mildly H.root h3).lockedWord H.root.fallow.locks H.track H.up
    (Nat.le_of_not_lt fun h => hpl.up (h2 _ _ h5 rfl h)) (Nat.lt_succ_self j) S.wf S.plain H'.ordered hd S.own hpl hj hl

/-- On B a lock shows the value last left: a read of its place names one update, which was done under the lock; every
    other update comes before that one or after the read, and the read gives the value the named update left. -/
theorem Rig.Ok.lock_shows (hx : ExecutionOfFrom code hw decl.outside decl.device decl.clearance G.dom t0 img ua x)
    (h0 : ∀ c, RestartTCtlOk code c (t0 c)) (hd : x.durRegion = none)
    (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded)
    (ha : x.Alone decl.outside) (hm : x.Heeds decl) (hp : Pages decl hw) (hpl : Placed x l w u₀ j) {h : Handle}
    {e : Ref.Event} {a : Option Nat} {d : Nat} (hj : x.event j = some (.access h e a d)) (hl : e.loc = w)
    (hk : e.kind = .read) :
    UnderLock x l j ∧ ∃ m, e.rf = some m ∧ x.Updates m w ∧ UnderLock x l m ∧ Hb x m j ∧ LeavesB x m w e.value ∧
      ∀ u, x.Updates u w → u = m ∨ Hb x u m ∨ Hb x j u := by
  have K := hG.lockedWord hx h0 hd hc ha hm hp hpl hj hl
  have S := hx.several hd hc ha hm hG.calm.zeroes hG.calm.pool hp hG.safeOnA hG.noRaceOnA
  exact ⟨K.reads, K.shows S.wf S.rt hj hl hk (S.plain _ _ hj).2.2.2.1 hpl.up⟩

end

end Gabbro.Core.Lang.M0a
