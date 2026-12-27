module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Runs
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Played
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Explained
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Going

/-
  A program in order that starts contexts is ready to be played by machine S (`Prog.Ok.ready`), on the host that starts
  a thread where the plan says so: its lines say what they may, there is memory for all contexts, and each thread comes
  to its end.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

variable {p : Prog} (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

/-- The host of a plan keeps the contract of the text. -/
theorem planOs_ok (hp : p.Ok) (plan : Nat → Bool) :
    S.OsOk (M.scontract p.text) (planOs (M.scontract p.text) plan) := by
  have hz : osOfText p.text = 0 := by
    have hd := hp.headed
    exact foldl_keep fun d h => by have := hd d h; cases d <;> first | exact this.elim | rfl
  exact osOk_planOs (by rw [CodeModel.scontract, contractOf, hz]; rfl)
      (by rw [CodeModel.scontract, contractOf, hz]; rfl)
    (by rw [CodeModel.scontract, contractOf, hz]; rfl) plan

include hr ho

/-- **A program that starts contexts is ready**, where some start is refused at last. -/
theorem _root_.Gabbro.Core.Lang.M0a.Prog.Ok.ready (hp : p.Ok) (hc : p.code.alone = false) {hw : S.SHw}
    (hh : M.hwOkS p.text hw) {plan : Nat → Bool} (hn : ∃ i, plan i = false) :
    Forward.Ready (p.cast hp) (M.simage p.text) (planOs (M.scontract p.text) plan) hw (p.lockSites hp) plan p.contexts
      p.rig.room (Law p.rig (Decl.ofText p.text)) := by
  have hos := planOs_ok M hp plan
  have hl : (planOs (M.scontract p.text) plan).loaded =
      [(8 * ownWord, pageBytes p.code.room + 8 * workerWords * p.crew.length)] :=
    hos.loads.trans (loaded_crew hp hc M ho)
  obtain ⟨_, hG⟩ := Rig.Ok_erfuellbar hp
  exact {
    going := Prog.Ok.crew_going hp hc M hr ho hos hh
    ok := Prog.Ok.cast hp hc M hr ho hos hh
    still := fun c ⟨m, hm⟩ => by
      obtain ⟨ro, h1, h2, _⟩ := hp.roles c
      exact h1.awake h2 (fun r h3 h4 => by cases h3.symm.trans h4) m hm
    refusing := refusing_planOs hn
    plans := plans_planOs _ _
    mem := fun _ h => h
    size := (Nat.le_add_right _ _).trans (hG.total.trans hp.mapped)
    low := fun q hq => by
      rw [hl] at hq
      cases List.mem_singleton.mp hq
      have h1 := top_low hp
      rw [p.spread_bytes] at h1
      exact h1.trans (Nat.le_of_ble_eq_true rfl)
    once := by
      rw [hl]
      exact List.nodup_singleton _
    begins := fun c => ⟨p.giftsTo c, rfl⟩
    law := fun c R a h => ⟨h.1.1.2, fun g s w ha => by
      subst ha
      exact (Prog.Ok.racked hp).room h.2.2 h.2.1.choose_spec⟩ }

omit ho in
/-- **There is a program that is ready**, with more than one context, on a host that grants its first start. -/
theorem Ready_erfuellbar (ho : M.ownMemory = ownMemory) : ∃ (p : Prog) (hp : p.Ok) (hw : S.SHw) (plan : Nat → Bool),
    1 < p.contexts.length ∧ plan 0 = true ∧ M.hwOkS p.text hw ∧
      (∀ args, ((planOs (M.scontract p.text) plan).spawn [] 3 args).isSome = true) ∧
      Forward.Ready (p.cast hp) (M.simage p.text) (planOs (M.scontract p.text) plan) hw (p.lockSites hp) plan p.contexts
        p.rig.room (Law p.rig (Decl.ofText p.text)) := by
  obtain ⟨p, _, hw, _, _, ⟨hp, hc, _⟩, _, hh, _⟩ := crew_realises_erfuellbar M hr
  refine ⟨p, hp, hw, fun i => i == 0, ?_, rfl, hh, fun args => planOs_spawn args,
    hp.ready M hr ho (hp.crowded_of hc) hh ⟨1, rfl⟩⟩
  rw [Prog.contexts, List.length_cons, List.length_map, List.length_range]
  exact Nat.succ_lt_succ (List.length_pos_iff.mpr hc)

end Gabbro.Core.Lang.M0a.OnS.Script
