module

public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremMain
public import Core.Trusted.Goal.Legs2

/-
  In the middle of a run of machine A, the control of a context is the one machine B folds from its events so far.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.AB
open Gabbro.Core.Axiomatic (Ev Execution CtrlFold TCtl)

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {dR : Option (Nat × Nat)}

/-- Behind the first steps of a run, a context of the program that has not ended stands in B where it stands in A. -/
theorem mid_control {es tl : List (Option CEv)} {u v : CSys}
    (h1 : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u)
    (h2 : ReachesBy (CStep code decl hw) (codeInit code dom dR) (es ++ tl) v)
    (hg : RunKeeps decl (State.empty dom dR) (emitted CEv.emit (es ++ tl)) hw) (hcoh : hw.dmaCoherent = true)
    {c : Ctx} (ho : decl.outside c = false) (he : u.ref.ended c = false) :
    ∃ t evs, CtrlFold (readX dom dR (fun _ => 0) (emitted CEv.emit (es ++ tl))) code hw c (TCtl.init code c) evs t ∧
      (∀ p ∈ evs, p.1 < (emitted CEv.emit es).length ∧
        (readX dom dR (fun _ => 0) (emitted CEv.emit (es ++ tl))).event p.1 = some p.2 ∧
        ((p.2.ctx = c ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
      (∀ j e, (readX dom dR (fun _ => 0) (emitted CEv.emit (es ++ tl))).event j = some e →
        ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < (emitted CEv.emit es).length →
        (j, e) ∈ evs) ∧
      (u.ctl c).pc = t.pc ∧ (u.ctl c).reg = t.reg ∧ (u.ctl c).lab = t.lab := by
  have hres := not_mem_restore_of_keys hg.cryptoHygienic
  have hR : RunFit decl hw dom dR (emitted CEv.emit (es ++ tl)) :=
    ⟨(reaches_origin h2 (fun _ h => absurd h List.not_mem_nil) hres).2, hg, hcoh⟩
  have happ : emitted CEv.emit (es ++ tl) = emitted CEv.emit es ++ emitted CEv.emit tl := List.flatMap_append
  have h3 := sim_mid (ua := fun _ => 0) (t₀ := TCtl.init code) hR (fun _ => .inr rfl) (emitted CEv.emit tl) _ es u h1
    (fun snap hs => hres snap (by rw [happ]; exact List.mem_append_left _ hs)) 0 (Nat.zero_le _) happ rfl
    (fun c' _ => simInv_init code hw dom _ c' rfl (ctlRel_init _ code c' 0))
    (fun c' _ => ⟨TCtl.init code c', [], CtrlFold.nil, rfl, rfl, fun p hp => absurd hp List.not_mem_nil,
      fun j e _ _ hj => absurd hj (Nat.not_lt_zero _)⟩) (timeInv_init dom _ _ _) c ho
  have hlen : (emitted CEv.emit (es ++ tl)).length - (emitted CEv.emit tl).length = (emitted CEv.emit es).length := by
    rw [happ, List.length_append, Nat.add_sub_cancel]
  rw [hlen] at h3
  rcases h3 with ⟨t, h4, -, h5⟩ | ⟨h4, -⟩
  · obtain ⟨evs, h6, h7, h8⟩ := upto_ctrlFold (hR.wf (ua := fun _ => 0)).domain h4
    exact ⟨t, evs, h6, h7, h8, h5.pc, h5.reg, h5.lab⟩
  · rw [he] at h4
    cases h4

end Gabbro.Core.Lang.M0a
