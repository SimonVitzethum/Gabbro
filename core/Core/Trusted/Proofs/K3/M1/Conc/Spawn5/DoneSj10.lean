module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj9

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  The finished-thread appendages consumed by the transfer at `p_spawnjoin`
  (assignment K3-W6 r5): context `0` by the mode and owed cases, context `1`
  by its stop.
-/

/-- Appending to a finished thread of context `1` at `p_spawnjoin`. -/
theorem sj1_thread_done_append {C : Code} (hF : SjInstrTableF C) {hw : Hw}
    {L : List Ev} {dom0 : Ctx → Nat} (hdom1 : dom0 1 = 0)
    {dur : Option (Nat × Nat)} {qlab : Nat → Nat}
    (hL : ∀ e ∈ L, SjBEventForm qlab e) (mode : Bool) {t : TCtl}
    (ht : SjBInv1 t) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧ (∀ e ∈ tail, SjTailForm e) ∧
      (mode = true → ∃ (k : Nat) (e : Ev) shp, tail[k]? = some e ∧ e = .endCtx 1 shp) ∧
      (mode = false → ∃ e0, tail = [e0] ∧ e0.ctx = 1 ∧
        (e0.acts = true ∨ ∃ cell w, e0 = .touch 1 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (L ++ tail) dom0 dur) C hw 1 tu
        (idxList L.length tail) := by
  by_cases hm : mode = true
  · obtain ⟨tickEv, touchEv, hth, htick, htouch⟩ :=
      sj1_thread_append_stop (hw := hw) (dur := dur) hF hdom1 hL ht
    refine ⟨t, [.endCtx 1 shp, tickEv, touchEv], Or.inl rfl, ?_, ?_, ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [htick]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hw.timingCell 0, hw.touch (cellFold (hw.timingCell 0) L) .stop
            (t.touchOf t .stop), rfl⟩))))))
    · intro _
      exact ⟨0, _, rfl, rfl⟩
    · intro hf
      rw [hm] at hf
      cases hf
    · intro e he hcr
      subst hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rw [htick, htouch] at he
      simp only [reduceCtorEq, or_false] at he
  · have hmfalse : mode = false := by
      cases hsm : mode with
      | false => rfl
      | true => exact absurd hsm hm
    have hth := sj1_thread_append_stop1 (hw := hw) (dur := dur) hF hdom1 hL ht
    refine ⟨t, [.endCtx 1 shp], Or.inl rfl, ?_, ?_, ?_, ?_, hth⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · intro htrue
      rw [hmfalse] at htrue
      cases htrue
    · intro _
      exact ⟨_, rfl, rfl, Or.inl rfl⟩
    · intro e he hcr
      subst hcr
      simp only [List.mem_singleton, reduceCtorEq] at he

/-- Appending to a finished thread of context `0` at `p_spawnjoin`. -/
theorem sj_thread_done_append {C : Code} (hF : SjInstrTableF C) {hw : Hw}
    {y : Execution} {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0)
    {dur : Option (Nat × Nat)} {qlab : Nat → Nat}
    (hL : ∀ e ∈ evList y, SjBEventForm qlab e) (mode : Bool) {t : TCtl}
    (ht : SjBInv0 t) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧ (∀ e ∈ tail, SjTailForm e) ∧
      (mode = true → ∃ (k : Nat) (e : Ev), tail[k]? = some e ∧
        e = .send 0 ⟨1, 0, 1⟩ 0 false none) ∧
      (mode = false → ∃ e0, tail = [e0] ∧ e0.ctx = 0 ∧
        (e0.acts = true ∨ ∃ cell w, e0 = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (evList y ++ tail) dom0 dur) C hw 0 tu
        (idxList (evList y).length tail) := by
  have ht' : SjBInv0 t := ht
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  by_cases hm : mode = true
  · rcases howed with ⟨hown, hpcs⟩ | ⟨p, hown, htk, hcombos⟩ | ⟨p, hown, htk, hcombos⟩
    · obtain ⟨tail, hforms, hsync, hnoc, hth⟩ :=
        sj_done_append_none_true hF hdom0 hL ht' hown hpcs
      refine ⟨t, tail, Or.inl rfl, hforms, fun _ => hsync, ?_, hnoc, hth⟩
      intro hf
      rw [hm] at hf
      cases hf
    · obtain ⟨tu, tail, hrel, hforms, hsync, hnoc, hth⟩ :=
        sj_done_append_tick_true hF hdom0 hL ht' hown htk hcombos
      refine ⟨tu, tail, hrel, hforms, fun _ => hsync, ?_, hnoc, hth⟩
      intro hf
      rw [hm] at hf
      cases hf
    · obtain ⟨tu, tail, hrel, hforms, hsync, hnoc, hth⟩ :=
        sj_done_append_touch_true hF hdom0 hL ht' hown htk hcombos
      refine ⟨tu, tail, hrel, hforms, fun _ => hsync, ?_, hnoc, hth⟩
      intro hf
      rw [hm] at hf
      cases hf
  · have hmfalse : mode = false := by
      cases hsm : mode with
      | false => rfl
      | true => exact absurd hsm hm
    obtain ⟨tu, tail, hrel, hforms, hmodeF, hnoc, hth⟩ :=
      sj_done_append_false hF hdom0 hL ht'
    refine ⟨tu, tail, hrel, hforms, ?_, fun _ => hmodeF, hnoc, hth⟩
    intro htrue
    rw [hmfalse] at htrue
    cases htrue

end Gabbro.Core.Goal.M1.Spawn5
