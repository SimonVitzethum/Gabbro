module

public import Core.Lang.M0a.Proofs.Image.Compare.Twin

/-
  An instruction of the image on twins. The twin runs it as well; a store goes to its memory in the next step.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {k : KCode} {img : S.SImage} {os : S.Os} {hw hw' : S.SHw} {s s' s₁ : S.SState} {t t' t₁ : S.Thread} {b : Bool}
  {i : S.SInstr} {m₁ : S.Bytes}

/-- What an instruction shows, twins show alike. -/
theorem Twin.instr_record {c : SCode} (h : Twin c s s' t t' b) (ht : tame i = true) (hi : img.code t.rip = some i)
    (hr : readable b (uses i) = true) (hm : Marking (img.ann t.rip))
    (hr' : readable b (markUses (img.ann t.rip)) = true) :
    S.stepRecord img [(s', .exec 0 t.rip)] 0 = S.stepRecord img [(s, .exec 0 t.rip)] 0 := by
  have h1 : S.STrace.op [(s', .exec 0 t.rip)] img 0 = S.STrace.op [(s, .exec 0 t.rip)] img 0 := by
    show ((img.ann t.rip).bind fun o => (s'.threads 0).map fun t => o.read t) =
      (img.ann t.rip).bind fun o => (s.threads 0).map fun t => o.read t
    rw [h.first, h.first']
    have h2 := h.op hm hr'
    rw [h.mate.rip] at h2
    cases ha : img.ann t.rip with
    | none => rfl
    | some o => rw [ha] at h2; exact h2
  simp only [S.stepRecord, List.getElem?_cons_zero, h.first, h.first', hi, h1]
  cases i with
  | load d a =>
    have h3 : t'.addr a = t.addr a := by
      rw [S.Thread.addr, S.Thread.addr, h.mate.reads hr (List.mem_singleton.mpr rfl)]
    show some (_, t'.addr a, _, S.read64 (t'.view s'.mem) (t'.addr a), _) = _
    rw [h3, h.view']
  | xchg | cmpxchg => cases ht
  | _ => rfl

/-- An instruction on twins. -/
theorem Twin.instr (H : Host (treeImg k) img os hw) (hc : ∀ a i, img.code a = some i → tame i = true)
    (ha : ∀ a, Marking (img.ann a)) (h : Twin k.fullImage s s' t t' b) (hd : t.done = false) (hw₁ : t.blocked = false)
    (hi : img.code t.rip = some i) (hen : i.encodable = true) (he : S.Exec hw s.starts s.mem t i t₁ m₁)
    (h1 : s₁.threads = fun j => if j = 0 then some t₁ else s.threads j) (h2 : s₁.mem = m₁) (h3 : s₁.starts = s.starts)
    (h4 : s₁.mapped = s.mapped) (h5 : s₁.offer = s.offer) (h6 : s₁.hist = s.hist) (h7 : s₁.stopping = s.stopping) :
    ∃ tr' s₁' t₁ t₁' b₁, Twin k.fullImage s₁ s₁' t₁ t₁' b₁ ∧ Follows img os hw' s' tr' s₁' [(s, .exec 0 t.rip)] := by
  have ht := hc _ _ hi
  obtain ⟨m, hm, ham, hr, hr', hn⟩ := at_code H hi h.scans
  obtain ⟨t₁', he', hmate, hgo, hv, hb⟩ := h.mate.exec (hw' := hw') h.buf H.told ht hr he m
  rw [← h.mem, ← h.starts] at he'
  have hlen : t₁'.buf.length ≤ 1 := by
    rcases hb with ⟨_, hb⟩ | ⟨_, _, _, _, hb⟩ <;> rw [hb]
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  obtain ⟨u, step, u1, u2, u3, u4, u5, u6, u7, u8⟩ : ∃ u, S.SStep img.code os hw' s' (.exec 0 t'.rip) u ∧
      u.threads = (fun j => if j = 0 then some t₁' else s'.threads j) ∧ u.mem = s'.mem ∧ u.starts = s'.starts ∧
      u.mapped = s'.mapped ∧ u.offer = s'.offer ∧ u.hist = s'.hist ∧ u.stopping = s'.stopping ∧
      u.flushing = s'.flushing := ⟨_,
    S.SStep.exec (code := img.code) (os := os) (hw := hw') h.first' (h.mate.done.trans hd)
    (h.mate.blocked.trans hw₁) (by rw [h.mate.rip]; exact hi) hen he'
    (fun n _ => Nat.le_trans hlen (Nat.succ_le_succ (Nat.zero_le n)))
    (fun _ a => by rw [h.flushing]; exact List.not_mem_nil)
    (fun o r hx => by rcases hx with rfl | rfl <;> cases ht) h.free',
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [h.mate.rip] at step
  have small' := exec_small h.small' ht he'
  have small₁ := exec_small h.small ht he
  have scans := scan_next hm hn hgo
  have acts := h.acts (h.instr_record ht hi hr (ha _) (by rw [ham]; exact hr'))
  have only' := u1.trans (only_set h.only' t₁')
  rcases hb with ⟨hs, hb⟩ | ⟨o, g, p, rfl, hb⟩
  · refine ⟨_, u, t₁, t₁', _, ⟨h1.trans (only_set h.only t₁), only', hmate, small₁, small', scans, hb, ?_,
      u3.trans (h.starts.trans h3.symm), u4.trans (h.mapped.trans h4.symm), u5.trans (h.offer.trans h5.symm),
      u6.trans (h.hist.trans h6.symm), h7.trans h.still, u7.trans h.still', u8.trans h.flushing⟩,
      .same step (fun _ r o g h8 h9 => ?_) rfl nofun acts⟩
    · rw [u2, h2, hv, S.Thread.view, hb]
      exact h.mem
    · cases h8
      rw [hi] at h9
      exact hs o g (Option.some.inj h9)
  · obtain ⟨v, drain, v1, v2, v3, v4, v5, v6, v7, v8⟩ : ∃ v, S.SStep img.code os hw' u (.drain 0 p) v ∧
        v.threads = (fun j => if j = 0 then some { t₁' with buf := [] } else u.threads j) ∧ v.mem = p.apply u.mem ∧
        v.starts = u.starts ∧ v.mapped = u.mapped ∧ v.offer = u.offer ∧ v.hist = u.hist ∧
        v.stopping = u.stopping ∧ v.flushing = u.flushing :=
      ⟨_, S.SStep.drain (t := t₁') (congrFun only' 0) hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨_, v, t₁, { t₁' with buf := [] }, _, ⟨h1.trans (only_set h.only t₁), v1.trans (only_set only' _),
      hmate.buffer t₁.buf [], small₁, small', scans, rfl, ?_, (v3.trans u3).trans (h.starts.trans h3.symm),
      (v4.trans u4).trans (h.mapped.trans h4.symm), (v5.trans u5).trans (h.offer.trans h5.symm),
      (v6.trans u6).trans (h.hist.trans h6.symm), h7.trans h.still, (v7.trans u7).trans h.still',
      (v8.trans u8).trans h.flushing⟩, .cons step (.cons drain (.nil _)),
      .two (congrFun only' 0) hb .nil, ?_, ?_, rfl, fun x => ?_⟩
    · rw [v2, u2, h2, hv, S.Thread.view, hb, ← h.mem]
      rfl
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact rfl
      · exact List.mem_singleton.mp hq ▸ rfl
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact nofun
      · exact List.mem_singleton.mp hq ▸ nofun
    · have h8 : [(u, S.SEv.drain 0 p)].filterMap (actBy img x) = [] := rfl
      show List.filterMap _ ([(s', S.SEv.exec 0 t.rip)] ++ [(u, S.SEv.drain 0 p)]) = _
      rw [List.filterMap_append, h8, List.append_nil, List.filterMap_cons, List.filterMap_cons, acts]

end Gabbro.Core.Lang.M0a.OnS
