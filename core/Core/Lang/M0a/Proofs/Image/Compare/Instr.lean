module

public import Core.Lang.M0a.Proofs.Image.Compare.Twin

/-
  An instruction of the image on twins. The twin runs it as well; a store goes to its memory in the next step.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (bufOf bufOf_some bufOf_upd)

variable {Fit : Nat → Know → Prop} {img : S.SImage} {os : S.Os} {hw hw' : S.SHw} {s s' s₁ : S.SState} {K : Know}
  {t t' t₁ : S.Thread} {i : S.SInstr} {m₁ : S.Bytes} {k : Nat}

/-- A word at a multiple of eight crosses no line. -/
theorem mod_line {a : Nat} (h : a % 8 = 0) : a % 64 ≤ 56 := by
  have h1 : 8 * (a % 64 / 8) = a % 64 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ((Nat.mod_mod_of_dvd a ⟨8, rfl⟩).trans h))
  rw [← h1]
  exact Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ
    (Nat.div_lt_of_lt_mul (n := 8) (k := 8) (Nat.mod_lt a (Nat.succ_pos 63))))

/-- What an instruction shows, twins show alike. -/
theorem Twins.instr_record (hk : s.threads k = some t) (hk' : s'.threads k = some t') (P : Pair Fit K t t')
    (hi : img.code t.rip = some i) (hm : ∀ g ∈ markUses (img.ann t.rip), K.reg g = true)
    (ha : ∀ o, operandOf i = some o → t'.addr o = t.addr o)
    (hr : ∀ o, operandOf i = some o → S.read64 s'.mem (t.addr o) = S.read64 (t.view s.mem) (t.addr o))
    (hb : ∀ l o r, i = .locked l o r → t.buf = []) :
    S.stepRecord img [(s', .exec k t.rip)] 0 = S.stepRecord img [(s, .exec k t.rip)] 0 := by
  have h1 : S.STrace.op [(s', .exec k t.rip)] img 0 = S.STrace.op [(s, .exec k t.rip)] img 0 := by
    show ((img.ann t.rip).bind fun o => (s'.threads k).map fun t => o.read t) =
      (img.ann t.rip).bind fun o => (s.threads k).map fun t => o.read t
    rw [hk, hk']
    have h2 := P.op hm
    rw [P.mate.rip] at h2
    cases ha : img.ann t.rip with
    | none => rfl
    | some o => rw [ha] at h2; exact h2
  have hv : t'.view s'.mem = s'.mem := by rw [S.Thread.view, P.buf]; rfl
  simp only [S.stepRecord, List.getElem?_cons_zero, hk, hk', hi, h1]
  cases i with
  | load d a =>
    show some (_, t'.addr a, _, S.read64 (t'.view s'.mem) (t'.addr a), _) = _
    rw [ha a rfl, hv, hr a rfl]
  | locked l a g =>
    show some (_, t'.addr a, _, S.read64 s'.mem (t'.addr a), _) = _
    rw [ha a rfl, hr a rfl, S.Thread.view, hb l a g rfl]
    rfl
  | _ => rfl

/-- An instruction on twins. -/
theorem Twins.instr (F : Knows img Fit) (hf : hw.freeTold = fun _ _ => false) (h : Twins Fit s s')
    (S₀ : Suits img os Fit s (.exec k t.rip)) (hk : s.threads k = some t) (hd : t.done = false)
    (hw₁ : t.blocked = false) (hi : img.code t.rip = some i) (hen : i.encodable = true)
    (he : S.Exec hw s.starts s.mem t i t₁ m₁)
    (h1 : s₁.threads = fun j => if j = k then some t₁ else s.threads j) (h2 : s₁.mem = m₁)
    (h3 : ∀ {s'}, Level s s' → Level s₁ s') :
    ∃ tr' s₁', Twins Fit s₁ s₁' ∧ Follows img os hw' s' tr' s₁' [(s, .exec k t.rip)] := by
  obtain ⟨t', K, hk', P⟩ := h.at hk
  have H := F.has P.fit hi
  have shows : ∀ o, operandOf i = some o → ∀ x, t.addr o ≤ x → x < t.addr o + 8 → s'.mem x = t.view s.mem x :=
    fun o ho x h4 h5 => by
      refine (h.reads.own (k := k) fun j hj p hp => S₀.apart rfl hk hi ho j hj p hp x h4 h5).trans ?_
      rw [bufOf_some hk]
      rfl
  have addr : ∀ o, operandOf i = some o → t'.addr o = t.addr o := fun o ho => by
    rw [S.Thread.addr, S.Thread.addr, P.mate.regs o.base (H.uses _ ?_)]
    cases i <;> cases ho <;> exact .head _
  obtain ⟨t₁', m₁', he', hmate, hgo, did⟩ := P.mate.exec (hw' := hw') P.buf hf H he shows
  rw [← h.level.starts] at he'
  have hlen : t₁'.buf.length ≤ 1 := by
    cases did with
    | calm _ _ hb => rw [hb]; exact Nat.zero_le _
    | store _ _ _ _ _ _ hb => rw [hb]; exact Nat.le_refl _
    | write _ _ _ _ _ _ _ hb => rw [hb]; exact Nat.zero_le _
  have locked : ∀ l o r, i = .locked l o r → t.buf = [] := fun l o r h4 => by
    subst h4
    cases he with
    | locked _ _ _ _ h5 => exact h5
  obtain ⟨u, step, u1, u2, u3⟩ : ∃ u, S.SStep img.code os hw' s' (.exec k t'.rip) u ∧
      u.threads = (fun j => if j = k then some t₁' else s'.threads j) ∧ u.mem = m₁' ∧ Level s u := ⟨_,
    S.SStep.exec (code := img.code) (os := os) (hw := hw') hk' (P.mate.done.trans hd)
    (P.mate.blocked.trans hw₁) (by rw [P.mate.rip]; exact hi) hen he'
    (fun n _ => Nat.le_trans hlen (Nat.succ_le_succ (Nat.zero_le n)))
    (fun _ a => by rw [h.level.flushing]; exact List.not_mem_nil)
    (fun l o r hx => .inr (by
      subst hx
      rw [addr o rfl]
      exact mod_line (S₀.even rfl hk hi))) h.awake,
    rfl, rfl, ⟨h.level.starts, h.level.mapped, h.level.offer, h.level.hist, h.level.still, h.level.still',
      h.level.flushing⟩⟩
  rw [P.mate.rip] at step
  have acts := h.acts (Twins.instr_record hk hk' P hi H.mark addr
    (fun o ho => S.read64_congr (shows o ho)) locked)
  have fit := F.next P.fit hi hgo
  cases did with
  | calm hs hb hb' hm =>
    refine ⟨_, u, ⟨h.slots h1 u1 ⟨hmate, fit, hb'⟩, ?_, h3 u3⟩, .same step (fun _ r o g h8 h9 => ?_) (.inr trivial)
      nofun acts⟩
    · rw [u2, h2, hm]
      exact h.reads.same (bufOf_kept hk h1 hb)
    · cases h8
      rw [hi] at h9
      exact hs o g (Option.some.inj h9)
  | write l o g v hl hb₀ hb hb' hm =>
    refine ⟨_, u, ⟨h.slots h1 u1 ⟨hmate, fit, hb'⟩, ?_, h3 u3⟩, .same step (fun _ r o g h8 h9 => ?_) (.inr trivial)
      nofun acts⟩
    · rw [u2, h2, hm]
      refine (h.reads.write v fun j p hp x h4 h5 => ?_).same (bufOf_kept hk h1 (hb.trans hb₀.symm))
      by_cases hj : j = k
      · rw [hj, bufOf_some hk, hb₀] at hp
        cases hp
      · exact S₀.apart rfl hk hi (by rw [hl]; rfl) j hj p hp x h4 h5
    · cases h8
      rw [hi, hl] at h9
      cases h9
  | store o g p hl hp hb hb' hm =>
    obtain ⟨v, drain, v1, v2, v3⟩ : ∃ v, S.SStep img.code os hw' u (.drain k p) v ∧
        v.threads = (fun j => if j = k then some { t₁' with buf := [] } else u.threads j) ∧ v.mem = p.apply u.mem ∧
        Level s v :=
      ⟨_, S.SStep.drain (t := t₁') (by rw [u1]; exact if_pos rfl) hb', rfl, rfl, ⟨u3.starts, u3.mapped, u3.offer,
        u3.hist, u3.still, u3.still', u3.flushing⟩⟩
    have hv : v.threads = fun j => if j = k then some { t₁' with buf := [] } else s'.threads j := by
      rw [v1, u1]
      funext j
      dsimp only
      split <;> rfl
    refine ⟨_, v, ⟨h.slots h1 hv ⟨hmate.buffer t₁.buf [], fit, rfl⟩, ?_, h3 v3⟩, .cons step (.cons drain (.nil _)),
      .two (by rw [u1]; exact if_pos rfl) hb' .nil, ?_, ?_, rfl, fun x => ?_⟩
    · rw [v2, u2, h2, hm]
      refine h.reads.store (k := k) (fun j hj q hq x h4 h5 => ?_) ?_ fun j hj => bufOf_upd_ne h1 hj
      · subst hp
        have h6 : (S.bytesOf (t.reg g)).length = 8 := by rw [S.bytesOf, List.length_map, List.length_range]
        exact S₀.apart rfl hk hi (by rw [hl]; rfl) j hj q hq x h4.1 (Nat.lt_of_lt_of_eq h4.2 (congrArg (_ + ·) h6)) h5
      · rw [bufOf_upd h1, bufOf_some hk, hb]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inr trivial
      · exact List.mem_singleton.mp hq ▸ .inr trivial
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact nofun
      · exact List.mem_singleton.mp hq ▸ nofun
    · have h8 : [(u, S.SEv.drain k p)].filterMap (actBy img x) = [] := rfl
      show List.filterMap _ ([(s', S.SEv.exec k t.rip)] ++ [(u, S.SEv.drain k p)]) = _
      rw [List.filterMap_append, h8, List.append_nil, List.filterMap_cons, List.filterMap_cons, acts]

end Gabbro.Core.Lang.M0a.OnS
