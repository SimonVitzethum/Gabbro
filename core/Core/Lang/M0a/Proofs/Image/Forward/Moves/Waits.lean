module

public import Core.Lang.M0a.Proofs.Image.Forward.Moves.Machine

/-
  The machine S at a waiting call, moved on purpose: the thread falls asleep, and either the outside makes the call
  ready and the host answers it (`At.woken`), or a signal ends it (`At.broken`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {img : S.SImage} {os : S.Os} {hw : S.SHw} {u v : Mid} {d : Due} {t : S.Thread} {s : S.SState}

/-- The machine with its thread asleep. -/
def slept (s : S.SState) (t : S.Thread) (o : List (Nat × Nat)) : S.SState :=
  ⟨fun j => if j = 0 then some { t with blocked := true } else s.threads j, s.mem, s.durable, s.stale, s.starts,
    s.quot, s.flushing, s.mapped, o, s.hist, s.stopping, s.aliases⟩

theorem slept_only (A : At os u d t s) (o : List (Nat × Nat)) :
    (slept s t o).threads = fun j => if j = 0 then some { t with blocked := true } else none := by
  funext j
  show (if j = 0 then some _ else s.threads j) = _
  rw [A.only]
  by_cases h0 : j = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    exact if_neg h0

theorem slept_zero (o : List (Nat × Nat)) : (slept s t o).threads 0 = some { t with blocked := true } :=
  show (if (0 : Nat) = 0 then some { t with blocked := true } else s.threads 0) = _ from if_pos rfl

/-- The thread falls asleep. -/
theorem At.sleep (H : Host I img os hw) (A : At os u d t s) (hc : I.code t.rip = some (.syscall, none))
    (h0 : t.reg .rax = 0) : Went img os hw s [(s, .wait 0)] (slept s t s.offer) [] [] :=
  (Went.one (img := img) (S.SStep.wait A.zero A.live (by rw [H.code, hc]; rfl) (H.blocks_zero h0) A.awake
    (by rw [A.still]; exact List.not_mem_nil)) ⟨⟨t, A.only, A.entry⟩, rfl⟩).cast rfl (by rw [wait_mark]; rfl)

/-- The sleeping machine as the theorems about the image know it. -/
theorem At.sleeping (H : Host I img os hw) (A : At os u d t s) (hw : I.waits) (o : List (Nat × Nat)) :
    Alive I (fun _ _ _ => True) (Mid.first .done) .no { t with blocked := true } (slept s t o) :=
  ⟨slept_only A o, A.entry, fun _ => hw, A.still, A.small, (A.alive H).kept, fun _ => .here trivial,
    fun h => absurd (A.live.symm.trans h) nofun, fun h => absurd (A.live.symm.trans h) nofun⟩

/-- The outside makes the call ready, and the host gives the answer `r`. -/
theorem At.woken (H : Host I img os hw) (A : At os u d t s) (hc : I.code t.rip = some (.syscall, none))
    (hw' : I.waits) (h0 : t.reg .rax = 0) {r : Nat} (hr : r < 2 ^ 64)
    (ha : os.answer s.hist 0 t.args (t.view s.mem) s.mapped r []) (hR : Ranges os v .no s.mapped) :
    ∃ tr t' s' c e, Went img os hw s tr s' [(0, false, 0, t.reg .rdi, r, [])] [] ∧ At os v .no t' s' ∧
      ptOf t' s' = (ptOf t s).answer r c e := by
  have ne : ∀ {n : Nat}, 0 ≠ n → t.reg .rax ≠ n := fun h => by rw [h0]; exact h
  have hst : ∀ o, (0 : Nat) ∉ (slept s t o).stopping.map Prod.fst := fun o => by
    show 0 ∉ s.stopping.map Prod.fst
    rw [A.still]; exact List.not_mem_nil
  have hi : img.code t.rip = some .syscall := by rw [H.code, hc]; rfl
  have w1 := A.sleep H hc h0
  have w2 := (Went.one (img := img) (S.SStep.outsideOffer (hw := hw) (slept_zero (t := t) s.offer) A.live hi
    (H.blocks_zero h0) (hst _)) ⟨⟨_, slept_only A _, A.entry⟩, rfl⟩).cast (X' := []) (N' := []) rfl rfl
  obtain ⟨tr₁, w12⟩ : ∃ tr₁, Went img os hw s tr₁ (slept s t ((0, t.reg .rax) :: s.offer)) [] [] := ⟨_, w1.trans w2⟩
  generalize ho : (0, t.reg .rax) :: s.offer = o at w12
  have hm : (0, t.reg .rax) ∈ o := ho ▸ List.mem_cons_self
  obtain ⟨c, hk, hio, hsp, _⟩ := H.keeps
  have hstep : S.SStep img.code os hw (slept s t o) (.call 0 (t.reg .rax) t.args r [])
      (S.callState os hw (slept s t o) 0 { t with blocked := true } r []) := by
    refine S.SStep.call (t := { t with blocked := true }) (slept_zero o) A.live hi (fun h => ?_) (fun h => ?_)
      (fun n _ => by rw [show ({ t with blocked := true } : S.Thread).buf = [] from A.buf]; exact Nat.zero_le _)
      (fun _ => ⟨rfl, hm⟩) hr nofun (by rw [show ({ t with blocked := true } : S.Thread).reg .rax = 0 from h0]
                                        exact ha) (hst _) fun j h => ?_
    · have h := ((hk.stops _ _ _).mp h).1
      rw [hio] at h
      exact absurd ((decide_eq_true_iff (p := t.reg .rax = 8)).mp h) (ne nofun)
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      exact absurd ((hk.spawns _ _ _ x.1 x.2 hx).1.trans hsp) (ne nofun)
    · replace h : os.awaits (t.reg .rax) t.args = some j := h
      rw [hk.awaitsAgree, hio] at h
      rw [show S.genericContract.io.awaits (t.reg .rax) t.args = none from
        if_neg (ne (n := 11) nofun)] at h
      cases h
  have w3 := Went.one (img := img) hstep ⟨⟨_, slept_only A o, A.entry⟩, rfl⟩
  have B := A.sleeping H hw' o
  rw [call_mark H B hc, h0, shown_call H B (n := 0) nofun] at w3
  replace w3 := w3.cast (X' := [(0, false, 0, t.reg .rdi, r, [])]) (N' := [])
    (by show [(0, false, 0, t.reg .rdi, S.word r, [])] = _; rw [word_small hr]) rfl
  obtain ⟨e1, e2, e3, _⟩ := call_state H.toHosted (s := slept s t o) (k := 0) (r := r) (t := { t with blocked := true })
    (ne nofun) (ne nofun)
  obtain ⟨c, e, e5⟩ := call_pt H.toHosted (s := slept s t o) (k := 0) (r := r) (t := { t with blocked := true })
    (ne nofun) (ne nofun) A.small
  obtain ⟨p1, p2⟩ := plain_call H (t := { t with blocked := true }) (r := r) (ne nofun) (ne nofun) (ne nofun)
    (S.Thread.view { t with blocked := true } (slept s t o).mem) (slept s t o).mapped
  rw [p1, p2] at e5
  rw [p2] at e3
  refine ⟨_, OnS.answered os hw { t with blocked := true } r, _, c, e, w12.trans w3,
    ⟨e1.trans (funext fun j => ?_), A.entry, rfl, e2.trans A.still, ?_,
    H.not_exits (ne nofun), ?_, by rw [e3]; exact hR⟩, e5⟩
  · rw [slept_only A o]
    show (if j = 0 then some _ else if j = 0 then some _ else none) = if j = 0 then some _ else none
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]
  · have := congrArg Pt.reg e5
    intro g
    have h := congrFun this g
    show (OnS.answered os hw { t with blocked := true } r).reg g < _
    rw [show (OnS.answered os hw { t with blocked := true } r).reg g = _ from h]
    exact answer_small (p := ptOf t s) A.small r c e g
  · show (if drained os { t with blocked := true } r = true then [] else t.buf ++ S.wordPendings []) = []
    rw [A.buf]
    split <;> rfl

/-- A signal ends the wait. -/
theorem At.broken (H : Host I img os hw) (A : At os u d t s) (hc : I.code t.rip = some (.syscall, none))
    (hw' : I.waits) (h0 : t.reg .rax = 0) (hs : os.signals = true) (hR : Ranges os v .no s.mapped) :
    ∃ tr t' s' c e, Went img os hw s tr s' [] [] ∧ At os v .no t' s' ∧
      ptOf t' s' = (ptOf t s).answer (2 ^ 64 - 4) c e ∧ ∃ x, (x, S.SEv.intr 0) ∈ tr := by
  have hi : img.code t.rip = some .syscall := by rw [H.code, hc]; rfl
  have hst : (0 : Nat) ∉ (slept s t s.offer).stopping.map Prod.fst := by
    show 0 ∉ s.stopping.map Prod.fst
    rw [A.still]; exact List.not_mem_nil
  have w2 := Went.one (img := img) (S.SStep.intr (hw := hw) (slept_zero (t := t) s.offer) A.live rfl hi
    (H.blocks_zero h0) hs hst) ⟨⟨_, slept_only A _, A.entry⟩, rfl⟩
  rw [intr_mark H (A.sleeping H hw' _) hc] at w2
  refine ⟨_, { (((t.set .rax (S.wordMod - 4)).set .rcx (hw.retAddr (t.rip + 1))).set .r11
    (hw.rflags t.flags)).next with blocked := false }, _, hw.retAddr (t.rip + 1), hw.rflags t.flags,
    (A.sleep H hc h0).trans w2, ⟨funext fun j => ?_, A.entry, rfl, A.still, ?_, A.live, A.buf, hR⟩, rfl,
    _, List.mem_append_right _ List.mem_cons_self⟩
  · dsimp only
    rw [slept_only A]
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
      rfl
    · rw [if_neg h0, if_neg h0]; exact if_neg h0
  · exact answer_small (p := ptOf t s) A.small (2 ^ 64 - 4) (hw.retAddr (t.rip + 1)) (hw.rflags t.flags)

end Gabbro.Core.Lang.M0a.OnS.Forward
