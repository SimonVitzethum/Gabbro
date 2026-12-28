module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Control

/-
  An instruction does the same from two controls an observer cannot tell apart, in two states it cannot tell apart, but
  for what it computes from a secret and what it sends on a channel above the observer (`Exec.beside`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {hw : Hw} {s s' : State} {c : Ctx} {l l' m : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
  {r : Option Step} {decl : Decl} {L : Bound} {ℓ : Nat}

/-- The instruction runs beside. -/
def RunsBeside (hw : Hw) (decl : Decl) (ℓ : Nat) (s' : State) (c : Ctx) (L : Bound) (l m : Ctl) (d : Nat)
    (tl : List (Ctx × Nat)) (i : Instr) (r : Option Step) (l' : Ctl) : Prop :=
  ∃ r' m', Exec hw s' c m d tl i r' m' ∧ r'.map (Step.hide decl.channelLevel ℓ) = r.map
      (Step.hide decl.channelLevel ℓ) ∧
    l'.Beside ℓ (L.after decl i) m'

theorem Bound.wrote_nil (L : Bound) : L.wrote [] = L := by
  unfold Bound.wrote
  simp only [List.not_mem_nil, if_false]

theorem Ctl.Beside.gave (h : l.Beside ℓ L m) (k st : Reg) (x : Cap) (b v a : Nat) :
    (((l.withCap k x).withCapLab k b).set st v a).Beside ℓ (L.wrote [st])
        (((m.withCap k x).withCapLab k b).set st v a) := by
  have hq : ∀ (l : Ctl) (q : Reg), q ∉ [st] → (((l.withCap k x).withCapLab k b).set st v a).reg q = l.reg q :=
    fun l q hq => if_neg fun h1 : q = st => hq (h1 ▸ List.mem_cons_self)
  refine h.wrote [st] ?_ (hq l) (hq m) (fun q hq => ?_) rfl rfl
  · rw [h.same]
    rfl
  · cases List.mem_singleton.mp hq
    exact (if_pos rfl).trans (if_pos rfl).symm

theorem Ctl.Beside.gaveCap (h : l.Beside ℓ L m) (k : Reg) (x : Cap) (b : Nat) :
    ((l.withCap k x).withCapLab k b).Beside ℓ (L.wrote []) ((m.withCap k x).withCapLab k b) :=
  h.goto (by rw [h.same]; rfl) rfl rfl rfl rfl

theorem Ctl.Beside.next (h : l.Beside ℓ L m) : l.next.Beside ℓ (L.wrote []) m.next :=
  h.goto (by rw [h.same]; rfl) rfl rfl rfl rfl

/-- An allocation runs beside: its size is no secret. -/
theorem Exec.beside_alloc (h : l.Beside ℓ L m) (hs : s.Beside ℓ s') (ho : L.Opens decl i)
    (hi : (∃ k size lb kd p ly ex, i = .alloc k size lb kd p ly ex) ∨
      (∃ k st size lb kd p ly ex, i = .allocS k st size lb kd p ly ex) ∨ ∃ k st pages lb u, i = .allocP k st pages lb u)
    (he : Exec hw s c l d tl i r l') : RunsBeside hw decl ℓ s' c L l m d tl i r l' := by
  obtain ⟨hs, -, -⟩ := hs
  generalize s'.received = R at hs
  generalize s'.prompted = P at hs
  generalize s'.regOf = O at hs
  subst hs
  have hm := h.same
  cases he with
  | alloc k size lb kd p ly ex base h1 h2 h3 h4 h5 h6 h7 =>
    have X := @Exec.alloc hw { s with received := R, prompted := P, regOf := O } c m d tl k size lb kd p ly ex base
    have e := h.pub (ho size List.mem_cons_self)
    rw [e, show m.lab = l.lab by rw [hm], show m.ctlLab = l.ctlLab by rw [hm]; rfl] at X
    exact ⟨_, _, X h1 h2 h3 h4 h5 h6 h7, rfl, (h.gaveCap _ _ _)⟩
  | allocFail k size lb kd p ly ex h1 =>
    have X := @Exec.allocFail hw { s with received := R, prompted := P, regOf := O } c m d tl k size lb kd p ly ex
    have e := h.pub (ho size List.mem_cons_self)
    rw [e, show m.lab = l.lab by rw [hm], show m.ctlLab = l.ctlLab by rw [hm]; rfl] at X
    exact ⟨_, _, X h1, rfl, (h.gaveCap _ _ _)⟩
  | allocFresh k size lb kd p ly ex base ct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have X := @Exec.allocFresh hw { s with received := R, prompted := P, regOf := O } c m d tl k size lb kd p ly ex
        base ct
    have e := h.pub (ho size List.mem_cons_self)
    rw [e, show m.lab = l.lab by rw [hm], show m.ctlLab = l.ctlLab by rw [hm]; rfl] at X
    exact ⟨_, _, X h0 h1 h2 h3 h4 h5 h6 h7 h8 h9, rfl, (h.gaveCap _ _ _)⟩
  | allocS k st size lb kd p ly ex base h1 h2 h3 h4 h5 h6 h7 =>
    have X := @Exec.allocS hw { s with received := R, prompted := P, regOf := O } c m d tl k st size lb kd p ly ex base
    have e := h.pub (ho size List.mem_cons_self)
    rw [e, show m.lab = l.lab by rw [hm], show m.ctlLab = l.ctlLab by rw [hm]; rfl] at X
    exact ⟨_, _, X h1 h2 h3 h4 h5 h6 h7, rfl, (h.gave _ _ _ _ _ _)⟩
  | allocSFail k st size lb kd p ly ex h1 =>
    have X := @Exec.allocSFail hw { s with received := R, prompted := P, regOf := O } c m d tl k st size lb kd p ly ex
    have e := h.pub (ho size List.mem_cons_self)
    rw [e, show m.lab = l.lab by rw [hm], show m.ctlLab = l.ctlLab by rw [hm]; rfl] at X
    exact ⟨_, _, X h1, rfl, (h.gave _ _ _ _ _ _)⟩
  | allocSFresh k st size lb kd p ly ex base ct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have X := @Exec.allocSFresh hw { s with received := R, prompted := P, regOf := O } c m d tl k st size lb kd p ly
        ex base
      ct
    have e := h.pub (ho size List.mem_cons_self)
    rw [e, show m.lab = l.lab by rw [hm], show m.ctlLab = l.ctlLab by rw [hm]; rfl] at X
    exact ⟨_, _, X h0 h1 h2 h3 h4 h5 h6 h7 h8 h9, rfl, (h.gave _ _ _ _ _ _)⟩
  | allocP k st pages lb u base h1 h2 h3 h4 h5 h6 h7 =>
    have X := @Exec.allocP hw { s with received := R, prompted := P, regOf := O } c m d tl k st pages lb u base
    have e := h.pub (ho pages List.mem_cons_self)
    rw [e, show m.lab = l.lab by rw [hm], show m.ctlLab = l.ctlLab by rw [hm]; rfl] at X
    exact ⟨_, _, X h1 h2 h3 h4 h5 h6 h7, rfl, (h.gave _ _ _ _ _ _)⟩
  | allocPFail k st pages lb u =>
    have X := @Exec.allocPFail hw { s with received := R, prompted := P, regOf := O } c m d tl k st pages lb u
    have e := h.pub (ho pages List.mem_cons_self)
    rw [e, show m.lab = l.lab by rw [hm], show m.ctlLab = l.ctlLab by rw [hm]; rfl] at X
    exact ⟨_, _, X, rfl, (h.gave _ _ _ _ _ _)⟩
  | allocPFresh k st pages lb u base ct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have X := @Exec.allocPFresh hw { s with received := R, prompted := P, regOf := O } c m d tl k st pages lb u base ct
    have e := h.pub (ho pages List.mem_cons_self)
    rw [e, show m.lab = l.lab by rw [hm], show m.ctlLab = l.ctlLab by rw [hm]; rfl] at X
    exact ⟨_, _, X h0 h1 h2 h3 h4 h5 h6 h7 h8 h9, rfl, (h.gave _ _ _ _ _ _)⟩
  | _ => rcases hi with ⟨_, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩ <;> cases h1

end Gabbro.Core.Ref
