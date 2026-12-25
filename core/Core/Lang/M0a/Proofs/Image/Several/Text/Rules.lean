module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Safe

/-
  The rules for the instructions at a lock: entering the queue, looking at the number served, taking the lock, and
  leaving it. And where a text stands in an image (`Holds`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {Γ : Type} {G : Trail Γ}
  {k : Walk Γ} {σ : Sight} {P : Walk Γ → Sight → Prop} {p q : Place}
  {d c : GReg} {o : Mem}
  {v w l a : Nat}

/-- The step that enters the queue: the thread learns its number. -/
theorem Next.enter (h1 : img.code p.at_ = some (.locked .xadd o d)) (h2 : p.addr o = 8 * W.next l) (h3 : p.reg d = 1)
    (h4 : p.stand l = .out) (h5 : img.ann p.at_ = none)
    (h : ∀ v, v < 2 ^ 64 → Into P k { p with
      at_ := p.at_ + 1, reg := put p.reg d v, flags := fun _ => True,
      stand := Function.update p.stand l (.waits v), clean := True }) : Next img os hw W G P k p := fun σ hσ => by
  refine ⟨?_, no_wait h1 nofun hσ.rip⟩
  refine .enter (l := l) (o := o) (d := d) (by rw [hσ.rip]; exact h1) (hσ.addr.trans h2) (by rw [hσ.reg]; exact h3)
    (by rw [hσ.stand]; exact h4) (by rw [hσ.rip]; exact h5) fun v fl hv =>
      .rest (hσ.rests h5 h1 nofun) (h v hv _ ?_)
  refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, ?_, trivial, hσ.own, hσ.val, ?_, id, hσ.alone, hσ.deal⟩
  · show (fun q => if q = d then word v else σ.t.reg q) = _
    rw [hσ.reg]
    rfl
  · show Function.update σ.stand l _ = _
    rw [hσ.stand]

/-- The look at the number the lock serves: either it is the thread's own, or another one. -/
theorem Next.look (h1 : img.code p.at_ = some (.locked .cmpxchg o d)) (h6 : img.ann p.at_ = none)
    (h2 : p.addr o = 8 * W.turn l) (h3 : p.reg .rax = v) (h4 : p.reg d = v) (hv : v < 2 ^ 64)
    (h5 : p.stand l = .waits v)
    (h : Into P k { p with
      at_ := p.at_ + 1, flags := (· = cmpFlags v v), stand := Function.update p.stand l .turn, clean := True })
    (h' : ∀ u, u ≠ v → u < 2 ^ 64 → Into P k { p with
      at_ := p.at_ + 1, reg := put p.reg .rax u, flags := (· = cmpFlags v u), clean := True }) :
    Next img os hw W G P k p := fun σ hσ => by
  refine ⟨?_, no_wait h1 nofun hσ.rip⟩
  refine .look (l := l) (v := v) (o := o) (d := d) (by rw [hσ.rip]; exact h1) (hσ.addr.trans h2)
    (by rw [hσ.reg]; exact h3) (by rw [hσ.reg]; exact h4) hv (by rw [hσ.stand]; exact h5)
    (by rw [hσ.rip]; exact h6)
    (.rest (hσ.rests h6 h1 nofun) (h _ ?_)) fun u hu hlt => .rest (hσ.rests h6 h1 nofun) (h' u hu hlt _ ?_)
  · refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, hσ.reg, rfl, hσ.own, hσ.val, ?_, id, hσ.alone, hσ.deal⟩
    show Function.update σ.stand l _ = _
    rw [hσ.stand]
  · refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, ?_, rfl, hσ.own, hσ.val, hσ.stand, id, hσ.alone, hσ.deal⟩
    show (fun q => if q = .rax then word u else σ.t.reg q) = _
    rw [hσ.reg]
    rfl

/-- The step that takes the lock: the thread owns what the lock keeps, whatever that holds. -/
theorem Next.take (h1 : img.code p.at_ = some (.movRI d v)) (h4 : img.ann p.at_ = some (.acquire l (W.rank l)))
    (h5 : p.stand l = .turn) (h6 : ∀ l', p.stand l' = .holds → W.rank l' < W.rank l)
    (h : ∀ val, (∀ b, p.own b → val b = p.val b) → Passes img G P k p { p with
      at_ := p.at_ + 1, reg := put p.reg d v, own := fun b => W.keeps l b ∨ p.own b, val := val,
      stand := Function.update p.stand l .holds }) : Next img os hw W G P k p := fun σ hσ => by
  refine ⟨?_, no_wait h1 nofun hσ.rip⟩
  refine (.take (l := l) (i := .movRI d v) (by rw [hσ.rip]; exact h1)
    ⟨nofun, nofun, nofun⟩ ⟨nofun, nofun⟩ rfl (by rw [hσ.rip]; exact h4) (by rw [hσ.stand]; exact h5)
    (fun l' h7 => h6 l' (by rw [← hσ.stand]; exact h7)) fun start t' m' val hx hv =>
      h val (fun b hb => (hv b ((hσ.own b).mpr hb)).trans (hσ.val b hb)) _ _ hσ ?_)
  cases hx with
  | movRI =>
    refine ⟨congrArg (· + 1) hσ.rip, rfl, ?_, hσ.flags, fun b => or_congr_right (hσ.own b),
      fun b hb => mask_in (P := fun b => W.keeps l b ∨ σ.own b) (hb.imp_right (hσ.own b).mpr), ?_, hσ.clean,
      hσ.alone, hσ.deal⟩
    · show (fun q => if q = d then word v else σ.t.reg q) = _
      rw [hσ.reg]
      rfl
    · show Function.update σ.stand l _ = _
      rw [hσ.stand]

/-- The step that leaves the lock. -/
theorem Next.leave (h1 : img.code p.at_ = some (.locked .xadd o d)) (h2 : p.addr o = 8 * W.turn l) (h3 : p.reg d = 1)
    (h4 : img.ann p.at_ = some (.release l)) (h5 : p.stand l = .holds) (h0 : ∀ b, W.keeps l b → p.own b)
    (h : ∀ v, v < 2 ^ 64 → Passes img G P k p { p with
      at_ := p.at_ + 1, reg := put p.reg d v, flags := fun _ => True, own := fun b => ¬ W.keeps l b ∧ p.own b,
      stand := Function.update p.stand l .out, clean := True }) : Next img os hw W G P k p := fun σ hσ => by
  refine ⟨?_, no_wait h1 nofun hσ.rip⟩
  refine (.leave (l := l) (o := o) (d := d) (by rw [hσ.rip]; exact h1) (hσ.addr.trans h2)
    (by rw [hσ.reg]; exact h3) (by rw [hσ.rip]; exact h4) (by rw [hσ.stand]; exact h5)
    (fun b hb => (hσ.own b).mpr (h0 b hb)) fun v fl hlt => h v hlt _ _ hσ ?_)
  refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, ?_, trivial, fun b => and_congr_right fun _ => hσ.own b,
    fun b hb => (mask_in (P := fun b => ¬ W.keeps l b ∧ σ.own b) ⟨hb.1, (hσ.own b).mpr hb.2⟩).trans (hσ.val b hb.2),
    ?_, id, hσ.alone, hσ.deal⟩
  · show (fun q => if q = d then word v else σ.t.reg q) = _
    rw [hσ.reg]
    rfl
  · show Function.update σ.stand l _ = _
    rw [hσ.stand]

/-- The words `t` stand in the image from `a` on. -/
def Holds (img : SImage) (a : Nat) (t : List (SInstr × Option SOp)) : Prop :=
  ∀ i e, t[i]? = some e → img.code (a + i) = some e.1 ∧ img.ann (a + i) = e.2

theorem put_small {r : GReg → Nat} {d : GReg} {v : Nat} (h : ∀ g, r g < 2 ^ 64) : ∀ g, put r d v g < 2 ^ 64 := fun g =>
    by
  rw [put]
  split
  · exact word_lt _
  · exact h g

/-- A small number is below a large power of two. -/
theorem small_pow {n e : Nat} (h : n < 2 ^ 8) (he : 8 ≤ e) : n < 2 ^ e :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (Nat.succ_pos 1) he)

theorem small_word {n : Nat} (h : n < 2 ^ 8) : n < 2 ^ 64 := small_pow h (by decide)

theorem twice_pow (e : Nat) : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := (Nat.mul_two _).symm.trans (Nat.pow_succ ..).symm

theorem word_zero : word 0 = 0 := Nat.zero_mod _

theorem word_id (h : v < 2 ^ 64) : word v = v := Nat.mod_eq_of_lt h

theorem addr_zero {r : GReg} (h : p.reg r = v) (hv : v < 2 ^ 64) : p.addr ⟨r, 0⟩ = v := by
  show word (p.reg r + 0) = v
  rw [Nat.add_zero, h, word_id hv]

theorem flags_same : Cond.ne.holds (cmpFlags v v) = false := by
  show (!decide (word v = word v)) = false
  rw [decide_eq_true rfl]
  rfl

theorem flags_other (h : w ≠ v) (hv : v < 2 ^ 64) (hw : w < 2 ^ 64) : Cond.ne.holds (cmpFlags v w) = true := by
  show (!decide (word v = word w)) = true
  rw [word_id hv, word_id hw, decide_eq_false (Ne.symm h)]
  rfl

theorem Holds.at_ {t : List (SInstr × Option SOp)} {i : Nat} {e : SInstr × Option SOp} (h : Holds img a t)
    (h1 : t[i]? = some e) (h2 : p.at_ = a + i) : img.code p.at_ = some e.1 ∧ img.ann p.at_ = e.2 :=
  h2 ▸ h i e h1

end Gabbro.Core.S.Ledger
