module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Safe

/-
  The rules for the instructions at a lock: entering the queue, looking at the node before, taking the lock, leaving it,
  and sharing it. And where a text stands in an image (`Holds`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Nat → Sight → Prop}
  {k : Nat} {σ : Sight} {P : Nat → Sight → Prop} {p q : Place}
  {d c : GReg} {o : Mem}
  {v w l m n f a : Nat}

/-- The exchange that enters a queue. -/
theorem Next.enter (h1 : img.code p.at_ = some (.locked .xchg o d)) (h9 : Quiet (img.ann p.at_))
    (h2 : p.addr o = 8 * W.tail l) (h3 : p.reg d = 8 * m) (h4 : 8 * m < 2 ^ 64) (h5 : p.stand l = .out)
    (h6 : W.node l m) (h7 : ∀ b, InWord m b → p.own b) (h8 : wordOf p.val m ≠ 0)
    (h : ∀ n, W.node l n → 8 * n < 2 ^ 64 → Into P k { p with
      at_ := p.at_ + 1, reg := put p.reg d (8 * n), own := fun b => ¬ InWord m b ∧ p.own b,
      stand := Function.update p.stand l (.waits m n), clean := True }) : Next img os hw W P k p := fun σ hσ => by
  refine (.enter (l := l) (m := m) (o := o) (d := d) (by rw [hσ.rip]; exact h1) (hσ.addr.trans h2)
    (by rw [hσ.reg]; exact h3) h4 (by rw [hσ.stand]; exact h5) h6 (fun b hb => (hσ.own b).mpr (h7 b hb)) ?_
    (by rw [hσ.rip]; exact h9) fun n hn hlt => h n hn hlt _ ?_)
  · rwa [show wordOf σ.val m = wordOf p.val m from read64_congr fun b c1 c2 => hσ.val b (h7 b ⟨c1, c2⟩)]
  · refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, ?_, hσ.flags, fun b => and_congr_right fun _ => hσ.own b,
      fun b hb => ?_, ?_, id, hσ.alone, hσ.deal⟩
    · show (fun q => if q = d then word (8 * n) else σ.t.reg q) = _
      rw [hσ.reg]
      rfl
    · exact (mask_in (P := fun b => ¬ InWord m b ∧ σ.own b) ⟨hb.1, (hσ.own b).mpr hb.2⟩).trans (hσ.val b hb.2)
    · show Function.update σ.stand l _ = _
      rw [hσ.stand]

/-- The look at the node before the thread's own: either the turn has come, or the node held a number other than
    zero. -/
theorem Next.look (h1 : img.code p.at_ = some (.locked .cmpxchg o d)) (h6 : Quiet (img.ann p.at_))
    (h2 : p.addr o = 8 * n)
    (h3 : p.reg .rax = 0) (h4 : p.reg d = 0) (h5 : p.stand l = .waits m n)
    (h : Into P k { p with
      at_ := p.at_ + 1, flags := (· = cmpFlags 0 0), stand := Function.update p.stand l (.turn m n), clean := True })
    (h' : ∀ v, v ≠ 0 → v < 2 ^ 64 → Into P k { p with
      at_ := p.at_ + 1, reg := put p.reg .rax v, flags := (· = cmpFlags 0 v), clean := True }) :
    Next img os hw W P k p := fun σ hσ => by
  refine (.look (l := l) (m := m) (p := n) (o := o) (d := d) (by rw [hσ.rip]; exact h1) (hσ.addr.trans h2)
    (by rw [hσ.reg]; exact h3) (by rw [hσ.reg]; exact h4) (by rw [hσ.stand]; exact h5) (by rw [hσ.rip]; exact h6)
    (h _ ?_) fun v hv hlt => h' v hv hlt _ ?_)
  · refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, hσ.reg, rfl, hσ.own, hσ.val, ?_, id, hσ.alone, hσ.deal⟩
    show Function.update σ.stand l _ = _
    rw [hσ.stand]
  · refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, ?_, rfl, hσ.own, hσ.val, hσ.stand, id, hσ.alone, hσ.deal⟩
    show (fun q => if q = .rax then word v else σ.t.reg q) = _
    rw [hσ.reg]
    rfl

/-- The step that takes the lock: the thread owns what the lock keeps, whatever that holds. -/
theorem Next.take (h1 : img.code p.at_ = some (.movRI d v)) (h4 : img.ann p.at_ = some (.acquire l (W.rank l)))
    (h5 : p.stand l = .turn m n) (h6 : ∀ l' m' n', p.stand l' = .holds m' n' → W.rank l' < W.rank l)
    (h : ∀ val, (∀ b, p.own b → val b = p.val b) → Into P k { p with
      at_ := p.at_ + 1, reg := put p.reg d v, own := fun b => W.keeps l b ∨ p.own b, val := val,
      stand := Function.update p.stand l (.holds m n) }) : Next img os hw W P k p := fun σ hσ => by
  refine (.take (l := l) (m := m) (p := n) (i := .movRI d v) (by rw [hσ.rip]; exact h1)
    ⟨nofun, nofun, nofun⟩ ⟨nofun, nofun⟩ rfl (by rw [hσ.rip]; exact h4) (by rw [hσ.stand]; exact h5)
    (fun l' m' n' h7 => h6 l' m' n' (by rw [← hσ.stand]; exact h7)) fun start t' m' val hx hv =>
      h val (fun b hb => (hv b ((hσ.own b).mpr hb)).trans (hσ.val b hb)) _ ?_)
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

/-- The exchange that leaves the lock. -/
theorem Next.leave (h1 : img.code p.at_ = some (.locked .xchg o d)) (h2 : p.addr o = 8 * m) (h3 : p.reg d = 0)
    (h4 : img.ann p.at_ = some (.release l)) (h5 : p.stand l = .holds m n)
    (h0 : ∀ b, W.keeps l b → p.own b)
    (h : ∀ v val, v < 2 ^ 64 → (∀ b, InWord n b → ¬ p.own b) → (∀ b, p.own b → ¬ W.keeps l b → val b = p.val b) →
      Into P k { p with
      at_ := p.at_ + 1, reg := put p.reg d v, own := fun b => InWord n b ∨ ¬ W.keeps l b ∧ p.own b, val := val,
      stand := Function.update p.stand l .out, clean := True }) : Next img os hw W P k p := fun σ hσ => by
  refine (.leave (l := l) (m := m) (p := n) (o := o) (d := d) (by rw [hσ.rip]; exact h1) (hσ.addr.trans h2)
    (by rw [hσ.reg]; exact h3) (by rw [hσ.rip]; exact h4) (by rw [hσ.stand]; exact h5)
    (fun b hb => (hσ.own b).mpr (h0 b hb)) fun v val hlt hn hv =>
      h v val hlt (fun b hb h6 => hn b hb ((hσ.own b).mpr h6))
        (fun b hb hk => (hv b ((hσ.own b).mpr hb) hk).trans (hσ.val b hb)) _ ?_)
  refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, ?_, hσ.flags, fun b => or_congr_right (and_congr_right fun _ => hσ.own b),
    fun b hb => mask_in (P := fun b => InWord n b ∨ ¬ W.keeps l b ∧ σ.own b)
      (hb.imp_right fun h => ⟨h.1, (hσ.own b).mpr h.2⟩), ?_, id, hσ.alone, hσ.deal⟩
  · show (fun q => if q = d then word v else σ.t.reg q) = _
    rw [hσ.reg]
    rfl
  · show Function.update σ.stand l _ = _
    rw [hσ.stand]

/-- The fence at which the only thread shares the locks `Q`. -/
theorem Next.share {Q : Nat → Prop} {f : Nat → Nat} (h1 : img.code p.at_ = some .mfence) (h2 : Quiet (img.ann p.at_))
    (h3 : p.alone) (h4 : ∀ l, Q l → p.stand l = .fresh (f l) ∧ W.node l (f l) ∧ wordOf p.val (W.tail l) = 8 * f l ∧
      wordOf p.val (f l) = 0) (h6 : ∀ b, OfLocks W Q f b → p.own b)
    (h : Into P k { p with
      at_ := p.at_ + 1, own := fun b => ¬ OfLocks W Q f b ∧ p.own b, stand := opened Q p.stand, clean := True }) :
    Next img os hw W P k p := fun σ hσ => by
  have hw : ∀ w, (∀ b, InWord w b → p.own b) → wordOf σ.val w = wordOf p.val w :=
    fun w h => read64_congr fun b c1 c2 => hσ.val b (h b ⟨c1, c2⟩)
  refine (.share Q f (by rw [hσ.rip]; exact h1) (by rw [hσ.rip]; exact h2) (hσ.alone h3) (fun l hq => ?_)
    (fun b hb => (hσ.own b).mpr (h6 b hb)) (h _ ?_))
  · obtain ⟨c1, c2, c3, c4⟩ := h4 l hq
    exact ⟨by rw [hσ.stand]; exact c1, c2, (hw _ fun b hb => h6 b ⟨l, hq, .inl hb⟩).trans c3,
      (hw _ fun b hb => h6 b ⟨l, hq, .inr (.inl hb)⟩).trans c4⟩
  · refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, hσ.reg, hσ.flags, fun b => and_congr_right fun _ => hσ.own b,
      fun b hb => (mask_in (P := fun b => ¬ OfLocks W Q f b ∧ σ.own b)
        ⟨hb.1, (hσ.own b).mpr hb.2⟩).trans (hσ.val b hb.2), ?_, id, hσ.alone, hσ.deal⟩
    show opened Q σ.stand = _
    rw [hσ.stand]

/-- The words `t` stand in the image from `a` on. -/
def Holds (img : SImage) (a : Nat) (t : List (SInstr × Option SOp)) : Prop :=
  ∀ i e, t[i]? = some e → img.code (a + i) = some e.1 ∧ img.ann (a + i) = e.2

theorem quiet_none : Quiet none := nofun

theorem quiet_at (h : img.ann a = none) : Quiet (img.ann a) := h ▸ quiet_none

theorem word_lt (v : Nat) : word v < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)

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

/-- The bytes of `2 ^ 61` words. -/
theorem all_words : 8 * 2 ^ 61 = 2 ^ 64 := (Nat.pow_add 2 3 61).symm

theorem twice_pow (e : Nat) : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := (Nat.mul_two _).symm.trans (Nat.pow_succ ..).symm

theorem word_zero : word 0 = 0 := Nat.zero_mod _

theorem word_id (h : v < 2 ^ 64) : word v = v := Nat.mod_eq_of_lt h

theorem addr_zero {r : GReg} (h : p.reg r = v) (hv : v < 2 ^ 64) : p.addr ⟨r, 0⟩ = v := by
  show word (p.reg r + 0) = v
  rw [Nat.add_zero, h, word_id hv]

theorem flags_same : Cond.ne.holds (cmpFlags 0 0) = false := rfl

theorem flags_other (h : v ≠ 0) (hv : v < 2 ^ 64) : Cond.ne.holds (cmpFlags 0 v) = true := by
  show (!decide (word 0 = word v)) = true
  rw [word_zero, word_id hv, decide_eq_false (Ne.symm h)]
  rfl

theorem Holds.at_ {t : List (SInstr × Option SOp)} {i : Nat} {e : SInstr × Option SOp} (h : Holds img a t)
    (h1 : t[i]? = some e) (h2 : p.at_ = a + i) : img.code p.at_ = some e.1 ∧ img.ann p.at_ = e.2 :=
  h2 ▸ h i e h1

end Gabbro.Core.S.Ledger
