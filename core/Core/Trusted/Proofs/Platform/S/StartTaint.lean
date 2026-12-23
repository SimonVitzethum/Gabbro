module

public import Core.Trusted.Platform.S.Legs

/-
  What a start of S leaves in the registers has the label no observer clears until the text writes it with a constant,
  and so has what a keyed hash leaves undefined. The flow leg lets a thread do nothing else first
  (`SImage.ClearsFirst`): every other instruction finds every register and the flags without that label.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- A crash leaves every register but the stack pointer, and the flags, with the label no observer clears. -/
theorem taint_after_crash (img : SImage) (tr : STrace) {n : Nat} {s : SState} {e : SEv}
    (h : tr[n]? = some (s, e)) (he : e = .crash ∨ e = .crashWarm) (k : Nat) :
    (∀ q, q ≠ .rsp → (tr.taint img (n + 1)).reg k q = 1 <<< 64) ∧ (tr.taint img (n + 1)).reg k .rsp = 0 ∧
      (tr.taint img (n + 1)).flag k = 1 <<< 64 := by
  have ht : tr.taint img (n + 1) = Taint.step img (tr.taint img n) (s, e) := by
    unfold STrace.taint
    rw [List.take_add_one, h, List.foldl_append]
    rfl
  rw [ht]
  rcases he with rfl | rfl <;> exact ⟨fun q hq => if_neg hq, rfl, rfl⟩

/-- So does the first start. -/
theorem taint_at_start (img : SImage) (tr : STrace) (k : Nat) :
    (∀ q, q ≠ .rsp → (tr.taint img 0).reg k q = 1 <<< 64) ∧ (tr.taint img 0).reg k .rsp = 0 ∧
      (tr.taint img 0).flag k = 1 <<< 64 :=
  ⟨fun _ hq => if_neg hq, rfl, rfl⟩

/-- What a start found in the durable region has every bit of the label of its region once the text creates it there. -/
theorem taint_found (img : SImage) (tr : STrace) {i base size label kind purpose x j : Nat} {ly : List (Nat × Nat)}
    (h : tr.op img i = some (.alloc base size label kind purpose ly)) (h1 : base ≤ x) (h2 : x < base + size)
    (hd : Taint.inDurable img x = true) (hj : label.testBit j = true) :
    ((tr.taint img (i + 1)).mem x).testBit j = true := by
  cases hp : tr[i]? with
  | none =>
    unfold STrace.op at h
    rw [hp] at h
    cases h
  | some p =>
    have hop : STrace.op [p] img 0 = some (.alloc base size label kind purpose ly) := by
      rw [← h]
      unfold STrace.op
      rw [hp]
      rfl
    have ht : tr.taint img (i + 1) = Taint.step img (tr.taint img i) p := by
      unfold STrace.taint
      rw [List.take_add_one, hp, List.foldl_append]
      rfl
    rw [ht]
    show (Taint.found img p (Taint.step0 img (tr.taint img i) p).mem x).testBit j = true
    unfold Taint.found
    rw [hop]
    show (if base ≤ x ∧ x < base + size ∧ Taint.inDurable img x = true then _ else _ : Nat).testBit j = true
    rw [if_pos ⟨h1, h2, hd⟩, Nat.testBit_or, hj, Bool.or_true]

/-- A register the text sets to a constant has the label of the control alone, whatever it held. -/
theorem taint_movRI (img : SImage) (τ : Taint) {s : SState} {k rip v : Nat} {t : Thread} {d : GReg}
    (ht : s.threads k = some t) (hi : img.code rip = some (.movRI d v)) (hc : τ.pcs k = []) :
    (Taint.step img τ (s, .exec k rip)).reg k d = 0 := by
  unfold Taint.step Taint.step0
  simp only [ht, hi, if_true, and_self, Taint.pc, hc, List.filter_nil, List.foldl_nil]

/-- And a comparison of registers without a label clears the flags. -/
theorem taint_cmp (img : SImage) (τ : Taint) {s : SState} {k rip : Nat} {t : Thread} {a b : GReg}
    (ht : s.threads k = some t) (hi : img.code rip = some (.cmp a b)) (hc : τ.pcs k = []) (ha : τ.reg k a = 0)
    (hb : τ.reg k b = 0) : (Taint.step img τ (s, .exec k rip)).flag k = 0 := by
  unfold Taint.step Taint.step0
  simp only [ht, hi, if_true, Taint.pc, hc, List.filter_nil, List.foldl_nil, ha, hb]
  rfl

/-- What a keyed hash leaves undefined has the label no observer clears, for the key the hardware worked on. -/
theorem taint_mac (img : SImage) (τ : Taint) {s : SState} {k rip : Nat} {t : Thread} {d kr a : GReg}
    (ht : s.threads k = some t) (hi : img.code rip = some (.mac d kr a)) :
    (∀ q, q = .rcx ∨ q = .r11 → q ≠ d → (Taint.step img τ (s, .exec k rip)).reg k q &&& (1 <<< 64) = 1 <<< 64) ∧
      (Taint.step img τ (s, .exec k rip)).flag k &&& (1 <<< 64) = 1 <<< 64 := by
  have hb : ∀ l : Nat, (l ||| (1 <<< 64)) &&& (1 <<< 64) = 1 <<< 64 := fun l => by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_or]
    cases l.testBit j <;> cases (1 <<< 64 : Nat).testBit j <;> rfl
  unfold Taint.step Taint.step0
  simp only [ht, hi, true_and, if_true]
  exact ⟨fun q hq hd => by rw [if_neg hd, if_pos hq]; exact hb _, hb _⟩

theorem leftover_ne : ¬ (1 <<< 64 : Nat) &&& (1 <<< 64) = 0 := by
  rw [Nat.and_self, Nat.one_shiftLeft]
  exact Nat.ne_of_gt (Nat.two_pow_pos 64)

/-- An instruction that is no constant into a register and no comparison finds every register and the flags clean. -/
theorem SImage.ClearsFirst.clean_of {img : SImage} {reg : GReg → Nat} {flag rip : Nat} {i : SInstr}
    (h : img.ClearsFirst reg flag rip) (hi : img.code rip = some i) (h1 : ∀ d v, i ≠ .movRI d v)
    (h2 : ∀ a b, i ≠ .cmp a b) : (∀ q, reg q &&& (1 <<< 64) = 0) ∧ flag &&& (1 <<< 64) = 0 := by
  cases h with
  | clean h3 h4 => exact ⟨h3, h4⟩
  | const h3 => exact (h1 _ _ (Option.some.inj (hi.symm.trans h3))).elim
  | cmp h3 => exact (h2 _ _ (Option.some.inj (hi.symm.trans h3))).elim

variable {tr : STrace} {img : SImage}

/-- Every instruction but a constant or a comparison finds no register and no flag with what a start or a keyed hash
    left: an access by its address, a conditional jump by its flags, arithmetic, which would hand it on, a system call,
    which shows its arguments. -/
theorem NoDownFlow.reads_clean (h : NoDownFlow tr img) {i k : Nat} {t : Thread} {ins : SInstr}
    (ht : tr.threadAt i k = some t) (hi : img.code t.rip = some ins) (h1 : ∀ d v, ins ≠ .movRI d v)
    (h2 : ∀ a b, ins ≠ .cmp a b) :
    (∀ q, (tr.taint img i).reg k q &&& (1 <<< 64) = 0) ∧ (tr.taint img i).flag k &&& (1 <<< 64) = 0 :=
  (h.2.1 i k t ht).clean_of hi h1 h2

/-- So the first instruction of a thread after a crash is a constant into a register or a comparison: no access, no
    arithmetic that would mask what the crash left, and no exit. -/
theorem NoDownFlow.first_after_crash (h : NoDownFlow tr img) {n k : Nat} {s : SState} {e : SEv}
    (hcr : tr[n]? = some (s, e)) (he : e = .crash ∨ e = .crashWarm) {t : Thread} {ins : SInstr}
    (ht : tr.threadAt (n + 1) k = some t) (hi : img.code t.rip = some ins) :
    (∃ d v, ins = .movRI d v) ∨ ∃ a b, ins = .cmp a b := by
  refine Classical.byContradiction fun hn => ?_
  have h1 := (h.reads_clean ht hi (fun d v h => hn (Or.inl ⟨d, v, h⟩)) fun a b h => hn (Or.inr ⟨a, b, h⟩)).2
  rw [(taint_after_crash img tr hcr he k).2.2] at h1
  exact leftover_ne h1

/-- And so it is at the first start. -/
theorem NoDownFlow.first_at_start (h : NoDownFlow tr img) {k : Nat} {t : Thread} {ins : SInstr}
    (ht : tr.threadAt 0 k = some t) (hi : img.code t.rip = some ins) :
    (∃ d v, ins = .movRI d v) ∨ ∃ a b, ins = .cmp a b := by
  refine Classical.byContradiction fun hn => ?_
  have h1 := (h.reads_clean ht hi (fun d v h => hn (Or.inl ⟨d, v, h⟩)) fun a b h => hn (Or.inr ⟨a, b, h⟩)).2
  rw [(taint_at_start img tr k).2.2] at h1
  exact leftover_ne h1

/-- The text goes on from every keyed hash with a constant or a comparison, whether a run comes there or not: neither a
    conditional jump by its flags nor an access by `rcx` or `r11` follows it, in a transient run either. -/
theorem NoDownFlow.after_mac (h : NoDownFlow tr img) {rip : Nat} {d kr a : GReg} {ins : SInstr}
    (hm : img.code rip = some (.mac d kr a)) (hi : img.code (rip + 1) = some ins) :
    (∃ d v, ins = .movRI d v) ∨ ∃ a b, ins = .cmp a b := by
  refine Classical.byContradiction fun hn => leftover_ne ?_
  exact ((h.2.2 rip d kr a hm).clean_of hi (fun d v h => hn (Or.inl ⟨d, v, h⟩))
    fun a b h => hn (Or.inr ⟨a, b, h⟩)).2

end Gabbro.Core.S
