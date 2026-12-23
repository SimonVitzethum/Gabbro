module

public import Core.Lang.M0a.Proofs.Image.Sim.Seats

/-
  An operation: its instructions leave its value in `rax`, for every operation of the core text and every two words.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {T : Mid → Due → Pt → Prop} {u : Mid} {d : Due} {p q : Pt} {t r v : Nat} {R : Regs}

/-- The instructions `c` stand from address `l` on. -/
abbrev Stand (I : Img) (l : Nat) (c : SCode) : Prop := AllAt (fun a x => I.code a = some x) l c

theorem stand_plain {l : Nat} {is js : List S.SInstr} :
    Stand I l (plain (is ++ js)) ↔ Stand I l (plain is) ∧ Stand I (l + is.length) (plain js) := by
  rw [Stand, plain, List.map_append, AllAt.append, List.length_map]
  rfl

/-- One instruction that touches no memory. -/
theorem go_leads {i : S.SInstr} (hc : I.code p.rip = some (i, none)) (hs : simple i = true) (ha : Allowed I u d p i)
    (hl : ∀ fr, Leads I T u d (p.after fr i)) : Leads I T u d p := .take (.go hc hs ha hl)

theorem word_small {n : Nat} (h : n < 2 ^ 64) : S.word n = n := Nat.mod_eq_of_lt h

theorem one_word : 1 < 2 ^ 64 := Nat.le_of_ble_eq_true rfl

theorem word_word (n : Nat) : S.word (S.word n) = S.word n := Nat.mod_mod _ _

/-- A number into a free register. -/
theorem num_leads {g : S.GReg} {n : Nat} (hg : scratch g = true) (hc : I.code p.rip = some (.movRI g n, none))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + 1 → q.reg g = S.word n → (∀ h, h ≠ g → q.reg h = p.reg h) →
      Leads I T u d q) : Leads I T u d p :=
  go_leads hc rfl trivial fun _ => hl _ ((frame_set hg _).trans (.of (fun _ _ => rfl) rfl rfl)) rfl (if_pos rfl)
    fun _ hh => if_neg hh

/-- A register into a free register. -/
theorem copy_leads {g s : S.GReg} (hg : scratch g = true) (hc : I.code p.rip = some (.movRR g s, none))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + 1 → q.reg g = S.word (p.reg s) → (∀ h, h ≠ g → q.reg h = p.reg h) →
      Leads I T u d q) : Leads I T u d p :=
  go_leads hc rfl trivial fun _ => hl _ ((frame_set hg _).trans (.of (fun _ _ => rfl) rfl rfl)) rfl (if_pos rfl)
    fun _ hh => if_neg hh

/-- An operation of the processor on a free register. -/
theorem alu_leads {o : S.AluOp} {g s : S.GReg} (hg : scratch g = true) (hc : I.code p.rip = some (.alu o g s, none))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + 1 → q.reg g = S.word (o.eval (p.reg g) (p.reg s)) →
      (∀ h, h ≠ g → q.reg h = p.reg h) → Leads I T u d q) : Leads I T u d p :=
  go_leads hc rfl trivial fun _ => hl _ ((frame_set hg _).trans (.of (fun _ _ => rfl) rfl rfl)) rfl (if_pos rfl)
    fun _ hh => if_neg hh

/-- The quotient and the remainder of a word by a word that is not zero. -/
theorem quot_leads {a b : Nat} (ha : p.reg .rax = a) (hb : p.reg .rcx = b) (ha' : a < 2 ^ 64) (h0 : b ≠ 0)
    (hc : Stand I p.rip (plain [.movRI .rdx 0, .div .rcx]))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + 2 → q.reg .rax = a / b → q.reg .rdx = a % b → q.reg .rsi = p.reg .rsi →
      Leads I T u d q) : Leads I T u d p := by
  have e1 : (0 * S.wordMod + a) / b = a / b := by rw [Nat.zero_mul, Nat.zero_add]
  have e2 : (0 * S.wordMod + a) % b = a % b := by rw [Nat.zero_mul, Nat.zero_add]
  have h1 : a / b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha'
  have h2 : a % b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le a b) ha'
  subst ha hb
  refine go_leads hc.1 rfl trivial fun _ => go_leads hc.2.1 rfl ⟨h0, ?_⟩ fun fr => hl _ ?_ rfl ?_ ?_ rfl
  · exact e1.symm ▸ h1
  · exact .of (fun g hg => by cases g <;> first | rfl | cases hg) rfl rfl
  · exact (congrArg S.word e1).trans (word_small h1)
  · exact (congrArg S.word e2).trans (word_small h2)

/-- The bit of a comparison of `x` and `y` in a register that was zero. -/
theorem bit_leads {g : S.GReg} {cc : S.Cond} {b : Prop} [Decidable b] (h0 : p.reg g = 0)
    (hf : cc.holds p.flags = decide b) (hc : I.code p.rip = some (.setcc g cc, none))
    (hl : Leads I T u d (p.set g (if b then 1 else 0)).next) : Leads I T u d p := by
  refine go_leads hc rfl trivial fun _ => ?_
  have h : S.word (p.reg g / 256 * 256 + if cc.holds p.flags then 1 else 0) = if b then 1 else 0 := by
    rw [h0, Nat.zero_div, Nat.zero_mul, Nat.zero_add, hf]
    by_cases hb : b
    · rw [if_pos hb, if_pos (decide_eq_true hb)]; exact word_small one_word
    · rw [if_neg hb, decide_eq_false hb, if_neg Bool.false_ne_true]; exact word_small (Nat.two_pow_pos 64)
  show Leads I T u d (p.set g (S.word (p.reg g / 256 * 256 + if cc.holds p.flags then 1 else 0))).next
  rw [h]
  exact hl

theorem lor_zero (a : Nat) (h : a < 2 ^ 64) : Nat.lor (S.word a) (S.word 0) = a := by
  rw [word_small h, word_small (Nat.two_pow_pos 64)]
  exact Nat.or_zero a

/-- A divisor that is zero is made one, with the bit that says so in `rsi`. -/
theorem fix_leads {b : Nat} (hb : p.reg .rcx = b) (hb' : b < 2 ^ 64) (h8 : p.reg .r8 = 0)
    (hc : Stand I p.rip (plain [.movRI .rsi 0, .cmp .rcx .r8, .setcc .rsi .e, .alu .or .rcx .rsi]))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + 4 → q.reg .rax = p.reg .rax → q.reg .rcx = (if b = 0 then 1 else b) →
      q.reg .rsi = (if b = 0 then 1 else 0) → Leads I T u d q) : Leads I T u d p := by
  subst hb
  refine go_leads hc.1 rfl trivial fun _ => go_leads hc.2.1 rfl trivial fun _ => ?_
  refine bit_leads (b := p.reg .rcx = 0) rfl ?_ hc.2.2.1 ?_
  · show decide (S.word (p.reg .rcx) = S.word (p.reg .r8)) = _
    rw [h8, word_small hb', word_small (Nat.two_pow_pos 64)]
  refine go_leads hc.2.2.2.1 rfl trivial fun fr => hl _ ?_ rfl rfl ?_ ?_
  · exact .of (fun g hg => by cases g <;> first | rfl | cases hg) rfl rfl
  · show S.word (Nat.lor (S.word (p.reg .rcx)) (S.word (S.word (if p.reg .rcx = 0 then 1 else 0)))) = _
    by_cases h : p.reg .rcx = 0
    · rw [if_pos h, if_pos h, h]
      exact (by rfl : S.word (Nat.lor (S.word 0) (S.word (S.word 1))) = 1)
    · rw [if_neg h, if_neg h, show S.word 0 = 0 from rfl, lor_zero _ hb']
      exact word_small hb'
  · show S.word (if p.reg .rcx = 0 then 1 else 0) = _
    split
    · exact word_small one_word
    · exact word_small (Nat.two_pow_pos 64)

/-- `(q ∧ 2^64 - 1)` of a word is the word. -/
theorem land_ones {q : Nat} (h : q < 2 ^ 64) : Nat.land q (2 ^ 64 - 1) = q :=
  (Nat.and_two_pow_sub_one_eq_mod q 64).trans (Nat.mod_eq_of_lt h)

/-- The instructions that divide where the divisor may be zero, for each of the two results. -/
theorem fixed_leads {a b : Nat} {is : List S.SInstr} (ha : p.reg .rax = a) (hb : p.reg .rcx = b) (ha' : a < 2 ^ 64)
    (hb' : b < 2 ^ 64) (h8 : p.reg .r8 = 0) (hc : Stand I p.rip (plain ([.movRI .rsi 0, .cmp .rcx .r8, .setcc .rsi .e,
      .alu .or .rcx .rsi] ++ ([.movRI .rdx 0, .div .rcx] ++ is))))
    (hl : ∀ q, Frame I t p q → Stand I q.rip (plain is) → q.rip = p.rip + 6 →
      q.reg .rax = a / (if b = 0 then 1 else b) →
      q.reg .rdx = a % (if b = 0 then 1 else b) → q.reg .rsi = (if b = 0 then 1 else 0) → Leads I T u d q) :
    Leads I T u d p := by
  obtain ⟨h1, h2⟩ := stand_plain.mp hc
  obtain ⟨h2, h3⟩ := stand_plain.mp h2
  refine fix_leads (t := t) hb hb' h8 h1 fun q h4 h5 h6 h7 h9 => ?_
  have h0 : (if b = 0 then 1 else b) ≠ 0 := by
    split
    · exact Nat.one_ne_zero
    · assumption
  refine quot_leads (t := t) (h6.trans ha) h7 ha' h0 (by rw [h5]; exact h2) fun s h10 h11 h12 h13 h14 => ?_
  have h15 : s.rip = p.rip + 6 := by rw [h11, h5]
  exact hl s (h4.trans h10) (by rw [h15]; exact h3) h15 h12 h13 (h14.trans h9)

/-- The quotient, zero where the divisor is zero. -/
theorem div_leads (z : Bool) {a b : Nat} (ha : p.reg .rax = a) (hb : p.reg .rcx = b) (ha' : a < 2 ^ 64)
    (hb' : b < 2 ^ 64) (h8 : p.reg .r8 = 0) (hz : z = false → b ≠ 0) (hc : Stand I p.rip (plain (opI .div z)))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + (opI .div z).length → q.reg .rax = (a / b) % wordBound →
      Leads I T u d q) : Leads I T u d p := by
  have h1 : a / b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha'
  cases z with
  | false =>
    exact quot_leads ha hb ha' (hz rfl) hc fun q h2 h3 h4 _ _ => hl q h2 h3 (h4.trans (Nat.mod_eq_of_lt h1).symm)
  | true =>
    refine fixed_leads (t := t) ha hb ha' hb' h8 hc fun q h2 h3 h4 h5 _ h7 => ?_
    refine num_leads (t := t) rfl h3.1 fun q1 k1 r1 e1 f1 => ?_
    refine alu_leads (t := t) rfl (by rw [r1]; exact h3.2.1) fun q2 k2 r2 e2 f2 => ?_
    refine alu_leads (t := t) rfl (by rw [r2, r1]; exact h3.2.2.1) fun q3 k3 r3 e3 _ => ?_
    refine hl q3 (((h2.trans k1).trans k2).trans k3) (by rw [r3, r2, r1, h4]; rfl) ?_
    rw [e3, f2 .rax nofun, f1 .rax nofun, e2, e1, f1 .rsi nofun, h5, h7]
    by_cases h : b = 0
    · subst h
      rw [if_pos rfl, show S.word (S.AluOp.sub.eval 1 (S.word 1)) = 0 from rfl, Nat.div_zero]
      show S.word (Nat.land _ 0) = 0
      exact congrArg S.word (Nat.and_zero _)
    · rw [if_neg h, if_neg h, show S.word (S.AluOp.sub.eval 0 (S.word 1)) = 2 ^ 64 - 1 from rfl]
      show S.word (Nat.land (S.word (a / b)) (2 ^ 64 - 1)) = _
      rw [word_small h1, land_ones h1]
      rfl

/-- The remainder, the left side where the divisor is zero. -/
theorem mod_leads (z : Bool) {a b : Nat} (ha : p.reg .rax = a) (hb : p.reg .rcx = b) (ha' : a < 2 ^ 64)
    (hb' : b < 2 ^ 64) (h8 : p.reg .r8 = 0) (hz : z = false → b ≠ 0) (hc : Stand I p.rip (plain (opI .mod z)))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + (opI .mod z).length → q.reg .rax = (a % b) % wordBound →
      Leads I T u d q) : Leads I T u d p := by
  have h1 : a % b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le a b) ha'
  cases z with
  | false =>
    refine quot_leads (t := t) ha hb ha' (hz rfl) (by exact ⟨hc.1, hc.2.1, trivial⟩) fun q h2 h3 _ h4 _ => ?_
    refine copy_leads (t := t) rfl (by rw [h3]; exact hc.2.2.1) fun q1 k1 r1 e1 _ => ?_
    exact hl q1 (h2.trans k1) (by rw [r1, h3]; rfl) (by rw [e1, h4]; rfl)
  | true =>
    refine fixed_leads (t := t) ha hb ha' hb' h8 hc fun q h2 h3 h4 h5 h6 h7 => ?_
    refine alu_leads (t := t) rfl h3.1 fun q1 k1 r1 e1 f1 => ?_
    refine alu_leads (t := t) rfl (by rw [r1]; exact h3.2.1) fun q2 k2 r2 e2 _ => ?_
    refine hl q2 ((h2.trans k1).trans k2) (by rw [r2, r1, h4]; rfl) ?_
    rw [e2, e1, f1 .rdx nofun, h5, h6, h7]
    show S.word (S.word (S.word (S.word (_ * _)) + _)) = _
    rw [word_word, word_word]
    by_cases h : b = 0
    · subst h
      rw [if_pos rfl, Nat.div_one, Nat.mul_one, Nat.mod_one, Nat.add_zero, word_word, Nat.mod_zero]
      rfl
    · rw [if_neg h, if_neg h, Nat.mul_zero, show S.word 0 = 0 from rfl, Nat.zero_add]
      rfl

/-- `rax o rcx` into `rax`, as the operation of the core text has it: with the quotient by zero zero, and the
    remainder by zero the left side. -/
theorem op_leads (o : ArithOp) (z : Bool) {a b : Nat} (ha : p.reg .rax = a) (hb : p.reg .rcx = b) (ha' : a < 2 ^ 64)
    (hb' : b < 2 ^ 64) (h8 : p.reg .r8 = 0) (hz : z = false → b ≠ 0) (hc : Stand I p.rip (plain (opI o z)))
    (hl : ∀ q, Frame I t p q → q.rip = p.rip + (opI o z).length → q.reg .rax = o.eval a b % wordBound →
      Leads I T u d q) : Leads I T u d p := by
  cases o with
  | add =>
    refine alu_leads (t := t) rfl hc.1 fun q k r e _ => hl q k r ?_
    rw [e, ha, hb]
    exact word_word (a + b)
  | sub =>
    refine alu_leads (t := t) rfl hc.1 fun q k r e _ => hl q k r ?_
    rw [e, ha, hb]
    exact word_word (a + S.wordMod - S.word b)
  | mul =>
    refine alu_leads (t := t) rfl hc.1 fun q k r e _ => hl q k r ?_
    rw [e, ha, hb]
    exact word_word (a * b)
  | land =>
    refine alu_leads (t := t) rfl hc.1 fun q k r e _ => hl q k r ?_
    rw [e, ha, hb, S.AluOp.eval, word_small ha', word_small hb']
    rfl
  | lor =>
    refine alu_leads (t := t) rfl hc.1 fun q k r e _ => hl q k r ?_
    rw [e, ha, hb, S.AluOp.eval, word_small ha', word_small hb']
    rfl
  | eq =>
    subst ha hb
    refine go_leads hc.1 rfl trivial fun _ => go_leads hc.2.1 rfl trivial fun _ => ?_
    refine bit_leads (b := p.reg .rax = p.reg .rcx) rfl ?_ hc.2.2.1
      (hl _ (.of (fun g hg => by cases g <;> first | rfl | cases hg) rfl rfl) rfl rfl)
    show decide (S.word (p.reg .rax) = S.word (p.reg .rcx)) = _
    rw [word_small ha', word_small hb']
  | lt =>
    subst ha hb
    refine go_leads hc.1 rfl trivial fun _ => go_leads hc.2.1 rfl trivial fun _ => ?_
    refine bit_leads (b := p.reg .rax < p.reg .rcx) rfl ?_ hc.2.2.1
      (hl _ (.of (fun g hg => by cases g <;> first | rfl | cases hg) rfl rfl) rfl rfl)
    show decide (S.word (p.reg .rax) < S.word (p.reg .rcx)) = _
    rw [word_small ha', word_small hb']
  | div => exact div_leads z ha hb ha' hb' h8 hz hc hl
  | mod => exact mod_leads z ha hb ha' hb' h8 hz hc hl

end Gabbro.Core.Lang.M0a.OnS
