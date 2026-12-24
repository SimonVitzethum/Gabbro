module

public import Core.Trusted.Platform.S.Prob
public import Core.Trusted.Proofs.Platform.S.Login

/-
  What an instruction and a transient run of S do is determined by the state they start in and by the bits the hardware
  leaves undefined, which the pick shows (`SameUndef`, `SpecStep.exec`), beside the result a comparison tells.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {code : Nat → Option SInstr} {hw : SHw}

theorem Flags.ext_nat {f g : Flags} (h : SInstr.undef.flagBits f = SInstr.undef.flagBits g) : f = g := by
  obtain ⟨a, b, c, d, e, k⟩ := f
  obtain ⟨a', b', c', d', e', k'⟩ := g
  simp only [SInstr.undef.flagBits, List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hb : ∀ {x y : Bool}, x.toNat = y.toNat → x = y := by
    intro x y h
    cases x <;> cases y <;> first | rfl | cases h
  cases hb h1; cases hb h2; cases hb h3; cases hb h4; cases hb h5; cases hb h6
  rfl

theorem Thread.afterRow_eq {t : Thread} {u w : Nat × Nat × Flags} {d : GReg} {v : Nat} {i : SInstr}
    (hi : ∀ x : Nat × Nat × Flags, i.undef x = (if d = .rcx then none else some x.1) ::
      (if d = .r11 then none else some x.2.1) :: SInstr.undef.flagBits x.2.2)
    (h : i.undef (t.afterRow u d v).free = i.undef (t.afterRow w d v).free) : t.afterRow u d v = t.afterRow w d v := by
  rw [hi, hi] at h
  injection h with h1 h2
  injection h2 with h2 h3
  have hf : u.2.2 = w.2.2 := Flags.ext_nat h3
  have hr : (t.afterRow u d v).reg = (t.afterRow w d v).reg := by
    funext r
    by_cases hd : r = d
    · subst hd
      show (if r = r then _ else _) = (if r = r then _ else _)
      rw [if_pos rfl, if_pos rfl]
    · by_cases h11 : r = .r11
      · subst h11
        rw [if_neg (Ne.symm hd), if_neg (Ne.symm hd)] at h2
        exact Option.some.inj h2
      · by_cases hc : r = .rcx
        · subst hc
          rw [if_neg (Ne.symm hd), if_neg (Ne.symm hd)] at h1
          exact Option.some.inj h1
        · show (if r = d then _ else if r = .r11 then _ else if r = .rcx then _ else t.reg r) =
            (if r = d then _ else if r = .r11 then _ else if r = .rcx then _ else t.reg r)
          rw [if_neg hd, if_neg h11, if_neg hc, if_neg hd, if_neg h11, if_neg hc]
  show ({ (t.afterRow u d v) with reg := (t.afterRow u d v).reg, flags := u.2.2 } : Thread) = _
  rw [hr, hf]
  rfl

/-- The low byte `setcc` writes is what it writes. -/
theorem word_byte {x v : Nat} (hv : v ≤ 1) : word (word (x / 256 * 256 + v)) % 256 = v := by
  have hd : 256 ∣ wordMod := ⟨2 ^ 56, by rw [← Nat.pow_add 2 8 56]; rfl⟩
  show (((x / 256 * 256 + v) % wordMod) % wordMod) % 256 = v
  rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ hd, Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hv (Nat.le_of_ble_eq_true rfl))

theorem Bool.of_told {x y : Bool} (h : some x.toNat = some y.toNat) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

/-- A locked instruction executed twice does the same, where the bits it leaves undefined are the same. -/
theorem Thread.locked_determined {t : Thread} {l : LockOp} {o : Mem} {r : GReg} {old : Nat} {f g : Flags}
    (hu : (SInstr.locked l o r).undef (t.locked l r old f).free = (SInstr.locked l o r).undef
        (t.locked l r old g).free) :
    t.locked l r old f = t.locked l r old g := by
  cases l with
  | xchg | cmpxchg => simp only [Thread.locked]
  | xadd => simp only [Thread.locked, aluFlags]
  | and | or | xor =>
    injection hu with _ hu
    injection hu with _ hu
    injection hu with _ hu
    injection hu with _ hu
    injection hu with _ hu
    injection hu with hu
    have hb : f.af = g.af := Bool.of_told hu
    simp only [Thread.locked, aluFlags, logicFlags, hb]
  | bts | btr =>
    obtain ⟨a, b, c, e, k, l⟩ := f
    obtain ⟨a', b', c', e', k', l'⟩ := g
    injection hu with _ hu
    injection hu with _ hu
    injection hu with _ hu
    injection hu with _ hu
    injection hu with h1 hu
    injection hu with h2 hu
    injection hu with h3 hu
    injection hu with h4 hu
    cases (Bool.of_told h1 : c = c'); cases (Bool.of_told h2 : e = e')
    cases (Bool.of_told h3 : k = k'); cases (Bool.of_told h4 : l = l')
    simp only [Thread.locked]

/-- An instruction executed twice from the same thread and memory does the same, where the bits it leaves undefined and
    the result a comparison tells are the same. -/
theorem Exec.determined {start : Nat} {m m₁ m₂ : Bytes} {t t₁ t₂ : Thread} {i : SInstr}
    (h₁ : Exec hw start m t i t₁ m₁) (h₂ : Exec hw start m t i t₂ m₂) (hu : i.undef t₁.free = i.undef t₂.free)
    (ht : ∀ d cc, i = .setcc d cc → hw.freeTold t.rip t.entry = true → t₁.reg d % 256 = t₂.reg d % 256) :
    t₁ = t₂ ∧ m₁ = m₂ := by
  cases h₁ with
  | alu o d s f =>
    cases h₂ with
    | alu _ _ _ g =>
      refine ⟨?_, rfl⟩
      cases o with
      | add | sub => rfl
      | and | or | xor =>
        injection hu with _ hu
        injection hu with _ hu
        injection hu with _ hu
        injection hu with _ hu
        injection hu with _ hu
        injection hu with hu
        injection hu with hu
        have hb : f.af = g.af := by
          have hu : f.af.toNat = g.af.toNat := hu
          cases h1 : f.af <;> cases h2 : g.af <;> first | rfl | (rw [h1, h2] at hu; cases hu)
        simp only [aluFlags, logicFlags, hb]
      | imul =>
        obtain ⟨a, b, c, e, k, l⟩ := f
        obtain ⟨a', b', c', e', k', l'⟩ := g
        have hb : ∀ {x y : Bool}, some x.toNat = some y.toNat → x = y := by
          intro x y h
          cases x <;> cases y <;> first | rfl | cases h
        injection hu with _ hu
        injection hu with _ hu
        injection hu with h1 hu
        injection hu with _ hu
        injection hu with h2 hu
        injection hu with h3 hu
        injection hu with h4 hu
        cases hb h1; cases hb h2; cases hb h3; cases hb h4
        rfl
  | div s f _ _ =>
    cases h₂ with
    | div _ g _ _ =>
      injection hu with _ hu
      injection hu with _ hu
      cases Flags.ext_nat (f := f) (g := g) hu
      exact ⟨rfl, rfl⟩
  | hash d a b u =>
    cases h₂ with
    | hash _ _ _ w => exact ⟨Thread.afterRow_eq (fun _ => rfl) hu, rfl⟩
  | mac d a b u =>
    cases h₂ with
    | mac _ _ _ w => exact ⟨Thread.afterRow_eq (fun _ => rfl) hu, rfl⟩
  | setcc d cc v hv he =>
    cases h₂ with
    | setcc _ _ v' hv' he' =>
      have : v = v' := by
        cases hf : hw.freeTold t.rip t.entry with
        | false => exact (he hf).trans (he' hf).symm
        | true =>
          have h := ht d cc rfl hf
          have hr : ∀ n, ((t.set d (word (t.reg d / 256 * 256 + n))).next).reg d =
              word (word (t.reg d / 256 * 256 + n)) := fun n => if_pos rfl
          rw [hr, hr, word_byte hv, word_byte hv'] at h
          exact h
      subst this
      exact ⟨rfl, rfl⟩
  | jccTaken cc k h =>
    cases h₂ with
    | jccTaken => exact ⟨rfl, rfl⟩
    | jccNext _ _ h' => cases h.symm.trans h'
  | jccNext cc k h =>
    cases h₂ with
    | jccNext => exact ⟨rfl, rfl⟩
    | jccTaken _ _ h' => cases h.symm.trans h'
  | locked l o r f _ =>
    cases h₂ with
    | locked _ _ _ g _ =>
      exact ⟨Thread.locked_determined hu, rfl⟩
  | _ => cases h₂; exact ⟨rfl, rfl⟩

/-- A transient run is determined by its script and by where it starts: what it shows of the core is no choice. -/
theorem Transient.determined {samp : Option Nat → Src → Option Nat} {start : Nat} {t : Thread} {m : Bytes}
    {sc : List SpecStep} {obs : List (Nat × Nat × Nat)} (h : Transient code hw samp start t m sc obs) :
    ∀ {obs' : List (Nat × Nat × Nat)}, Transient code hw samp start t m sc obs' → obs = obs' := by
  induction h with
  | stop => intro _ h₂; cases h₂; rfl
  | squash hn =>
    intro _ h₂
    cases h₂ with
    | squash => rfl
    | exec h1 h2 h3 h4 h5 h6 =>
      obtain ⟨t', m', hx, hu⟩ := h5.unfreed
      exact (hn ⟨_, t', m', h1, h2, h3, h4, hx, hu.trans h6⟩).elim
    | redirect h1 => exact (hn h1).elim
    | sls h1 => exact (hn ⟨_, h1⟩).elim
    | branch h1 h2 => exact (hn ⟨_, _, h1, h2⟩).elim
    | bypass nb h1 h2 h3 => exact (hn ⟨h1, _, _, h2, h3⟩).elim
    | skip h1 => exact (hn h1).elim
    | sample src _ v h1 h2 h3 h4 => exact (hn (Or.inl ⟨_, _, _, h1, h2, h3, h4⟩)).elim
    | lockedBuf h1 h2 => exact (hn ⟨_, _, _, h1, h2⟩).elim
    | clflush h1 h2 => exact (hn ⟨_, h1, h2⟩).elim
    | divFault qs vs q v h1 h2 h3 h4 h5 h6 => exact (hn ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩).elim
    | pastCall h1 => exact (hn h1).elim
    | lockedSample src v h1 h2 h3 h4 => exact (hn (Or.inr ⟨_, _, _, _, h1, h2, h3, h4⟩)).elim
  | exec h1 h2 h3 h4 h5 h6 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn =>
      obtain ⟨t', m', hx, hu⟩ := h5.unfreed
      exact (hn ⟨_, t', m', h1, h2, h3, h4, hx, hu.trans h6⟩).elim
    | exec h1' _ _ _ h5' h6' h₂ =>
      cases Option.some.inj (h1.symm.trans h1')
      obtain ⟨rfl, rfl⟩ := h5.determined h5' (h6.trans h6'.symm) fun _ _ _ h => nomatch h
      rw [ih h₂]
  | redirect h1 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn h1).elim
    | redirect _ h₂ => exact ih h₂
  | sls h1 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn ⟨_, h1⟩).elim
    | sls _ h₂ => exact ih h₂
  | branch h1 h2 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn ⟨_, _, h1, h2⟩).elim
    | branch h1' _ h₂ => cases Option.some.inj (h1.symm.trans h1'); rw [ih h₂]
  | bypass nb h1 h2 h3 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn ⟨h1, _, _, h2, h3⟩).elim
    | bypass _ _ h2' _ h₂ => cases Option.some.inj (h2.symm.trans h2'); rw [ih h₂]
  | skip h1 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn h1).elim
    | skip _ h₂ => exact ih h₂
  | sample src _ v h1 h2 h3 h4 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn (Or.inl ⟨_, _, _, h1, h2, h3, h4⟩)).elim
    | lockedSample _ _ h1' => cases h1.symm.trans h1'
    | sample _ _ _ h1' _ _ h4' h₂ =>
      cases Option.some.inj (h1.symm.trans h1')
      cases Option.some.inj (h4.symm.trans h4')
      rw [ih h₂]
  | lockedBuf h1 h2 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn ⟨_, _, _, h1, h2⟩).elim
    | lockedBuf h1' _ h₂ => cases Option.some.inj (h1.symm.trans h1'); rw [ih h₂]
  | clflush h1 h2 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn ⟨_, h1, h2⟩).elim
    | clflush h1' _ h₂ => cases Option.some.inj (h1.symm.trans h1'); rw [ih h₂]
  | divFault qs vs q v h1 h2 h3 h4 h5 h6 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩).elim
    | divFault _ _ _ _ h1' _ _ _ h5' h6' h₂ =>
      cases Option.some.inj (h1.symm.trans h1')
      cases Option.some.inj (h5.symm.trans h5')
      cases Option.some.inj (h6.symm.trans h6')
      rw [ih h₂]
  | pastCall h1 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn h1).elim
    | pastCall _ h₂ => exact ih h₂
  | lockedSample src v h1 h2 h3 h4 _ ih =>
    intro _ h₂
    cases h₂ with
    | squash hn => exact (hn (Or.inr ⟨_, _, _, _, h1, h2, h3, h4⟩)).elim
    | sample _ _ _ h1' => cases h1.symm.trans h1'
    | lockedSample _ _ h1' _ _ h4' h₂ =>
      cases Option.some.inj (h1.symm.trans h1')
      cases Option.some.inj (h4.symm.trans h4')
      rw [ih h₂]

end Gabbro.Core.S
