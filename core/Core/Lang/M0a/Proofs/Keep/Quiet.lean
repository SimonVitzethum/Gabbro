module

public import Core.Lang.M0a.Proofs.Keep.Num

/-
  The lines of tests, clauses and measures: where the clauses hold they show nothing, write only fresh registers, and
  leave the value of the condition.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- `S` agrees with `R` on a register. -/
def Same (R S : Regs) (c : Cell) : Prop :=
  (c.1 = false → S.num c.2 = R.num c.2) ∧ (c.1 = true → S.arr c.2 = R.arr c.2)

theorem Val.At.same {R S : Regs} {v : Val} {o : Home} (h : v.At R o) (hs : ∀ c ∈ o.cells, Same R S c) : v.At S o := by
  cases v <;> cases o <;> first | exact trivial | exact (h.elim) | skip
  · exact ((hs _ List.mem_cons_self).1 rfl).trans h
  · obtain ⟨h1, rest, h2⟩ := h
    exact ⟨((hs _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 rfl).trans h1, rest,
      ((hs _ List.mem_cons_self).2 rfl).trans h2⟩
  · exact ((hs _ List.mem_cons_self).1 rfl).trans h
  · exact ((hs _ List.mem_cons_self).1 rfl).trans h
  · exact h

theorem Homes.Hold.same {vs : Homes} {s : Vals} {R S : Regs} (h : vs.Hold s R)
    (hs : ∀ v ∈ vs, ∀ c ∈ v.2.cells, Same R S c) : vs.Hold s S := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih =>
    exact .cons ⟨hv.1, hv.2.same (hs _ List.mem_cons_self)⟩ (ih fun v hm => hs v (List.mem_cons_of_mem _ hm))

/-- All registers of the variables lie below `n`. -/
def Homes.Below (vs : Homes) (n : Nat) : Prop := ∀ v ∈ vs, ∀ c ∈ v.2.cells, c.2 < n

theorem Homes.Below.mono {vs : Homes} {n m : Nat} (h : vs.Below n) (hn : n ≤ m) : vs.Below m :=
  fun v hv c hc => Nat.lt_of_lt_of_le (h v hv c hc) hn

/-- `S` differs from `R` only in number registers from `n` on, and in message registers. -/
structure Past (n : Nat) (R S : Regs) : Prop where
  num : ∀ r, r < n → S.num r = R.num r
  arr : S.arr = R.arr
  key : S.key = R.key
  mine : S.mine = R.mine
  words : R.Words → S.Words

theorem Past.refl (n : Nat) (R : Regs) : Past n R R := ⟨fun _ _ => rfl, rfl, rfl, rfl, id⟩

theorem Past.trans {n : Nat} {R S T : Regs} (h : Past n R S) (h' : Past n S T) : Past n R T :=
  ⟨fun r hr => (h'.num r hr).trans (h.num r hr), h'.arr.trans h.arr, h'.key.trans h.key, h'.mine.trans h.mine,
    fun hw => h'.words (h.words hw)⟩

theorem Past.mono {n m : Nat} {R S : Regs} (h : Past m R S) (hn : n ≤ m) : Past n R S :=
  ⟨fun r hr => h.num r (Nat.lt_of_lt_of_le hr hn), h.arr, h.key, h.mine, h.words⟩

theorem Homes.Hold.past {vs : Homes} {s : Vals} {R S : Regs} {n : Nat} (h : vs.Hold s R) (hb : vs.Below n)
    (hp : Past n R S) : vs.Hold s S :=
  h.same fun v hv c hc => ⟨fun _ => hp.num _ (hb v hv c hc), fun _ => congrFun hp.arr _⟩

theorem set_num (R : Regs) (r v : Nat) : (R.set r v).num r = v % wordBound := if_pos rfl

theorem set_num_ne (R : Regs) {r q : Nat} (v : Nat) (h : q ≠ r) : (R.set r v).num q = R.num q := if_neg h

theorem set_set (R : Regs) (r v w : Nat) : (R.set r v).set r w = R.set r w := by
  rw [Regs.set, Regs.set, Regs.set, Regs.mk.injEq]
  refine ⟨funext fun q => ?_, rfl, rfl, rfl, rfl, rfl⟩
  show (if q = r then _ else if q = r then _ else _) = if q = r then _ else _
  by_cases h : q = r
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]

theorem set_self (R : Regs) {r v : Nat} (h : R.num r = v % wordBound) : R.set r v = R := by
  obtain ⟨num, arr, msg, key, mine, given⟩ := R
  rw [Regs.set, Regs.mk.injEq]
  refine ⟨funext fun q => ?_, rfl, rfl, rfl, rfl, rfl⟩
  show (if q = r then _ else _) = _
  by_cases hq : q = r
  · rw [if_pos hq, hq]
    exact h.symm
  · rw [if_neg hq]

theorem word_pos : 0 < wordBound := Nat.lt_trans Nat.zero_lt_one one_lt_word

theorem Regs.Words.set {R : Regs} (h : R.Words) (r v : Nat) : (R.set r v).Words :=
  ⟨fun q => by
    by_cases hq : q = r
    · rw [hq, set_num]
      exact Nat.mod_lt _ word_pos
    · rw [set_num_ne R v hq]
      exact h.num q, h.arr, h.msg⟩

theorem past_set (R : Regs) {n r : Nat} (v : Nat) (h : n ≤ r) : Past n R (R.set r v) :=
  ⟨fun _ hq => set_num_ne R v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hq h)), rfl, rfl, rfl, fun hw => hw.set r v⟩

theorem set_val {R : Regs} (r : Nat) {v : Nat} (h : v < wordBound) : (R.set r v).num r = v := by
  rw [set_num, Nat.mod_eq_of_lt h]

section test

variable {vs : Homes} {s : Vals} {k : KCode} {r : Nat}

/-- After a comparison that does not hold the others are passed over. -/
theorem more_off {R : Regs} (h : R.num r = 0) : ∀ cs, Onto R (testMore vs r k cs) R k
  | [] => .refl _ _
  | _ :: cs => (onto_skip h _ _).trans (more_off h cs)

theorem more_on : ∀ (cs : List Cmp) {R : Regs} {b : Bool}, vs.Hold s R → R.Words → vs.Below r → R.num r = bit true →
    cmpsRun s cs = some b → Onto R (testMore vs r k cs) (R.set r (bit b)) k
  | [], R, b, _, _, _, h1, hb => by
    cases hb
    rw [set_self R (h1.trans (bit_mod true).symm)]
    exact .refl _ _
  | c :: cs, R, b, h, hw, hv, h1, hb => by
    obtain ⟨x, hx, hb⟩ := Option.bind_eq_some_iff.mp hb
    have hp := past_set R (bit x) (Nat.le_refl r)
    have ho := onto_set R r (c.low vs) .done
    rw [cmp_val h hw hx] at ho
    refine (onto_enter (by rw [h1]; exact Nat.one_ne_zero) ho _).trans ?_
    cases x with
    | true =>
      have := more_on cs (h.past hv hp) (hp.words hw) hv (set_val r (bit_lt true)) hb
      rwa [set_set] at this
    | false =>
      cases hb
      exact more_off (set_val r (bit_lt false)) cs

/-- A test leaves the value of its condition. -/
theorem test_onto {R : Regs} {c : Cond} {b : Bool} (h : vs.Hold s R) (hw : R.Words) (hv : vs.Below r)
    (hb : c.run s = some b) : Onto R (c.test vs r k) (R.set r (bit b)) k := by
  obtain ⟨x, hx, hb⟩ := Option.bind_eq_some_iff.mp hb
  have hp := past_set R (bit x) (Nat.le_refl r)
  have ho := onto_set R r (c.first.low vs) (testMore vs r k c.more)
  rw [cmp_val h hw hx] at ho
  refine ho.trans ?_
  cases x with
  | true =>
    have := more_on (k := k) c.more (h.past hv hp) (hp.words hw) hv (set_val r (bit_lt true)) hb
    rwa [set_set] at this
  | false =>
    cases hb
    exact more_off (set_val r (bit_lt false)) _

theorem set_true_ne (R : Regs) (r : Nat) : (R.set r (bit true)).num r ≠ 0 := by
  rw [set_val r (bit_lt true)]
  exact Nat.one_ne_zero

theorem set_false_eq (R : Regs) (r : Nat) : (R.set r (bit false)).num r = 0 := set_val r (bit_lt false)

/-- The clauses hold and are passed. -/
theorem assertAll_onto : ∀ (cs : List Cond) {R : Regs} {n m : Nat}, vs.Hold s R → R.Words → vs.Below n → n ≤ m →
    Holds s cs → ∃ S, Past n R S ∧ Onto R (assertAll vs m cs k) S k
  | [], R, _, _, _, _, _, _, _ => ⟨R, .refl _ _, .refl _ _⟩
  | c :: cs, R, n, m, h, hw, hv, hm, hc => by
    have hp := past_set R (bit true) hm
    obtain ⟨S, h1, h2⟩ := assertAll_onto cs (h.past hv hp) (hp.words hw) hv (Nat.le_succ_of_le hm) fun d hd =>
      hc d (List.mem_cons_of_mem _ hd)
    exact ⟨S, hp.trans h1, ((test_onto h hw (hv.mono hm) (hc c List.mem_cons_self)).trans
      (onto_assert (set_true_ne R m) _)).trans h2⟩

end test

section measures

variable {vs : Homes} {s : Vals} {k : KCode} {R : Regs} (h : vs.Hold s R) (hw : R.Words)

include h hw

/-- The start of a pass keeps the sides of the measure. -/
theorem measureStart_onto {m : Num} {x : Nat} {u : Nat × Nat} (hv : vs.Below x) (hu : m.sides s = some u) :
    ∃ S, Past x R S ∧ S.num x = u.1 ∧ (m.measure.2.isSome → S.num (x + 1) = u.2) ∧ u.1 < wordBound ∧
      ∀ k, Onto R (measureStart vs m x k) S k := by
  obtain ⟨a, ha, hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨h1, h2⟩ := num_val h hw _ ha
  have hp := past_set R a (Nat.le_refl x)
  have ho := onto_set R x (m.measure.1.low vs)
  rw [h1] at ho
  simp only [measureStart]
  cases hm : m.measure.2 with
  | none =>
    rw [hm] at hu
    cases hu
    exact ⟨_, hp, set_val x h2, fun h => (by cases h), h2, fun _ => ho _⟩
  | some e =>
    rw [hm] at hu
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨h3, h4⟩ := num_val (h.past hv hp) (hp.words hw) _ hb
    have ho' := onto_set (R.set x a) (x + 1) (e.low vs)
    rw [h3] at ho'
    exact ⟨_, hp.trans (past_set _ b (Nat.le_succ x)), (set_num_ne _ b (Nat.ne_of_lt (Nat.lt_succ_self x))).trans
      (set_val x h2), fun _ => set_val (x + 1) h4, h2, fun k => (ho _).trans (ho' k)⟩

/-- At the end of a pass the measure is smaller, and the lines that check it are passed. -/
theorem measureEnd_onto {m : Num} {x n : Nat} {u y : Nat × Nat} (hv : vs.Below n) (hx' : x < n)
    (h1 : R.num x = u.1) (h2 : m.measure.2.isSome → R.num (x + 1) = u.2) (hu : m.measure.2 = none → u.2 = 0)
    (hy : m.sides s = some y) (hs : Smaller y u)
    (hx : m.measure.2.isSome → x + 1 < n) : ∃ S, Past n R S ∧ Onto R (measureEnd vs m x n k) S k := by
  obtain ⟨a, ha, hy⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨h3, h4⟩ := num_val h hw _ ha
  rw [measureEnd]
  cases hm : m.measure.2 with
  | none =>
    rw [hm] at hy
    cases hy
    have hb : (KExpr.bin .lt (m.measure.1.low vs) (.reg x)).val R = bit true := by
      rw [lt_val, h3]
      refine congrArg bit (decide_eq_true ?_)
      show a < R.num x
      have := hs.2.2
      rwa [hu hm, Nat.sub_zero, Nat.sub_zero, ← h1] at this
    have ho := onto_set R n (.bin .lt (m.measure.1.low vs) (.reg x)) (.atom (.assert n) k)
    rw [hb] at ho
    exact ⟨_, past_set R _ (Nat.le_refl n), ho.trans (onto_assert (set_true_ne R n) k)⟩
  | some e =>
    rw [hm] at hy
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨hs1, hs2, hs3⟩ := hs
    have h2 := h2 (by rw [hm]; rfl)
    have hx := hx (by rw [hm]; rfl)
    obtain ⟨h5, h6⟩ := num_val h hw _ hb
    have hp := past_set R (bit true) (Nat.le_refl n)
    have e1 : (KExpr.bin .lt (m.measure.1.low vs) (e.low vs)).isZero.val R = bit true := by
      refine isZero_val (b := false) (lt_val.trans (congrArg bit ?_))
      rw [h3, h5]
      exact decide_eq_false (Nat.not_lt.mpr hs1)
    have ho := onto_set R n (KExpr.bin .lt (m.measure.1.low vs) (e.low vs)).isZero
      (.atom (.assert n) (.set (n + 1) (.bin .lt (.bin .sub (m.measure.1.low vs) (e.low vs))
        (.bin .sub (.reg x) (.reg (x + 1)))) (.atom (.assert (n + 1)) k)))
    rw [e1] at ho
    refine ⟨_, hp.trans (past_set _ (bit true) (Nat.le_succ n)), (ho.trans (onto_assert (set_true_ne R n) _)).trans ?_⟩
    have h3' := (num_val (h.past hv hp) (hp.words hw) _ ha).1
    have h5' := (num_val (h.past hv hp) (hp.words hw) _ hb).1
    have e2 : (KExpr.bin .lt (.bin .sub (m.measure.1.low vs) (e.low vs)) (.bin .sub (.reg x) (.reg (x + 1)))).val
        (R.set n (bit true)) = bit true := by
      refine lt_val.trans (congrArg bit (decide_eq_true ?_))
      show (((m.measure.1.low vs).val (R.set n (bit true)) + wordBound -
        ((e.low vs).val (R.set n (bit true))) % wordBound) % wordBound) <
        (((R.set n (bit true)).num x + wordBound - (R.set n (bit true)).num (x + 1) % wordBound) % wordBound)
      rw [h3', h5', hp.num x hx', hp.num (x + 1) hx, h1, h2, sub_word hs1 h4, sub_word hs2 (h1 ▸ hw.num x)]
      exact hs3
    have ho := onto_set (R.set n (bit true)) (n + 1) (.bin .lt (.bin .sub (m.measure.1.low vs) (e.low vs))
      (.bin .sub (.reg x) (.reg (x + 1)))) (.atom (.assert (n + 1)) k)
    rw [e2] at ho
    exact ho.trans (onto_assert (set_true_ne _ (n + 1)) k)

end measures

end Gabbro.Core.Lang.M0a
