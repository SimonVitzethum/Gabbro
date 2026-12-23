module

public import Core.Lang.M0a.Proofs.Keep.Quiet

/-
  The values of the variables and the registers at a place of a block, and what is left of them after it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- No two variables share a register. -/
def Homes.Apart (vs : Homes) : Prop := vs.Pairwise fun v w => ∀ c ∈ v.2.cells, c ∉ w.2.cells

/-- At a place with the variables `vs` and the registers from `n` on free, the registers hold the values. -/
structure Fit (vs : Homes) (n : Nat) (s : Vals) (R : Regs) : Prop where
  hold : vs.Hold s R
  words : R.Words
  below : vs.Below n
  apart : vs.Apart

/-- The register belongs to no variable. -/
def Homes.Free (vs : Homes) (r : Nat) : Prop := ∀ v ∈ vs, (false, r) ∉ v.2.cells

/-- After a block that began with `vs`, `n` and `R`: the variables from before have their registers, and the other
    registers below `n` are as they were. -/
structure After (vs : Homes) (n : Nat) (R : Regs) (s : Vals) (S : Regs) : Prop where
  hold : vs.Hold (s.leave vs.length) S
  words : S.Words
  keep : ∀ r, r < n → vs.Free r → S.num r = R.num r

theorem Homes.Hold.length {vs : Homes} {s : Vals} {R : Regs} (h : vs.Hold s R) : s.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem leave_self (s : Vals) : s.leave s.length = s := by
  rw [Vals.leave, Nat.sub_self]
  rfl

theorem Homes.Hold.tail {v : Name × Home} {vs : Homes} {s : Vals} {R : Regs}
    (h : Homes.Hold (v :: vs) (s.leave (vs.length + 1)) R) : vs.Hold (s.leave vs.length) R := by
  have hl := h.length
  rw [Vals.leave] at h hl
  rw [List.length_drop, List.length_cons] at hl
  have he : s.drop (s.length - vs.length) = (s.drop (s.length - (vs.length + 1))).drop 1 := by
    rw [List.drop_drop]
    exact congrArg (s.drop ·) (by omega)
  rw [Vals.leave, he]
  generalize s.drop (s.length - (vs.length + 1)) = l at h
  cases h with
  | cons _ h => exact h

section fit

variable {vs : Homes} {n m : Nat} {s : Vals} {R S : Regs}

theorem Fit.after (h : Fit vs n s R) : After vs n R s R :=
  ⟨by rw [← h.hold.length, leave_self]; exact h.hold, h.words, fun _ _ _ => rfl⟩

theorem Fit.past (h : Fit vs n s R) (hp : Past n R S) (hm : n ≤ m) : Fit vs m s S :=
  ⟨h.hold.past h.below hp, hp.words h.words, h.below.mono hm, h.apart⟩

theorem Fit.word (h : Fit vs n s R) {r w : Nat} (hr : n ≤ r) : Fit vs (r + 1) s (R.set r w) :=
  h.past (past_set R w hr) (Nat.le_succ_of_le hr)

/-- A new variable in registers from `l` on, above all others. -/
theorem Fit.consFrom {l : Nat} (h : Fit vs n s R) (hl : vs.Below l) {x : Name} {v : Val} {o : Home} (hv : v.At R o)
    (hn : n ≤ m) (ho : ∀ c ∈ o.cells, l ≤ c.2 ∧ c.2 < m) : Fit ((x, o) :: vs) m ((x, v) :: s) R := by
  refine ⟨.cons ⟨rfl, hv⟩ h.hold, h.words, fun w hw c hc => ?_, .cons (fun w hw c hc hc' => ?_) h.apart⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact (ho c hc).2
    · exact Nat.lt_of_lt_of_le (h.below w hw c hc) hn
  · exact absurd (hl w hw c hc') (Nat.not_lt.mpr (ho c hc).1)

/-- A new variable in fresh registers. -/
theorem Fit.cons (h : Fit vs n s R) {x : Name} {v : Val} {o : Home} (hv : v.At R o) (hn : n ≤ m)
    (ho : ∀ c ∈ o.cells, n ≤ c.2 ∧ c.2 < m) : Fit ((x, o) :: vs) m ((x, v) :: s) R := h.consFrom h.below hv hn ho

/-- What is left after the block of a new variable. -/
theorem After.tail {v : Name × Home} {s' : Vals} {T : Regs} (h : After (v :: vs) m S s' T) (hn : n ≤ m)
    (hv : ∀ c ∈ v.2.cells, n ≤ c.2) (hs : ∀ r, r < n → vs.Free r → S.num r = R.num r) : After vs n R s' T :=
  ⟨h.hold.tail, h.words, fun r hr hf => (h.keep r (Nat.lt_of_lt_of_le hr hn) fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact fun hc => absurd (hv _ hc) (Nat.not_le.mpr hr)
    · exact hf w hw).trans (hs r hr hf)⟩

theorem After.weaken {s' : Vals} {T : Regs} (h : After vs m S s' T) (hn : n ≤ m)
    (hs : ∀ r, r < n → vs.Free r → S.num r = R.num r) : After vs n R s' T :=
  ⟨h.hold, h.words, fun r hr hf => (h.keep r (Nat.lt_of_lt_of_le hr hn) hf).trans (hs r hr hf)⟩

theorem After.fit {s' : Vals} {T : Regs} (h : After vs n R s' T) (hf : Fit vs n s R) (hn : n ≤ m) :
    Fit vs m (s'.leave vs.length) T :=
  ⟨h.hold, h.words, hf.below.mono hn, hf.apart⟩

theorem find_mem {x : Name} {o : Home} (h : vs.find x = some o) : ∃ v ∈ vs, v.2 = o := by
  obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨v, List.mem_of_find?_eq_some h1, h2⟩

/-- A new value of a variable: its registers hold it, and nothing else changed. -/
theorem Homes.Hold.put {x : Name} {o : Home} {v : Val} (h : vs.Hold s R) (ha : vs.Apart) (hx : vs.find x = some o)
    (hv : v.At S o) (hs : ∀ c, c ∉ o.cells → Same R S c) : vs.Hold (s.put x v) S := by
  induction h with
  | nil => cases hx
  | @cons y w ys ws hy hh ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp ha
    rw [Homes.find, List.find?_cons, ← hy.1] at hx
    rw [Vals.put]
    by_cases hn : (y.1 == x) = true
    · rw [hn] at hx
      cases hx
      rw [if_pos hn]
      exact .cons ⟨hy.1, hv⟩ (Homes.Hold.same hh fun u hu c hc => hs c fun hc' => h1 u hu c hc' hc)
    · rw [if_neg hn]
      rw [Bool.not_eq_true] at hn
      rw [hn] at hx
      obtain ⟨u, hu, rfl⟩ := find_mem hx
      exact .cons ⟨hy.1, hy.2.same fun c hc => hs c (h1 u hu c hc)⟩ (ih h2 hx)

theorem Fit.put (h : Fit vs n s R) {x : Name} {o : Home} {v : Val} (hx : vs.find x = some o) (hv : v.At S o)
    (hs : ∀ c, c ∉ o.cells → Same R S c) (hw : S.Words) : Fit vs n (s.put x v) S :=
  ⟨h.hold.put h.apart hx hv hs, hw, h.below, h.apart⟩

theorem same_set (R : Regs) (r v : Nat) : ∀ c, c ∉ (Home.word r).cells → Same R (R.set r v) c := by
  intro c hc
  refine ⟨fun h1 => set_num_ne R v fun h2 => hc ?_, fun _ => rfl⟩
  rw [show c = (false, r) from Prod.ext h1 h2]
  exact List.mem_cons_self

theorem same_setArr (R : Regs) (a l : Nat) (ws : Option (List Nat)) :
    ∀ c, c ∉ (Home.arr a l).cells → Same R (R.setArr a ws) c := by
  intro c hc
  refine ⟨fun _ => rfl, fun h1 => if_neg fun h2 => hc ?_⟩
  rw [show c = (true, a) from Prod.ext h1 h2]
  exact List.mem_cons_self

theorem arr_words {R : Regs} (h : R.Words) {a : Nat} {ws : Option (List Nat)}
    (hw : ∀ l, ws = some l → ∀ w ∈ l, w < wordBound) : (R.setArr a ws).Words := by
  refine ⟨h.num, fun b l hb => ?_, h.msg⟩
  by_cases hq : b = a
  · exact hw l (by rw [← hb, hq]; exact (if_pos rfl).symm)
  · exact h.arr b l (by rw [← hb]; exact (if_neg hq).symm)

theorem setArr_arr (R : Regs) (a : Nat) (ws : Option (List Nat)) : (R.setArr a ws).arr a = ws := if_pos rfl

end fit

end Gabbro.Core.Lang.M0a
