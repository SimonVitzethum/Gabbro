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

/-- The locks held with these variables, from the last taken to the first. -/
def Homes.cells (vs : Homes) : List Nat := vs.filterMap fun v => match v.2 with | .cell l => some l | _ => none

theorem cells_cons {x : Name} {o : Home} {vs : Homes} (h : ∀ l, o ≠ .cell l) : Homes.cells ((x, o) :: vs) = vs.cells :=
    by
  cases o with
  | cell l => exact absurd rfl (h l)
  | _ => rfl

/-- The locks with the variables `vs`: every handle of the context names its place, which it sees exactly while it
    holds the lock, and no array lies behind such a handle. -/
structure Keys (num : Numbers) (vs : Homes) (R : Regs) : Prop where
  gate : R.key 0 = false
  key : ∀ l ∈ num.locks, R.key l = true
  mine : ∀ l, R.mine l = if l ∈ vs.cells then some l else none
  here : ∀ l ∈ num.locks, if l ∈ vs.cells then ∃ w, R.arr l = some [w] else R.arr l = none
  own : ∀ l ∈ vs.cells, l ∈ num.locks
  apart : ∀ v ∈ vs, ∀ a n, v.2 = .arr a n → a ∉ num.locks
  only : ∀ l, R.key l = true → l ∈ num.locks

section keys

variable {num : Numbers} {vs : Homes} {R S : Regs}

theorem Keys.same (h : Keys num vs R) (ha : ∀ l ∈ num.locks, S.arr l = R.arr l) (hk : S.key = R.key)
    (hm : S.mine = R.mine) : Keys num vs S :=
  ⟨by rw [hk]; exact h.gate, by rw [hk]; exact h.key, by rw [hm]; exact h.mine,
    fun l hl => by rw [ha l hl]; exact h.here l hl, h.own, h.apart, by rw [hk]; exact h.only⟩

theorem Keys.past {n : Nat} (h : Keys num vs R) (hp : Past n R S) : Keys num vs S :=
  h.same (fun _ _ => congrFun hp.arr _) hp.key hp.mine

theorem Keys.set (h : Keys num vs R) (r v : Nat) : Keys num vs (R.set r v) := h.same (fun _ _ => rfl) rfl rfl

/-- An array, or nothing, behind a handle that names no place of a lock. -/
theorem Keys.setArr (h : Keys num vs R) {a : Nat} (ha : a ∉ num.locks) (ws : Option (List Nat)) :
    Keys num vs (R.setArr a ws) := by
  have hk : ∀ l, (R.setArr a ws).key l = R.key l ∨ l = a ∧ (R.setArr a ws).key l = false := fun l => by
    cases ws with
    | some _ => exact .inl rfl
    | none =>
      show (if (R.arr a).isSome then upd R.key a false else R.key) l = _ ∨ _ ∧ (if _ then _ else _ : Nat → Bool) l = _
      split
      · by_cases hl : l = a
        · exact .inr ⟨hl, if_pos hl⟩
        · exact .inl (if_neg hl)
      · exact .inl rfl
  refine ⟨(hk 0).elim (·.trans h.gate) (·.2), fun l hl => ?_, h.mine, fun l hl => ?_, h.own, h.apart, fun l hl =>
    h.only l ((hk l).elim (·.symm.trans hl) fun he => absurd (he.2.symm.trans hl) nofun)⟩
  · exact (hk l).elim (·.trans (h.key l hl)) fun he => absurd (he.1 ▸ hl) ha
  · rw [show (R.setArr a ws).arr l = R.arr l from
      if_neg (show l ≠ a from fun he => ha (he ▸ hl))]
    exact h.here l hl

theorem Keys.cons (h : Keys num vs R) {x : Name} {o : Home} (hc : ∀ l, o ≠ .cell l)
    (ha : ∀ a n, o = .arr a n → a ∉ num.locks) : Keys num ((x, o) :: vs) R := by
  refine ⟨h.gate, h.key, ?_, ?_, ?_, fun v hv => ?_, h.only⟩
  · rw [cells_cons hc]; exact h.mine
  · rw [cells_cons hc]; exact h.here
  · rw [cells_cons hc]; exact h.own
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · exact h.apart v hv

theorem Keys.tail {v : Name × Home} (h : Keys num (v :: vs) R) (hc : ∀ l, v.2 ≠ .cell l) : Keys num vs R := by
  have he : Homes.cells (v :: vs) = vs.cells := cells_cons hc
  have h1 := h.mine
  have h2 := h.here
  have h3 := h.own
  rw [he] at h1 h2 h3
  exact ⟨h.gate, h.key, h1, h2, h3, fun w hw => h.apart w (List.mem_cons_of_mem _ hw), h.only⟩

/-- A lock is taken, and its place seen. -/
theorem Keys.took (h : Keys num vs R) {l : Nat} (hl : l ∈ num.locks) (w : Nat) (z : Name) :
    Keys num ((z, .cell l) :: vs) (R.took l l (some w)) := by
  have hc : Homes.cells ((z, .cell l) :: vs) = l :: vs.cells := rfl
  refine ⟨h.gate, h.key, fun k => ?_, fun k hk => ?_, fun k hk => ?_, fun v hv a n he => ?_, h.only⟩
  · show upd R.mine l (some l) k = _
    rw [hc, upd]
    by_cases hq : k = l
    · rw [if_pos hq, if_pos (by rw [hq]; exact List.mem_cons_self), hq]
    · rw [if_neg hq, h.mine]
      exact if_congr ⟨List.mem_cons_of_mem _, fun hm => (List.mem_cons.mp hm).resolve_left hq⟩ rfl rfl
  · show if _ then ∃ x, upd R.arr l (some [w]) k = some [x] else upd R.arr l (some [w]) k = none
    rw [hc, upd]
    by_cases hq : k = l
    · rw [if_pos hq, if_pos (by rw [hq]; exact List.mem_cons_self)]
      exact ⟨w, rfl⟩
    · rw [if_neg hq]
      have := h.here k hk
      by_cases hm : k ∈ vs.cells
      · rw [if_pos hm] at this
        rwa [if_pos (List.mem_cons_of_mem _ hm)]
      · rw [if_neg hm] at this
        rwa [if_neg fun hm' => hm ((List.mem_cons.mp hm').resolve_left hq)]
  · rw [hc] at hk
    exact (List.mem_cons.mp hk).elim (fun e => e ▸ hl) (h.own k)
  · rcases List.mem_cons.mp hv with rfl | hv
    · cases he
    · exact h.apart v hv a n he

/-- A lock is given back, and its place no longer seen. -/
theorem Keys.gave {l w : Nat} {z : Name} (h : Keys num ((z, .cell l) :: vs) R) (hl : l ∉ vs.cells) :
    Keys num vs (R.gave l (some w)) := by
  have hc : Homes.cells ((z, .cell l) :: vs) = l :: vs.cells := rfl
  refine ⟨h.gate, h.key, fun k => ?_, fun k hk => ?_, fun k hk => h.own k (List.mem_cons_of_mem _ hk),
    fun v hv => h.apart v (List.mem_cons_of_mem _ hv), h.only⟩
  · show upd R.mine l none k = _
    rw [upd]
    by_cases hq : k = l
    · rw [if_pos hq, if_neg (hq ▸ hl)]
    · rw [if_neg hq, h.mine, hc]
      exact if_congr ⟨fun hm => (List.mem_cons.mp hm).resolve_left hq, List.mem_cons_of_mem _⟩ rfl rfl
  · show if _ then ∃ x, upd R.arr l none k = some [x] else upd R.arr l none k = none
    rw [upd]
    by_cases hq : k = l
    · rw [if_pos hq, if_neg (hq ▸ hl)]
    · rw [if_neg hq]
      have := h.here k hk
      rw [hc] at this
      by_cases hm : k ∈ vs.cells
      · rw [if_pos (List.mem_cons_of_mem _ hm)] at this
        rwa [if_pos hm]
      · rw [if_neg fun hm' => hm ((List.mem_cons.mp hm').resolve_left hq)] at this
        rwa [if_neg hm]

/-- The values say which locks are held. -/
theorem Homes.Hold.cells {s : Vals} (h : vs.Hold s R) : s.cells = vs.cells := by
  induction h with
  | nil => rfl
  | @cons a b s vs h1 _ ih =>
    obtain ⟨x, v⟩ := a
    obtain ⟨y, o⟩ := b
    obtain ⟨_, h1⟩ := h1
    rw [Vals.cells, Homes.cells] at ih
    rw [Vals.cells, Homes.cells, List.filterMap_cons, List.filterMap_cons, ih]
    cases v <;> cases o <;> first | rfl | exact h1.elim | exact h1 ▸ rfl

end keys

/-- At a place with the variables `vs` and the registers from `n` on free, the registers hold the values. -/
structure Fit (num : Numbers) (vs : Homes) (n : Nat) (s : Vals) (R : Regs) : Prop where
  hold : vs.Hold s R
  words : R.Words
  below : vs.Below n
  apart : vs.Apart
  keys : Keys num vs R
  low : ∀ l ∈ num.locks, l < n

/-- The register belongs to no variable. -/
def Homes.Free (vs : Homes) (r : Nat) : Prop := ∀ v ∈ vs, (false, r) ∉ v.2.cells

/-- After a block that began with `vs`, `n` and `R`: the variables from before have their registers, and the other
    registers below `n` are as they were. -/
structure After (num : Numbers) (vs : Homes) (n : Nat) (R : Regs) (s : Vals) (S : Regs) : Prop where
  hold : vs.Hold (s.leave vs.length) S
  words : S.Words
  keep : ∀ r, r < n → vs.Free r → S.num r = R.num r
  keys : Keys num vs S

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

variable {num : Numbers} {vs : Homes} {n m : Nat} {s : Vals} {R S : Regs}

theorem Fit.after (h : Fit num vs n s R) : After num vs n R s R :=
  ⟨by rw [← h.hold.length, leave_self]; exact h.hold, h.words, fun _ _ _ => rfl, h.keys⟩

theorem Fit.past (h : Fit num vs n s R) (hp : Past n R S) (hm : n ≤ m) : Fit num vs m s S :=
  ⟨h.hold.past h.below hp, hp.words h.words, h.below.mono hm, h.apart, h.keys.past hp,
    fun l hl => Nat.lt_of_lt_of_le (h.low l hl) hm⟩

theorem Fit.word (h : Fit num vs n s R) {r w : Nat} (hr : n ≤ r) : Fit num vs (r + 1) s (R.set r w) :=
  h.past (past_set R w hr) (Nat.le_succ_of_le hr)

/-- A new variable in registers from `l` on, above all others. -/
theorem Fit.consFrom {l : Nat} (h : Fit num vs n s R) (hl : vs.Below l)
    (hb : ∀ k ∈ num.locks, k < l) {x : Name} {v : Val} {o : Home} (hv : v.At R o)
    (hn : n ≤ m) (ho : ∀ c ∈ o.cells, l ≤ c.2 ∧ c.2 < m)
    (hc : ∀ k, o ≠ .cell k := by exact nofun) : Fit num ((x, o) :: vs) m ((x, v) :: s) R := by
  refine ⟨.cons ⟨rfl, hv⟩ h.hold, h.words, fun w hw c hc => ?_, .cons (fun w hw c hc hc' => ?_) h.apart,
    h.keys.cons hc fun a k he hm => ?_, fun k hk => Nat.lt_of_lt_of_le (h.low k hk) hn⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact (ho c hc).2
    · exact Nat.lt_of_lt_of_le (h.below w hw c hc) hn
  · exact absurd (hl w hw c hc') (Nat.not_lt.mpr (ho c hc).1)
  · exact absurd (hb a hm) (Nat.not_lt.mpr (ho (true, a) (by rw [he]; exact List.mem_cons_self)).1)

/-- A new variable in fresh registers. -/
theorem Fit.cons (h : Fit num vs n s R) {x : Name} {v : Val} {o : Home} (hv : v.At R o) (hn : n ≤ m)
    (ho : ∀ c ∈ o.cells, n ≤ c.2 ∧ c.2 < m)
    (hc : ∀ k, o ≠ .cell k := by exact nofun) : Fit num ((x, o) :: vs) m ((x, v) :: s) R :=
  h.consFrom h.below h.low hv hn ho hc

/-- What is left after the block of a new variable. -/
theorem After.tail {v : Name × Home} {s' : Vals} {T : Regs} (h : After num (v :: vs) m S s' T) (hn : n ≤ m)
    (hv : ∀ c ∈ v.2.cells, n ≤ c.2) (hs : ∀ r, r < n → vs.Free r → S.num r = R.num r)
    (hc : ∀ k, v.2 ≠ .cell k := by exact nofun) : After num vs n R s' T :=
  ⟨h.hold.tail, h.words, fun r hr hf => (h.keep r (Nat.lt_of_lt_of_le hr hn) fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact fun hc => absurd (hv _ hc) (Nat.not_le.mpr hr)
    · exact hf w hw).trans (hs r hr hf), h.keys.tail hc⟩

theorem After.weaken {s' : Vals} {T : Regs} (h : After num vs m S s' T) (hn : n ≤ m)
    (hs : ∀ r, r < n → vs.Free r → S.num r = R.num r) : After num vs n R s' T :=
  ⟨h.hold, h.words, fun r hr hf => (h.keep r (Nat.lt_of_lt_of_le hr hn) hf).trans (hs r hr hf), h.keys⟩

theorem After.fit {s' : Vals} {T : Regs} (h : After num vs n R s' T) (hf : Fit num vs n s R) (hn : n ≤ m) :
    Fit num vs m (s'.leave vs.length) T :=
  ⟨h.hold, h.words, hf.below.mono hn, hf.apart, h.keys, fun l hl => Nat.lt_of_lt_of_le (hf.low l hl) hn⟩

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

theorem Fit.put (h : Fit num vs n s R) {x : Name} {o : Home} {v : Val} (hx : vs.find x = some o) (hv : v.At S o)
    (hs : ∀ c, c ∉ o.cells → Same R S c) (hw : S.Words) (hk : Keys num vs S) : Fit num vs n (s.put x v) S :=
  ⟨h.hold.put h.apart hx hv hs, hw, h.below, h.apart, hk, h.low⟩

/-- The handle of an array names no place of a lock. -/
theorem Fit.array (h : Fit num vs n s R) {x : Name} {a l : Nat} (hx : vs.find x = some (.arr a l)) : a ∉ num.locks :=
  let ⟨v, hv, he⟩ := find_mem hx
  h.keys.apart v hv a l he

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
