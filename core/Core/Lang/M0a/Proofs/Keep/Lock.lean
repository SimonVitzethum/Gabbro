module

public import Core.Lang.M0a.Proofs.Keep.Blocks

/-
  The registers in the block of a lock: at its start, and when the lock is given back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- What a block leaves of the variables before it and of the two of its lock. -/
theorem leave_two {u r : Vals} {m : Nat} {a c : Name × Val} (h : u.leave (m + 2) = a :: c :: r) (hr : r.length = m) :
    u.leave m = r := by
  have hl := congrArg List.length h
  rw [Vals.leave, List.length_drop, List.length_cons, List.length_cons, hr] at hl
  rw [Vals.leave, show u.length - m = u.length - (m + 2) + 2 by omega, ← List.drop_drop]
  rw [Vals.leave] at h
  rw [h]
  rfl

variable {num : Numbers} {vs : Homes} {n m l w : Nat} {s u : Vals} {R S T : Regs} {z : Name}

theorem Fit.ranks (hf : Fit num vs n s R) (hl : ∀ r ∈ s.cells, r < l) (i q : Nat) (hi : R.mine i = some q) : q < l := by
  rw [hf.keys.mine] at hi
  split at hi
  · rename_i h
    cases hi
    exact hl _ (hf.hold.cells ▸ h)
  · cases hi

/-- No variable is behind the handle of a lock that is not held. -/
theorem Fit.off_lock (hf : Fit num vs n s R) (hl : l ∈ num.locks) :
    ∀ v ∈ vs, ∀ c ∈ v.2.cells, c.1 = true → c.2 ≠ l := by
  intro v hv c hc h1 h2
  obtain ⟨x', o⟩ := v
  cases o with
  | arr a m =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hf.keys.apart _ hv a m rfl (by rw [show a = l from h2]; exact hl)
    · rw [List.mem_singleton.mp hc] at h1; cases h1
  | cell => cases hc
  | _ => rw [List.mem_singleton.mp hc] at h1; cases h1

/-- A lock is taken, and its word read. -/
theorem Fit.taken (hf : Fit num vs n s R) (z : Name) (hl : l ∈ num.locks) (hw0 : l ∉ vs.cells) (hw : w < wordBound) :
    Fit num ((guarded z, .word (n + 1)) :: (z, .cell l) :: vs) (n + 2) ((guarded z, .word w) :: (z, .cell l) :: s)
        (((R.took l l (some w)).set n 0).set (n + 1) w) ∧
      ∀ r, r < n → (((R.took l l (some w)).set n 0).set (n + 1) w).num r = R.num r := by
  let T := R.took l l (some w)
  let T2 := (T.set n 0).set (n + 1) w
  have harr : T.arr l = some [w] := if_pos rfl
  have hT : ∀ r, r < n → T2.num r = R.num r := fun r hr =>
    (set_num_ne _ _ (fresh_ne hr (Nat.le_succ n))).trans (set_num_ne _ _ (Nat.ne_of_lt hr))
  have hwT : T.Words := ⟨hf.words.num, fun a ws ha y hy => by
    by_cases hq : a = l
    · rw [hq, harr] at ha
      cases ha
      rw [List.mem_singleton.mp hy]
      exact hw
    · exact hf.words.arr a ws ((if_neg hq : T.arr a = R.arr a).symm.trans ha) y hy, hf.words.msg⟩
  have hold : vs.Hold s T2 := hf.hold.same fun v hv c hc =>
    ⟨fun _ => hT _ (hf.below v hv c hc), fun h1 => if_neg (hf.off_lock hl v hv c hc h1)⟩
  have hf0 : Fit num ((z, .cell l) :: vs) (n + 1) ((z, .cell l) :: s) T2 :=
    ⟨.cons ⟨rfl, rfl⟩ hold, (hwT.set _ _).set _ _, fun v hv c hc => by
      rcases List.mem_cons.mp hv with rfl | hv
      · cases hc
      · exact Nat.lt_succ_of_lt (hf.below v hv c hc), .cons (fun _ _ c hc => by cases hc) hf.apart,
      ((hf.keys.took hl w z).set _ _).set _ _, fun i hi => Nat.lt_succ_of_lt (hf.low i hi)⟩
  exact ⟨hf0.cons (x := guarded z) (v := .word w) (o := .word (n + 1)) (set_val _ hw) (Nat.le_succ _) fun c hc => by
    rw [List.mem_singleton.mp hc]
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, hT⟩

/-- A block under a lock came to its end: its word goes back into the place, and the lock is given back. -/
theorem Fit.given (hf : Fit num vs n s R) (hl : l ∈ num.locks) (hw0 : l ∉ vs.cells)
    (hT : ∀ r, r < n → T.num r = R.num r)
    (ha : After num ((guarded z, .word (n + 1)) :: (z, .cell l) :: vs) (n + 2) T u S) (hm : n + 2 ≤ m) :
    ∃ y c w', u.leave (s.length + 2) = (guarded z, .word y) :: c :: u.leave s.length ∧ S.arr l = some [w'] ∧
      S.num (n + 1) = y ∧ S.mine l ≠ none ∧ S.key l = true ∧
      Fit num vs (m + 1) (u.leave s.length) (((S.set m 0).setArr l (some [y])).gave l (some y)) ∧
      ∀ r, r < n → vs.Free r → (((S.set m 0).setArr l (some [y])).gave l (some y)).num r = R.num r := by
  obtain ⟨hh, hwS, hkeep, hkS⟩ := ha
  obtain ⟨a, r1, hr1, ⟨ha1, ha2⟩, hh⟩ : ∃ a r1, u.leave (vs.length + 2) = a :: r1 ∧ (a.1 = guarded z ∧
      a.2.At S (.word (n + 1))) ∧ Homes.Hold ((z, .cell l) :: vs) r1 S := by
    have hh : Homes.Hold ((guarded z, .word (n + 1)) :: (z, .cell l) :: vs) (u.leave (vs.length + 2)) S := hh
    generalize u.leave (vs.length + 2) = q at hh
    cases hh with
    | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  obtain ⟨c, r2, rfl, _, hh⟩ : ∃ c r2, r1 = c :: r2 ∧ (c.1 = z ∧ c.2.At S (.cell l)) ∧ vs.Hold r2 S := by
    cases hh with
    | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  obtain ⟨y, hy⟩ : ∃ y, a = (guarded z, .word y) ∧ S.num (n + 1) = y := by
    obtain ⟨a1, a2⟩ := a
    cases a2 with
    | word y => exact ⟨y, by rw [← ha1], ha2⟩
    | _ => exact ha2.elim
  obtain ⟨rfl, hy⟩ := hy
  have hlen := hf.hold.length
  have hl2 : u.leave s.length = r2 := by rw [hlen]; exact leave_two hr1 hh.length
  have hin : l ∈ Homes.cells ((guarded z, .word (n + 1)) :: (z, .cell l) :: vs) := List.mem_cons_self
  obtain ⟨w', hw'⟩ : ∃ w', S.arr l = some [w'] := by
    have := hkS.here l hl
    rwa [if_pos hin] at this
  have hkS2 : Keys num ((z, .cell l) :: vs) ((S.set m 0).setArr l (some [y])) := by
    have h1 := hkS.tail (v := (guarded z, .word (n + 1))) nofun
    refine ⟨h1.gate, h1.key, h1.mine, fun i hi => ?_, h1.own, h1.apart, h1.only⟩
    by_cases hq : i = l
    · subst hq
      rw [if_pos (by exact List.mem_cons_self)]
      exact ⟨y, if_pos rfl⟩
    · rw [show ((S.set m 0).setArr l (some [y])).arr i = S.arr i from if_neg hq]
      exact h1.here i hi
  have hS3 : (((S.set m 0).setArr l (some [y])).gave l (some y)).arr l = none := if_pos rfl
  refine ⟨y, c, w', by rw [hl2, hlen]; exact hr1, hw', hy, by rw [hkS.mine, if_pos hin]; exact nofun, hkS.key l hl, ?_,
    fun r hr hfr => ?_⟩
  · rw [hl2]
    refine ⟨hh.same fun v hv c hc => ⟨fun _ => set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (hf.below v hv c hc)
      (Nat.le_trans (Nat.le_add_right n 2) hm))), fun h1 => ?_⟩, ⟨(hwS.set _ _).num, fun a ws ha => ?_, hwS.msg⟩,
      hf.below.mono (by omega), hf.apart, hkS2.gave hw0, fun i hi => by have := hf.low i hi; omega⟩
    · have hq := hf.off_lock hl v hv c hc h1
      exact (if_neg hq).trans (if_neg hq)
    · by_cases hq : a = l
      · rw [hq, hS3] at ha; cases ha
      · exact hwS.arr a ws (((if_neg hq).trans (if_neg hq) :
          (((S.set m 0).setArr l (some [y])).gave l (some y)).arr a = S.arr a).symm.trans ha)
  · refine (set_num_ne _ _ (by omega)).trans ((hkeep r (by omega) fun v hv => ?_).trans (hT r hr))
    rcases List.mem_cons.mp hv with rfl | hv
    · intro h
      have := congrArg Prod.snd (List.mem_singleton.mp h)
      dsimp only at this
      omega
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact List.not_mem_nil
      · exact hfr v hv

end Gabbro.Core.Lang.M0a
