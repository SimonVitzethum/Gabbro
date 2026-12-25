module

public import Core.Lang.M0a.Proofs.Image.Cast.Sites
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Encodes
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Taken
public import Core.Lang.M0a.Proofs.Crew.Given

/-
  The locks of an accepted program in its image (`cast_latched`): their words lie apart from each other, from the
  private memory of every context and from what context 0 keeps for the others, and the lines of a context take each
  lock in the order of the ranks, give back only what they hold, and hold none at their end.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (Sites InWord nextOf turnOf word_of word_far)

variable {p : Prog} (hp : p.Ok)

/-- The place of a word among those of its lock. -/
def Latch.side : Latch → Nat
  | .next _ => 0
  | .turn _ => 1
  | .cell _ => 2

theorem latch_at : ∀ x : Latch, latchAt x = ownWord + (3 * x.lock + x.side) ∧ x.side < 3
  | .next l => ⟨lockWord_eq l, Nat.le_of_ble_eq_true rfl⟩
  | .turn l | .cell l => ⟨by
      rw [latchAt, lockWord_eq, Nat.add_assoc]
      rfl, Nat.le_of_ble_eq_true rfl⟩

/-- The words of the locks lie before all private memory. -/
theorem latch_span {x : Latch} (h : (p.cast hp).Has x) : ownWord ≤ latchAt x ∧ latchAt x < p.baseOf 0 := by
  obtain ⟨h1, h2⟩ := latch_at x
  have h3 : x.lock < p.code.latchEnd := List.mem_range.mp h
  rw [base_zero, lockWord_eq, h1]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (times_lt h3 h2) _⟩

/-- The words of the locks are apart. -/
theorem latch_single (x y : Latch) (_ : (p.cast hp).Has x) (_ : (p.cast hp).Has y) (he : latchAt x = latchAt y) :
    x = y := by
  obtain ⟨a1, a2⟩ := latch_at x
  obtain ⟨b1, b2⟩ := latch_at y
  rw [a1, b1] at he
  obtain ⟨g1, g2⟩ := times_one a2 b2 (Nat.add_left_cancel he)
  cases x <;> cases y <;> first
    | (cases g2
       done)
    | exact congrArg Latch.next g1
    | exact congrArg Latch.turn g1
    | exact congrArg Latch.cell g1

include hp in
theorem base_least {c : Ctx} : p.baseOf 0 ≤ p.baseOf c := by
  rw [base_zero, lockWord_eq]
  exact base_after p c

theorem latch_top (x : Latch) (h : (p.cast hp).Has x) : ownWord ≤ latchAt x ∧ latchAt x < p.spread p.crew.length :=
  ⟨(latch_span hp h).1, Nat.lt_of_lt_of_le (latch_span hp h).2 ((Nat.le_add_right _ _).trans
    (part_top hp p.zero_context))⟩

include hp in
theorem top_far : p.spread p.crew.length ≤ 2 ^ 61 :=
  (top_words hp).trans (by rw [mapWords]; exact Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_of_ble_eq_true rfl))

/-- The book of the locks of the program. -/
noncomputable def _root_.Gabbro.Core.Lang.M0a.Prog.lockSites (p : Prog) (hp : p.Ok) : Sites :=
  (p.cast hp).sites (latch_single hp) fun x h => Nat.lt_of_lt_of_le (latch_top hp x h).2 (top_far hp)

include hp in
theorem words_few {c : Ctx} (hc : c ∈ p.contexts) : (p.codeOf c).words < 2 ^ 28 := by
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · rw [p.codeOf_zero]
    exact Nat.lt_of_le_of_lt hp.words_short (by rw [textLimit]; exact Nat.le_of_ble_eq_true rfl)
  · rw [p.codeOf_started hb]
    exact Nat.lt_of_le_of_lt (hp.fitsWorker (List.mem_of_getElem? hb)).2 (by
      rw [workerWords]; exact Nat.le_of_ble_eq_true rfl)

section lines

variable {c : Ctx} {t : List Exchange} {S : Regs}

/-- The gate, lock 0, has no place, so no register names one. -/
theorem zero_key {a : Atom} (hc : c ∈ p.contexts) (hs : Spot (.begin (p.giftsTo c)) (p.codeOf c) t a S) :
    S.key 0 = false := by
  cases h : S.key 0 with
  | false => rfl
  | true =>
    have h1 := hs.keysIn (L := p.latches.map Prod.snd) ((Prog.code_held hc).mono fun a ha => by
      cases a with
      | more x => cases x <;> first | exact ha | trivial
      | _ => trivial) (fun l hl => by cases hl) 0 h
    exact absurd (Prog.lock_bounds h1).1 (Nat.not_succ_le_zero 0)

/-- The lines know the place of a lock they take. -/
theorem lock_cell {l : Nat} (h : l < (p.codeOf c).latchEnd) (h0 : l ≠ 0) : (p.part c).cell l ≠ none := by
  rw [part_cell (Nat.pos_of_ne_zero h0) h]
  exact nofun

include hp in
/-- What a line that takes a lock finds. -/
theorem lock_line (hc : c ∈ p.contexts) {l r : Nat} {on : (Extra.lock l r).on = true}
    (hs : Spot (.begin (p.giftsTo c)) (p.codeOf c) t (.more (.lock l r) on) S) :
    l ∈ List.range p.code.latchEnd ∧ r = l ∧ S.mine l = none ∧ (∀ k n, S.mine k = some n → n < r) ∧
      (l = 0 → S.key l = false) ∧ (l ≠ 0 → (p.part c).cell l ≠ none) := by
  have h1 := (hp.spot hc (Regs.begin_new _) hs).1
  have h2 : ¬ (S.mine l ≠ none ∨ ¬ ∀ k n, S.mine k = some n → n < r) := h1
  have h3 := KCode.lt_latchEnd (KCode.mem_latched.mpr ⟨r, on, hs.line⟩)
  exact ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le h3 (hp.latchEnd_le hc)), (Prog.code_held hc).lines hs.line,
    by_contra fun h => h2 (.inl h), by_contra fun h => h2 (.inr h), fun h0 => h0 ▸ zero_key hc hs, lock_cell h3⟩

include hp in
/-- What a line that gives a lock back finds. -/
theorem unlock_line (hc : c ∈ p.contexts) {l : Nat} {on : (Extra.unlock l).on = true}
    (hs : Spot (.begin (p.giftsTo c)) (p.codeOf c) t (.more (.unlock l) on) S) :
    S.mine l ≠ none ∧ (∃ w, S.Leaves l w) ∧ (l = 0 → S.key l = false) ∧ (l ≠ 0 → (p.part c).cell l ≠ none) := by
  have h1 := (hp.spot hc (Regs.begin_new _) hs).1
  have h2 : ¬ (S.mine l = none ∨ ∀ w, ¬ S.Leaves l w) := h1
  have h3 : S.mine l ≠ none := fun h => h2 (.inl h)
  exact ⟨h3, by_contra fun h => h2 (.inr fun w hw => h ⟨w, hw⟩), fun h0 => h0 ▸ zero_key hc hs,
    lock_cell (hs.taken (fun _ => rfl) h3)⟩

end lines

theorem sites_near {l : Nat} (h : l ∈ (p.cast hp).locks) :
    (p.lockSites hp).next l = lockWord l ∧ (p.lockSites hp).turn l = lockWord l + 1 := ⟨if_pos h, if_pos h⟩

/-- **The locks of an accepted program have what its image needs of them.** -/
theorem cast_latched : (p.cast hp).Latched (p.lockSites hp) where
  under x h := ⟨(latch_top hp x h).1, (latch_top hp x h).2,
    low_word ((Nat.mul_le_mul_left 8 (Nat.le_of_lt (latch_top hp x h).2)).trans (top_low hp))⟩
  lands x h _ _ := .inl (Nat.lt_of_lt_of_le (latch_span hp h).2 (base_least hp))
  kid x h _ _ _ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (latch_span hp h).2 (Nat.le_add_right _ _))
  single := latch_single hp
  sites _ h := sites_near hp h
  seats _ _ _ h := ⟨(sites_near hp h).1.symm, (sites_near hp h).2.symm⟩
  far l hl w hw := by
    rcases word_of (A := (· ∈ (p.cast hp).locks)) (n := fun l => (p.cast hp).latch (.next l))
      (t := fun l => (p.cast hp).latch (.turn l)) hw with ⟨h1, _⟩ | ⟨_, h1⟩
    · exact absurd h1 hl
    · exact ⟨(top_far hp).trans (word_far h1), word_far h1⟩
  keeps _ _ := Iff.rfl
  cells c hc a x h := by
    obtain ⟨h1, h2, rfl⟩ := cell_part h
    exact ⟨List.mem_range.mpr (lock_in hp h1 h2).1, rfl⟩
  locks _ hc _ _ _ _ _ hs := lock_line hp hc hs
  unlocks _ hc _ _ _ _ hs := unlock_line hp hc hs
  joins _ hc _ _ _ _ hs := (hp.spot hc (Regs.begin_new _) hs).2
  stops _ hc _ _ hs l _ := (hp.spot hc (Regs.begin_new _) hs).2.2.1 l

end Gabbro.Core.Lang.M0a.OnS
