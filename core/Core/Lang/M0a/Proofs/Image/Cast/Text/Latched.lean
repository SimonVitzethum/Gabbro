module

public import Core.Lang.M0a.Proofs.Image.Cast.Sites
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Encodes
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Program
public import Core.Lang.M0a.Proofs.Crew.Given

/-
  The locks of an accepted program in its image (`cast_latched`): their words lie apart from each other, from the
  private memory of every context and from what context 0 keeps for the others, and the lines of a context take each
  lock in the order of the ranks, give back only what they hold, and hold none at their end.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (Sites InWord)

variable {p : Prog} (hp : p.Ok)

include hp in
theorem takes_in {c : Ctx} {l : Nat} (h : l ∈ (p.codeOf c).takes) (hc : c ∈ p.contexts) :
    l < (p.codeOf c).latchEnd ∧ l ∈ List.range p.code.latchEnd :=
  have h1 := KCode.lt_latchEnd (KCode.mem_takes.mp h)
  ⟨h1, List.mem_range.mpr (Nat.lt_of_lt_of_le h1 (hp.latchEnd_le hc))⟩

/-- A word of a lock itself. -/
theorem shared_span {x : Latch} (h : (p.cast hp).Has x) (hw : x.whose = none) :
    ownWord ≤ p.latchAt x ∧ p.latchAt x < p.baseOf 0 := by
  rw [base_zero, lockWord_eq]
  cases x with
  | node | before | first => cases hw
  | tail l | free l | cell l =>
    have h1 : l < p.code.latchEnd := List.mem_range.mp h
    have h2 : 3 * l + 2 < 3 * p.code.latchEnd := times_lt h1 (Nat.lt_succ_self 2)
    simp only [Prog.latchAt, lockWord_eq, Nat.add_assoc]
    refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.lt_of_le_of_lt ?_ h2) _⟩
    first
    | exact Nat.le_add_right _ 2
    | exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

/-- A word a context has for a lock. -/
theorem own_span {x : Latch} (h : (p.cast hp).Has x) {c : Nat} (hw : x.whose = some c) : c ∈ p.contexts ∧
    p.baseOf c + (p.codeOf c).words ≤ p.latchAt x ∧ p.latchAt x < p.baseOf c + (p.codeOf c).filled := by
  cases x with
  | tail | free | cell => cases hw
  | node d l | before d l | first d l =>
    cases hw
    obtain ⟨h1, h2⟩ := h
    have h3 := (takes_in hp h2 h1).1
    have h4 : 2 * l + 1 < 2 * (p.codeOf c).latchEnd := times_lt h3 Nat.one_lt_two
    refine ⟨h1, ?_⟩
    simp only [Prog.latchAt, KCode.filled, KCode.marked]
    generalize 2 * l = a at h4 ⊢
    generalize 2 * (p.codeOf c).latchEnd = b at h4 ⊢
    omega

include hp in
theorem base_least {c : Ctx} : p.baseOf 0 ≤ p.baseOf c := by
  rw [base_zero, lockWord_eq]
  exact base_after p c

/-- The place of a word among those of its lock in the same block. -/
def _root_.Gabbro.Core.Lang.M0a.OnS.Latch.side : Latch → Nat
  | .tail _ | .node _ _ | .first _ _ => 0
  | .free _ | .before _ _ => 1
  | .cell _ => 2

/-- The words of the locks themselves are apart. -/
theorem shared_one {x y : Latch} (hx : x.whose = none) (hy : y.whose = none) (he : p.latchAt x = p.latchAt y) :
    x = y := by
  have at_ : ∀ z : Latch, z.whose = none → p.latchAt z = ownWord + (3 * z.lock + z.side) ∧ z.side < 3 := by
    intro z hz
    cases z with
    | node | before | first => cases hz
    | tail l => exact ⟨lockWord_eq l, Nat.le_of_ble_eq_true rfl⟩
    | free l | cell l =>
      refine ⟨?_, Nat.le_of_ble_eq_true rfl⟩
      rw [Prog.latchAt, lockWord_eq, Nat.add_assoc]
      rfl
  obtain ⟨a1, a2⟩ := at_ x hx
  obtain ⟨b1, b2⟩ := at_ y hy
  rw [a1, b1] at he
  obtain ⟨g1, g2⟩ := times_one a2 b2 (Nat.add_left_cancel he)
  cases x <;> cases y <;> first
    | (cases hx
       done)
    | (cases hy
       done)
    | (cases g2
       done)
    | exact congrArg Latch.tail g1
    | exact congrArg Latch.free g1
    | exact congrArg Latch.cell g1

/-- The words a context has for its locks are apart. -/
theorem own_one {x y : Latch} {c : Nat} (h : (p.cast hp).Has x) (h' : (p.cast hp).Has y) (hx : x.whose = some c)
    (hy : y.whose = some c) (he : p.latchAt x = p.latchAt y) : x = y := by
  have two : ∀ {l i}, i < 2 → l ∈ (p.codeOf c).takes → c ∈ p.contexts → 2 * l + i < 2 * (p.codeOf c).latchEnd :=
    fun hi hl hc => times_lt (takes_in hp hl hc).1 hi
  rcases x with _ | _ | ⟨_, l⟩ | ⟨_, l⟩ | ⟨_, l⟩ | _ <;> cases hx <;>
    rcases y with _ | _ | ⟨_, l'⟩ | ⟨_, l'⟩ | ⟨_, l'⟩ | _ <;> cases hy <;>
    simp only [Prog.latchAt, KCode.marked, Nat.add_assoc] at he <;>
    replace he := Nat.add_left_cancel (Nat.add_left_cancel he)
  · rw [Nat.eq_of_mul_eq_mul_left Nat.two_pos he]
  · cases (times_one (n := 2) (i := 0) (j := 1) Nat.two_pos Nat.one_lt_two he).2
  · exact absurd (Nat.le_of_eq he.symm) (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (two (i := 0) Nat.two_pos h.2 h.1)
      (Nat.le_add_right _ _)))
  · cases (times_one (n := 2) (i := 1) (j := 0) Nat.one_lt_two Nat.two_pos he).2
  · rw [Nat.eq_of_mul_eq_mul_left Nat.two_pos (Nat.add_right_cancel he)]
  · exact absurd (Nat.le_of_eq he.symm) (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (two (i := 1) Nat.one_lt_two h.2 h.1)
      (Nat.le_add_right _ _)))
  · exact absurd (Nat.le_of_eq he) (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (two (i := 0) Nat.two_pos h'.2 h'.1)
      (Nat.le_add_right _ _)))
  · exact absurd (Nat.le_of_eq he) (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (two (i := 1) Nat.one_lt_two h'.2 h'.1)
      (Nat.le_add_right _ _)))
  · rw [Nat.add_left_cancel he]

/-- The words of the locks are apart. -/
theorem latch_single (x y : Latch) (h : (p.cast hp).Has x) (h' : (p.cast hp).Has y) (he : p.latchAt x = p.latchAt y) :
    x = y := by
  have hw : x.whose = y.whose := by
    cases hx : x.whose with
    | none =>
      cases hy : y.whose with
      | none => rfl
      | some d =>
        have h1 := (shared_span hp h hx).2
        have h2 := (own_span hp h' hy).2.1
        have h3 := base_least hp (c := d)
        omega
    | some c =>
      cases hy : y.whose with
      | none =>
        have h1 := (shared_span hp h' hy).2
        have h2 := (own_span hp h hx).2.1
        have h3 := base_least hp (c := c)
        omega
      | some d =>
        by_cases hn : c = d
        · rw [hn]
        · obtain ⟨h1, h2⟩ := own_span hp h hx
          obtain ⟨h3, h4⟩ := own_span hp h' hy
          have h5 := filled_apart hp h1 h3 hn
          omega
  cases hx : x.whose with
  | none => exact shared_one hx (hw.symm.trans hx) he
  | some c => exact own_one hp h h' hx (hw.symm.trans hx) he

theorem latch_top (x : Latch) (h : (p.cast hp).Has x) : ownWord ≤ p.latchAt x ∧ p.latchAt x < p.spread p.crew.length
    := by
  cases hx : x.whose with
  | none =>
    obtain ⟨h1, h2⟩ := shared_span hp h hx
    exact ⟨h1, Nat.lt_of_lt_of_le h2 ((Nat.le_add_right _ _).trans (part_top hp p.zero_context))⟩
  | some c =>
    obtain ⟨h1, h2, h3⟩ := own_span hp h hx
    exact ⟨((part_under hp h1).1.trans (Nat.le_add_right _ _)).trans h2, Nat.lt_of_lt_of_le h3 (part_top hp h1)⟩

/-- The book of the locks of the program. -/
noncomputable def _root_.Gabbro.Core.Lang.M0a.Prog.lockSites (p : Prog) (hp : p.Ok) : Sites :=
  (p.cast hp).sites (latch_single hp) fun x h => (latch_top hp x h).2

/-- The word for the number of a thread is none of a lock. -/
theorem latch_kid (x : Latch) (h : (p.cast hp).Has x) {i : Nat} (hi : i < p.crew.length) :
    p.latchAt x ≠ p.baseOf 0 + (p.code.slots + i) := by
  have h0 : p.code.slots + i < p.code.words := by
    rw [hp.words_main]
    exact Nat.add_lt_add_left hi _
  cases hx : x.whose with
  | none =>
    have h1 := (shared_span hp h hx).2
    omega
  | some c =>
    obtain ⟨h1, h2, -⟩ := own_span hp h hx
    by_cases hc : c = 0
    · subst hc
      rw [p.codeOf_zero] at h2
      omega
    · obtain h3 | ⟨j, b, hb, rfl⟩ := p.mem_contexts.mp h1
      · exact absurd h3 hc
      · have h3 := main_before hp j
        have h4 : p.code.words ≤ p.code.filled := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
        rw [base_started] at h2
        omega

theorem latch_lands (x : Latch) (h : (p.cast hp).Has x) {c : Ctx} (hc : c ∈ p.contexts) :
    p.latchAt x < p.baseOf c ∨ p.baseOf c + (p.codeOf c).slots ≤ p.latchAt x := by
  cases hx : x.whose with
  | none => exact .inl (Nat.lt_of_lt_of_le (shared_span hp h hx).2 (base_least hp))
  | some d =>
    obtain ⟨h1, h2, h3⟩ := own_span hp h hx
    have h4 : (p.codeOf c).slots ≤ (p.codeOf c).words := Nat.le_add_right _ _
    by_cases hn : c = d
    · subst hn
      omega
    · have h5 := filled_apart hp hc h1 hn
      have h6 := KCode.slots_filled (p.codeOf c)
      omega

include hp in
theorem filled_few {c : Ctx} (hc : c ∈ p.contexts) : (p.codeOf c).filled < 2 ^ 28 := by
  refine Nat.lt_of_le_of_lt ?_ (by rw [textLimit]; exact Nat.le_of_ble_eq_true rfl : 7 * textLimit + 7 < 2 ^ 28)
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · rw [p.codeOf_zero]
    exact hp.filled_main
  · rw [p.codeOf_started hb]
    exact worker_filled (hp.fitsWorker (List.mem_of_getElem? hb)).2

include hp in
theorem node_few {c : Ctx} (hc : c ∈ p.contexts) {l : Nat} (h : l ∈ (p.codeOf c).takes) :
    (p.codeOf c).words + 2 * l < 2 ^ 28 ∧ (p.codeOf c).words + 2 * l + 1 < 2 ^ 28 := by
  have h1 := (takes_in hp h hc).1
  have h2 := filled_few hp hc
  have h3 : (p.codeOf c).words + 2 * l + 1 < (p.codeOf c).filled := by
    have h4 : 2 * l + 1 < 2 * (p.codeOf c).latchEnd := times_lt h1 Nat.one_lt_two
    rw [KCode.filled, KCode.marked, Nat.add_assoc, Nat.add_assoc]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le h4 (Nat.le_add_right _ _)) _
  exact ⟨Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans h3 h2), Nat.lt_trans h3 h2⟩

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

include hp in
/-- What a line that takes a lock finds. -/
theorem lock_line (hc : c ∈ p.contexts) {l r : Nat} {on : (Extra.lock l r).on = true}
    (hs : Spot (.begin (p.giftsTo c)) (p.codeOf c) t (.more (.lock l r) on) S) :
    l ∈ (p.codeOf c).takes ∧ r = l ∧ S.mine l = none ∧ (∀ k n, S.mine k = some n → n < r) ∧ (l = 0 → S.key l = false)
        := by
  have h1 := (hp.spot hc (Regs.begin_new _) hs).1
  have h2 : ¬ (S.mine l ≠ none ∨ ¬ ∀ k n, S.mine k = some n → n < r) := h1
  refine ⟨KCode.mem_takes.mpr (KCode.mem_latched.mpr ⟨r, on, hs.line⟩), (Prog.code_held hc).lines hs.line,
    by_contra fun h => h2 (.inl h), by_contra fun h => h2 (.inr h), fun h0 => ?_⟩
  exact h0 ▸ zero_key hc hs

include hp in
/-- What a line that gives a lock back finds. -/
theorem unlock_line (hc : c ∈ p.contexts) {l : Nat} {on : (Extra.unlock l).on = true}
    (hs : Spot (.begin (p.giftsTo c)) (p.codeOf c) t (.more (.unlock l) on) S) :
    S.mine l ≠ none ∧ (∃ w, S.Leaves l w) ∧ (l = 0 → S.key l = false) := by
  have h1 := (hp.spot hc (Regs.begin_new _) hs).1
  have h2 : ¬ (S.mine l = none ∨ ∀ w, ¬ S.Leaves l w) := h1
  exact ⟨fun h => h2 (.inl h), by_contra fun h => h2 (.inr fun w hw => h ⟨w, hw⟩), fun h0 => h0 ▸ zero_key hc hs⟩

end lines

theorem sites_tail {l : Nat} (h : l ∈ (p.cast hp).locks) : (p.lockSites hp).tail l = lockWord l := if_pos h

/-- **The locks of an accepted program have what its image needs of them.** -/
theorem cast_latched : (p.cast hp).Latched (p.lockSites hp) where
  once := List.nodup_range
  opens c hc l hl := (takes_in hp hl hc).2
  under x h := ⟨(latch_top hp x h).1, (latch_top hp x h).2,
    low_word ((Nat.mul_le_mul_left 8 (Nat.le_of_lt (latch_top hp x h).2)).trans (top_low hp))⟩
  lands x h c hc := latch_lands hp x h hc
  kid x h d hd h0 := by
    obtain h1 | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp hd
    · exact absurd h1 h0
    · rw [cast_kid]
      exact latch_kid hp x h (List.getElem?_eq_some_iff.mp hb).1
  single := latch_single hp
  tail l h := ⟨sites_tail hp h, (sites_tail hp h).symm⟩
  nodes l h m := ⟨And.right, fun h1 => ⟨h, h1⟩⟩
  base c hc l h := ⟨rfl, (sites_tail hp (takes_in hp h hc).2).symm⟩
  node c hc l h := ⟨(node_few hp hc h).1, rfl⟩
  before c hc l h := ⟨(node_few hp hc h).2, rfl⟩
  first c hc l h := rfl
  keeps l b := Iff.rfl
  cells c hc a x h := by
    obtain ⟨h1, h2, rfl⟩ := cell_part h
    exact ⟨List.mem_range.mpr (lock_in hp h1 h2).1, rfl⟩
  named c hc l h h0 := by
    rw [show ((p.cast hp).img c).cell l = _ from
      part_cell (Nat.pos_of_ne_zero h0) (KCode.lt_latchEnd (KCode.mem_takes.mp h))]
    exact nofun
  locks c hc _ _ _ _ _ hs := lock_line hp hc hs
  unlocks c hc _ _ _ _ hs := unlock_line hp hc hs
  stops c hc _ _ hs l _ := (hp.spot hc (Regs.begin_new _) hs).2.2.1 l

end Gabbro.Core.Lang.M0a.OnS
