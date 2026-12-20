module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Rows

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B classification of `p_term` (assignment K3-W8): the thread of context `0`
  in a crash-free execution follows the ask, the three constants and the counting
  loop (`take`, `msgPayload`, branch, add, sub, branch, at most ten rounds) to the
  stop, with at most sixty-five ticks; every other context does nothing but crash.
  The invariant is a phase disjunction over the program counter, the owed tick and
  touch, and the counter registers, with the potential `termPot` counting the ticks
  still owed on the longest path; the classification is by induction on the `Thread`
  derivation, as for the family in `M1/FamB/RunsB.lean`.
-/

/-- The ticks of context `0` in an event list. -/
def ticksOf (evs : List (Nat × Ev)) : Nat :=
  (evs.filter fun p => match p.2 with | .tick c _ _ => c == 0 | _ => false).length

theorem ticksOf_cons_tick {i d : Nat} {rd : Bool} {evs : List (Nat × Ev)} :
    ticksOf ((i, .tick 0 d rd) :: evs) = ticksOf evs + 1 := by
  simp only [ticksOf, List.filter_cons, List.length_cons]
  rfl

theorem ticksOf_cons_notick {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (he : ∀ d rd, e ≠ .tick 0 d rd) :
    ticksOf ((i, e) :: evs) = ticksOf evs := by
  simp only [ticksOf, List.filter_cons, List.length_cons]
  cases e with
  | tick c d rd =>
    have hc : c ≠ 0 := by
      intro hh
      apply he d rd
      rw [hh]
    simp only [Ev.tick, hc, beq_iff_eq, ↓reduceIte, List.length_cons]
  | _ => rfl

/-- The message register `1` of a `p_term` thread holds nothing, or an answer to
    question `0`. -/
def termMsg1 (t : TCtl) : Prop :=
  t.msg 1 = none ∨ ∃ j m, t.msg 1 = some (j, m) ∧ m.qid = 0

/-- The payload a `msgPayload 2 1` reads from the message register. -/
def termPayload (t : TCtl) : Nat :=
  ((t.msg 1).elim 0 fun p => p.2.payload) % 2 ^ 64

/-- The control invariant of a thread of `p_term`: handles, labels-as-rel and message
    registers other than `1` untouched, registers outside the body's own at zero, and
    the phase (program counter, owed instruction, counter values) among the body's. -/
def termInv (t : TCtl) : Prop :=
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, r ≠ 1 → t.msg r = none) ∧
  (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → t.reg r = 0) ∧
  (t.reg 4 = 10 ∨ t.pc ≤ pTermD.length + 3) ∧
  ((t.owed = none ∧ t.pc = pTermD.length ∧ (∀ r, t.reg r = 0) ∧ t.msg 1 = none) ∨
   (∃ p, t.owed = some p ∧ p.ins = .ask 0 ∧ t.pc = pTermD.length + 1 ∧ (∀ r, t.reg r = 0) ∧
     t.msg 1 = none) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 1 ∧ (∀ r, t.reg r = 0) ∧ t.msg 1 = none) ∨
   (∃ p, t.owed = some p ∧ p.ins = .const 3 0 ∧ t.pc = pTermD.length + 2 ∧ (∀ r, t.reg r = 0) ∧
     t.msg 1 = none) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 2 ∧ (∀ r, t.reg r = 0) ∧ t.msg 1 = none) ∨
   (∃ p, t.owed = some p ∧ p.ins = .const 4 10 ∧ t.pc = pTermD.length + 3 ∧ t.reg 3 = 0 ∧
     t.reg 4 = 10 ∧ t.reg 2 = 0 ∧ t.reg 5 = 0 ∧ t.reg 6 = 0 ∧ t.msg 1 = none) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 3 ∧ t.reg 3 = 0 ∧ t.reg 4 = 10 ∧ t.reg 2 = 0 ∧
     t.reg 5 = 0 ∧ t.reg 6 = 0 ∧ t.msg 1 = none) ∨
   (∃ p, t.owed = some p ∧ p.ins = .const 5 1 ∧ t.pc = pTermD.length + 4 ∧ t.reg 3 = 0 ∧
     t.reg 4 = 10 ∧ t.reg 5 = 1 ∧ t.reg 2 = 0 ∧ t.reg 6 = 0 ∧ t.msg 1 = none) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 4 ∧ t.reg 3 < 10 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧
     t.reg 2 = 0 ∧ termMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .take 1 0 ∧ t.pc = pTermD.length + 5 ∧ t.reg 3 < 10 ∧
     t.reg 4 = 10 ∧ t.reg 5 = 1 ∧ t.reg 2 = 0 ∧ termMsg1 t) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 5 ∧ t.reg 3 < 10 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧
     t.reg 2 = 0 ∧ termMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .msgPayload 2 1 ∧ t.pc = pTermD.length + 6 ∧ t.reg 3 < 10 ∧
     t.reg 4 = 10 ∧ t.reg 5 = 1 ∧ t.reg 2 = termPayload t ∧ termMsg1 t) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 6 ∧ t.reg 3 < 10 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧
     t.reg 2 = termPayload t ∧ termMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .branch 2 (pTermD.length + 10) ∧ t.pc = pTermD.length + 7 ∧ t.reg 3 < 10 ∧
     t.reg 4 = 10 ∧ t.reg 5 = 1 ∧ t.reg 2 = 0 ∧ termMsg1 t) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 7 ∧ t.reg 3 < 10 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧
     t.reg 2 = 0 ∧ termMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .branch 2 (pTermD.length + 10) ∧ t.pc = pTermD.length + 10 ∧ t.reg 2 ≠ 0 ∧
     t.reg 3 < 10 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧ termMsg1 t) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 10 ∧ t.reg 2 ≠ 0 ∧ t.reg 3 < 10 ∧ t.reg 4 = 10 ∧
     t.reg 5 = 1 ∧ termMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .arith .add 3 3 5 ∧ t.pc = pTermD.length + 8 ∧
     t.reg 3 ≤ 10 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧ t.reg 2 = 0 ∧ termMsg1 t) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 8 ∧ t.reg 3 ≤ 10 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧
     t.reg 2 = 0 ∧ termMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .arith .sub 6 4 3 ∧ t.pc = pTermD.length + 9 ∧
     t.reg 6 = 10 - t.reg 3 ∧ t.reg 3 ≤ 10 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧
     t.reg 2 = 0 ∧ termMsg1 t) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 9 ∧ t.reg 6 = 10 - t.reg 3 ∧ t.reg 3 ≤ 10 ∧
     t.reg 4 = 10 ∧ t.reg 5 = 1 ∧ t.reg 2 = 0 ∧ termMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .branch 6 (pTermD.length + 4) ∧ t.pc = pTermD.length + 4 ∧ t.reg 6 ≠ 0 ∧
     t.reg 3 < 10 ∧ t.reg 6 = 10 - t.reg 3 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧
     t.reg 2 = 0 ∧ termMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .branch 6 (pTermD.length + 4) ∧ t.pc = pTermD.length + 10 ∧ t.reg 6 = 0 ∧
     t.reg 3 = 10 ∧ t.reg 4 = 10 ∧ t.reg 5 = 1 ∧ t.reg 2 = 0 ∧ termMsg1 t) ∨
   (t.owed = none ∧ t.pc = pTermD.length + 10 ∧ t.reg 6 = 0 ∧ t.reg 3 = 10 ∧ t.reg 4 = 10 ∧
     t.reg 5 = 1 ∧ t.reg 2 = 0 ∧ termMsg1 t))

/-- The ticks still owed from a program counter with counter `k`. -/
def termPot0 (pc k : Nat) : Nat :=
  match pc with
  | 7 => 65
  | 8 => 64
  | 9 => 63
  | 10 => 62
  | 11 => 6 * (10 - k) + 1
  | 12 => 6 * (10 - k)
  | 13 => 6 * (10 - k) - 1
  | 14 => 6 * (10 - k) - 2
  | 15 => 6 * (10 - k) + 3
  | 16 => 6 * (10 - k) + 2
  | 17 => 1
  | _ => 0

/-- The ticks still owed from a control: the counter potential plus the owed tick. -/
def termPot (t : TCtl) : Nat :=
  termPot0 t.pc (t.reg 3) +
    (match t.owed with | none => 0 | some p => if p.ticked then 0 else 1)

/-- The starting control of a `p_term` thread keeps the invariant, at potential `65`. -/
theorem termInv_init {C : Code} {c : Ctx} (hentry : C.entry c = 7) :
    termInv (TCtl.init C c) ∧ termPot (TCtl.init C c) = 65 := by
  have hpc : (TCtl.init C c).pc = pTermD.length := hentry
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    Or.inr (by rw [hpc]; omega), ?_⟩, ?_⟩
  · exact Or.inl ⟨rfl, hentry, fun _ => rfl, rfl⟩
  · simp only [termPot, TCtl.init, hentry, termPot0]

/-- An event of a thread of `p_term`: the ask of context `0`, a tick or touch of it,
    an answer to it, a transient run of it at a body address, its end, or a crash. -/
def termAllowedEv (c : Ctx) (e : Ev) : Prop :=
  e = .ask c 0 ∨ (∃ d rd, e = .tick c d rd) ∨ (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨ e = .crash ∨ e = .endCtx c ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧ pc ≤ pTermD.length + 10

/-- Ten is below a word. -/
theorem ten_lt_two_pow : (10 : Nat) < 2 ^ 64 := by
  have h1 : (10 : Nat) < 2 ^ 4 := by omega
  have h2 : (2 : Nat) ^ 4 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Six times a positive remainder is at least six (the counter bound of `p_term`). -/
theorem six_le_mul_sub {a : Nat} (h : a < 10) : 6 ≤ 6 * (10 - a) :=
  Nat.mul_le_mul_left 6 (Nat.sub_pos_of_lt h)

/-- The `msgPayload` potential step. -/
theorem sub1_add_one_le {x : Nat} (h : 6 ≤ x) : x - 1 + 1 ≤ x :=
  le_of_eq (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right 1 5) h))

/-- The branch-taken-to-stop potential step. -/
theorem two_le_sub_one {x : Nat} (h : 6 ≤ x) : 2 ≤ x - 1 :=
  Nat.le_sub_of_add_le (Nat.le_trans (show (2 : Nat) + 1 ≤ 6 from Nat.le_add_right 3 3) h)

/-- The branch-next potential step. -/
theorem sub_two_add_one_le {x : Nat} (h : 6 ≤ x) : x - 2 + 1 ≤ x - 1 := by
  apply Nat.le_sub_of_add_le
  have heq : (x - 2 + 1) + 1 = x := by
    rw [Nat.add_assoc]
    exact Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right 2 4) h)
  exact le_of_eq heq

/-- The add potential step: one fewer round remains after the counter increments. -/
theorem add_pot_aux {a : Nat} (h : a < 10) :
    6 * (10 - (a + 1)) + 3 + 1 ≤ 6 * (10 - a) - 2 := by
  have h10a : 10 - a = (10 - (a + 1)) + 1 := by
    rw [← Nat.sub_sub 10 a 1]
    exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt h)).symm
  rw [h10a, mul_add]
  apply Nat.le_sub_of_add_le
  rw [Nat.add_assoc (6 * (10 - (a + 1)) + 3) 1 2, Nat.add_assoc (6 * (10 - (a + 1))) 3 (1 + 2)]

end Gabbro.Core.Goal.M1.ProbB
