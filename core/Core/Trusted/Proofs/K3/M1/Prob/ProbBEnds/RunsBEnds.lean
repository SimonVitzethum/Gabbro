module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Rows

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B classification of `p_ends` (assignment K3-W8, continuation r4): the thread
  of context `0` asks question `0` once, takes its answer, branches on the payload to
  the stop, or to the sending loop (`take`, `send`, `jump`) at address `11`, which it
  may repeat without bound. The invariant is a phase disjunction over the program
  counter and the owed instruction; in the loop phases it remembers that a nonzero
  answer to question `0` stands in the execution (`endsBadRecv`), and the message
  register links every held answer to its event. The potential counts the ticks still
  owed on the path to the stop (at most five from the entry); in the loop the tick
  bound is discharged by the remembered nonzero answer.
-/

/-- The message register `1` of a `p_ends` thread holds nothing, or an answer to
    question `0`. -/
def endsMsg1 (t : TCtl) : Prop :=
  t.msg 1 = none ∨ ∃ j m, t.msg 1 = some (j, m) ∧ m.qid = 0

/-- The payload a `msgPayload 2 1` reads from the message register. -/
def endsPayload (t : TCtl) : Nat :=
  ((t.msg 1).elim 0 fun p => p.2.payload) % 2 ^ 64

/-- A nonzero answer to question `0` stands in the execution `x`. -/
def endsBadRecv (x : Execution) : Prop :=
  ∃ j m, x.event j = some (.recv 0 m) ∧ m.qid = 0 ∧ m.payload ≠ 0

/-- The control invariant of a thread of `p_ends` in the execution `x`: handles,
    labels-as-rel and message registers other than `1` untouched, registers outside
    the body's own at zero, every held answer linked to its event in `x`, and the phase
    (program counter, owed instruction, payload register) among the body's; the loop
    phases carry the remembered nonzero answer. -/
def endsInvX (x : Execution) (t : TCtl) : Prop :=
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, r ≠ 1 → t.msg r = none) ∧ (∀ r, r ≠ 2 → t.reg r = 0) ∧
  (∀ j m, t.msg 1 = some (j, m) → m.qid = 0 ∧ x.event j = some (.recv 0 m)) ∧
  ((t.owed = none ∧ t.pc = pEndsD.length ∧ t.reg 2 = 0 ∧ t.msg 1 = none) ∨
   (∃ p, t.owed = some p ∧ p.ins = .ask 0 ∧ t.pc = pEndsD.length + 1 ∧ t.reg 2 = 0 ∧ t.msg 1 = none) ∨
   (t.owed = none ∧ t.pc = pEndsD.length + 1 ∧ t.reg 2 = 0 ∧ t.msg 1 = none) ∨
   (∃ p, t.owed = some p ∧ p.ins = .take 1 0 ∧ t.pc = pEndsD.length + 2 ∧ t.reg 2 = 0 ∧ endsMsg1 t) ∨
   (t.owed = none ∧ t.pc = pEndsD.length + 2 ∧ t.reg 2 = 0 ∧ endsMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .msgPayload 2 1 ∧ t.pc = pEndsD.length + 3 ∧
     t.reg 2 = endsPayload t ∧ endsMsg1 t) ∨
   (t.owed = none ∧ t.pc = pEndsD.length + 3 ∧ t.reg 2 = endsPayload t ∧ endsMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .branch 2 (pEndsD.length + 5) ∧ t.pc = pEndsD.length + 5 ∧ t.reg 2 ≠ 0 ∧
     t.reg 2 = endsPayload t ∧ endsMsg1 t ∧ endsBadRecv x) ∨
   (t.owed = none ∧ t.pc = pEndsD.length + 5 ∧ t.reg 2 ≠ 0 ∧ endsMsg1 t ∧ endsBadRecv x) ∨
   (∃ p, t.owed = some p ∧ p.ins = .branch 2 (pEndsD.length + 5) ∧ t.pc = pEndsD.length + 4 ∧ t.reg 2 = 0 ∧
     endsMsg1 t) ∨
   (t.owed = none ∧ t.pc = pEndsD.length + 4 ∧ t.reg 2 = 0 ∧ endsMsg1 t) ∨
   (∃ p, t.owed = some p ∧ p.ins = .take 1 0 ∧ t.pc = pEndsD.length + 6 ∧ t.reg 2 ≠ 0 ∧
     endsMsg1 t ∧ endsBadRecv x) ∨
   (t.owed = none ∧ t.pc = pEndsD.length + 6 ∧ t.reg 2 ≠ 0 ∧ endsMsg1 t ∧ endsBadRecv x) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧ t.pc = pEndsD.length + 7 ∧
     t.reg 2 ≠ 0 ∧ endsMsg1 t ∧ endsBadRecv x) ∨
   (t.owed = none ∧ t.pc = pEndsD.length + 7 ∧ t.reg 2 ≠ 0 ∧ endsMsg1 t ∧ endsBadRecv x) ∨
   (∃ p, t.owed = some p ∧ p.ins = .jump (pEndsD.length + 5) ∧ t.pc = pEndsD.length + 5 ∧ t.reg 2 ≠ 0 ∧
     endsMsg1 t ∧ endsBadRecv x))

/-- The ticks still owed from a program counter on the path to the stop. -/
def endsPot0 (pc : Nat) : Nat :=
  match pc with
  | 6 => 5
  | 7 => 4
  | 8 => 3
  | 9 => 2
  | 10 => 1
  | 11 => 3
  | 12 => 2
  | 13 => 1
  | _ => 0

/-- The ticks still owed from a control: the path potential plus the owed tick. -/
def endsPot (t : TCtl) : Nat :=
  endsPot0 t.pc +
    (match t.owed with | none => 0 | some p => if p.ticked then 0 else 1)

/-- The starting control of a `p_ends` thread keeps the invariant, at potential `5`. -/
theorem endsInvX_init {C : Code} {c : Ctx} (hentry : C.entry c = 6) (x : Execution) :
    endsInvX x (TCtl.init C c) ∧ endsPot (TCtl.init C c) = 5 := by
  have hpc : (TCtl.init C c).pc = pEndsD.length := hentry
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro j m hjm
    simp only [TCtl.init] at hjm
    cases hjm
  · exact Or.inl ⟨rfl, hentry, rfl, rfl⟩
  · simp only [endsPot, TCtl.init, hentry, endsPot0]

/-- An event of a thread of `p_ends`: the ask of context `0`, a tick or touch of it,
    an answer to it, a transient run of it at a body address, its send, its end, or a
    crash. -/
def endsAllowedEv (c : Ctx) (e : Ev) : Prop :=
  e = .ask c 0 ∨ (∃ d rd, e = .tick c d rd) ∨ (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨ e = .crash ∨ e = .endCtx c ∨
  (∃ m, e = .send c m 0 false none ∧ m.qid = 0 ∧ m.payload = 0) ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧ pc ≤ pEndsD.length + 8

/-- The number of asks of question `0` by context `0` in an event list. -/
def askCountOf (evs : List (Nat × Ev)) : Nat :=
  (evs.filter fun p => match p.2 with | .ask c q => c == 0 && q == 0 | _ => false).length

theorem askCountOf_cons_ask {i : Nat} {evs : List (Nat × Ev)} :
    askCountOf ((i, .ask 0 0) :: evs) = askCountOf evs + 1 := by
  simp only [askCountOf, List.filter_cons,
    show ((0 : Nat) == 0 && (0 : Nat) == 0) = true from rfl, ↓reduceIte,
    List.length_cons]

theorem askCountOf_cons_notask {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (he : ∀ c q, e ≠ .ask c q ∨ c ≠ 0 ∨ q ≠ 0) :
    askCountOf ((i, e) :: evs) = askCountOf evs := by
  simp only [askCountOf, List.filter_cons, List.length_cons]
  cases e with
  | ask c q =>
    have hf : (c == 0 && q == 0) = false := by
      obtain (h | h | h) := he c q
      · exact absurd rfl h
      · cases hc : c == 0 with
        | false => simp only [hc, Bool.false_and]
        | true => simp only [beq_iff_eq] at hc; exact absurd hc h
      · cases hc : q == 0 with
        | false => simp only [hc, Bool.and_false]
        | true => simp only [beq_iff_eq] at hc; exact absurd hc h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

end Gabbro.Core.Goal.M1.ProbB
