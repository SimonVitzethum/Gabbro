module

public import Core.Trusted.Runs.Registers
public import Core.Trusted.Runs.CodeTransient

/-
  Bounds on what the registers of a text may hold: how far a number may depend on a secret answer, what label a taken
  message has at most, and which number a register is known to hold. A text keeps to them (`Code.Levelled`) by its
  shape: no run is mentioned.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The label of a value, where it is bounded, is at most `b`: `none` bounds nothing. -/
def Under : Option Nat → Option Nat → Prop
  | _, none => True
  | some a, some b => Flows a b
  | none, some _ => False

/-- What is bounded by `b` may be a secret to an observer at `ℓ`. -/
def Above (ℓ : Nat) : Option Nat → Prop
  | none => True
  | some b => ¬ Flows b ℓ

/-- Both bounds together. -/
def joinBound : Option Nat → Option Nat → Option Nat
  | some a, some b => some (joinLabel a b)
  | _, _ => none

/-- What a text knows of the registers of a context at one address: the label of the secrets a number register may
    depend on, the label of the message a message register may hold, and the number a register holds. -/
structure Bound where
  num : Reg → Option Nat
  msg : Reg → Option Nat
  val : Reg → Option Nat

/-- The registers `ws` were written with numbers no secret moves. -/
def Bound.wrote (L : Bound) (ws : List Reg) : Bound :=
  { L with num := fun r => if r ∈ ws then some 0 else L.num r, val := fun r => if r ∈ ws then none else L.val r }

/-- The register `r` was written with a number bounded by `b`, known where `v` says so. -/
def Bound.set (L : Bound) (r : Reg) (b v : Option Nat) : Bound :=
  { L with num := upd L.num r b, val := upd L.val r v }

/-- What holds behind an instruction. -/
def Bound.after (decl : Decl) (L : Bound) : Instr → Bound
  | .const r n => L.set r (some 0) (some (n % 2 ^ 64))
  | .arith _ r a b => L.set r (joinBound (L.num a) (L.num b)) none
  | .msgPayload r m => L.set r (L.msg m) none
  | .take m q => { L with msg := upd L.msg m ((L.val q).map decl.qlabel) }
  | .stop | .switchDomain _ => { L with val := fun _ => none }
  | i => L.wrote i.flow.1

/-- No secret moves the number in `r`. -/
def Bound.Pub (L : Bound) (r : Reg) : Prop := L.num r = some 0

/-- What an instruction asks of the registers it reads: only an arithmetic instruction whose time does not follow its
    operands computes on a secret, and only a send passes one on, on a channel that may carry it. -/
def Bound.Opens (decl : Decl) (L : Bound) : Instr → Prop
  | .arith o _ a b => (o ≠ .div ∧ o ≠ .mod) ∨ (L.Pub a ∧ L.Pub b)
  | .send q p _ ch _ auth => L.Pub q ∧ Under (L.num p) (some (decl.channelLevel ch)) ∧ auth = none
  | .store k off v o ty w auth => (∀ r ∈ (Instr.store k off v o ty w auth).flow.2.1, L.Pub r) ∧ auth = none
  | .grant k dst auth => L.Pub dst ∧ auth = none
  | .crypto _ _ _ algo => algo = none
  | i => ∀ r ∈ i.flow.2.1, L.Pub r

/-- `L` knows all that `L'` knows. -/
structure Bound.Le (L L' : Bound) : Prop where
  num : ∀ r, Under (L.num r) (L'.num r)
  msg : ∀ r, Under (L.msg r) (L'.msg r)
  val : ∀ r v, L'.val r = some v → L.val r = some v

/-- A text keeps to the bounds `Γ` of its addresses: each instruction asks no more than what is known there, and what
    is known behind it holds wherever it goes on, straight on past it too, as a transient run may pass it. A start
    leaves anything in a register. -/
structure Code.Levelled (code : Code) (decl : Decl) (Γ : Nat → Bound) : Prop where
  opens : ∀ pc i, code.instr pc = some i → (Γ pc).Opens decl i
  goes : ∀ pc i q, code.instr pc = some i → q ∈ i.succs pc ∨ q = pc + 1 → ((Γ pc).after decl i).Le (Γ q)
  starts : ∀ c r, (Γ (code.entry c)).msg r = none ∧ (Γ (code.entry c)).val r = none

variable {ℓ : Nat} {decl : Decl} {L : Bound}

theorem flows_zero (ℓ : Nat) : Flows 0 ℓ := Nat.zero_and ℓ

theorem Flows.through {a b c : Nat} (h : Flows a b) (h' : Flows b c) : Flows a c := by
  unfold Flows at *
  rw [← h, Nat.and_assoc, h']

theorem flows_join {a b ℓ : Nat} : Flows (joinLabel a b) ℓ ↔ Flows a ℓ ∧ Flows b ℓ := by
  constructor
  · intro h
    have h1 : ∀ i, ((a.testBit i || b.testBit i) && ℓ.testBit i) = (a.testBit i || b.testBit i) := fun i => by
      rw [← Nat.testBit_or, ← Nat.testBit_and]
      exact congrArg (·.testBit i) h
    refine ⟨Nat.eq_of_testBit_eq fun i => ?_, Nat.eq_of_testBit_eq fun i => ?_⟩ <;> rw [Nat.testBit_and] <;>
      have h2 := h1 i <;> revert h2 <;> cases a.testBit i <;> cases b.testBit i <;> cases ℓ.testBit i <;> decide
  · rintro ⟨h, h'⟩
    show (a ||| b) &&& ℓ = a ||| b
    rw [Nat.and_or_distrib_right, h, h']

theorem Above.mono {a b : Option Nat} (h : Under a b) (ha : Above ℓ a) : Above ℓ b := by
  cases b with
  | none => trivial
  | some b => cases a with
    | none => exact h.elim
    | some a => exact fun hb => ha (Flows.through h hb)

theorem Bound.Pub.not_above {r : Reg} (h : L.Pub r) : ¬ Above ℓ (L.num r) := by
  rw [h]
  exact fun h1 => h1 (flows_zero ℓ)

theorem not_above_join {a b : Option Nat} (h : ¬ Above ℓ (joinBound a b)) : ¬ Above ℓ a ∧ ¬ Above ℓ b := by
  cases a with
  | none => exact (h trivial).elim
  | some a => cases b with
    | none => exact (h trivial).elim
    | some b =>
      have h1 := flows_join.mp (Classical.not_not.mp h)
      exact ⟨fun h2 => h2 h1.1, fun h2 => h2 h1.2⟩

theorem Bound.Le.refl : L.Le L := by
  have h : ∀ a : Option Nat, Under a a := fun a => by
    cases a with
    | none => trivial
    | some a => exact Nat.and_self a
  exact ⟨fun _ => h _, fun _ => h _, fun _ _ h => h⟩

end Gabbro.Core.Ref
