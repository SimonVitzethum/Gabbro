module

public import Core.Trusted.Proofs.Memory.Found
public import Core.Katalog.Rows.LibAB.Link
public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Code

/-
  libAB: the tool for the protocols of the devices. A protocol of a device is a statement about how control
  moves through its code: a block of addresses is entered only from one address (`entersOnlyFrom`). The
  check is one Boolean over the program; `enters_only_from` turns it into a statement about every step of
  machine A: a context whose control is outside the block and inside the device code moves into the block
  only from that address. It holds for the device placed at any address `o` of the linked code, since its
  jump targets move with it. So a step guarded by a test (a send only after the request flag was read
  nonzero) and a publication preceded by its data (a release store reached only through the store of the
  data before it) are statements about runs, read off the code.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- After the instruction the next one at the following address may run. -/
def Instr.fallsThrough : Instr → Bool
  | .jump _ => false
  | .stop => false
  | _ => true

/-- The control after an instruction is the next address (and the instruction falls through), its target,
    the same address, or the step ends the context (a stop: its cleared control runs no more). -/
theorem exec_pc {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {i : Instr} {r : Option Step} {l' : Ctl}
    (h : Exec hw s c l d tl i r l') :
    (l'.pc = l.pc + 1 ∧ Instr.fallsThrough i = true) ∨ Instr.target i = some l'.pc ∨ l'.pc = l.pc ∨
      ∃ lb, r = some (.endCtx c lb) := by
  cases h <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inl ⟨congrArg (· + 1) Ctl.found_pc, rfl⟩ |
    exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

/-- Control enters the addresses `lo … hi` of `is` from outside only from the addresses `bs`: no instruction
    outside the block other than those at `bs` jumps or branches into it, and the one before `lo` falls
    through into it only if it is at one of `bs`. -/
def entersOnlyFrom (is : List Instr) (lo hi : Nat) (bs : List Nat) : Bool :=
  allAt is fun a i =>
    (decide (lo ≤ a) && decide (a ≤ hi)) || bs.contains a ||
      ((match Instr.target i with
        | some t => !(decide (lo ≤ t) && decide (t ≤ hi))
        | none => true) &&
       (!decide (a + 1 = lo) || !Instr.fallsThrough i))

theorem shift_target (o : Nat) (i : Instr) : Instr.target (Instr.shift o i) = (Instr.target i).map (· + o) := by
  cases i <;> rfl

theorem shift_fallsThrough (o : Nat) (i : Instr) : Instr.fallsThrough (Instr.shift o i) = Instr.fallsThrough i := by
  cases i <;> rfl

/-- A step of a context in the device code `is`, placed at address `o` of `code`, that moves control from
    outside the block `lo … hi` into it and does not end the context starts at one of the addresses `bs`. -/
theorem enters_only_from {is : List Instr} {lo hi : Nat} {bs : List Nat} (hc : entersOnlyFrom is lo hi bs = true)
    {code : Code} {o : Nat} (hcode : ∀ a, code.instr (a + o) = (is[a]?).map (Instr.shift o))
    {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {i : Instr} {r : Option Step} {l' : Ctl}
    (hpc : o ≤ l.pc) (hins : code.instr l.pc = some i) (hx : Exec hw s c l d tl i r l')
    (hend : ∀ lb, r ≠ some (.endCtx c lb)) (hout : ¬ (lo + o ≤ l.pc ∧ l.pc ≤ hi + o))
    (hin : lo + o ≤ l'.pc ∧ l'.pc ≤ hi + o) :
    ∃ b, b ∈ bs ∧ l.pc = b + o := by
  obtain ⟨a, ha⟩ : ∃ a, l.pc = a + o := ⟨l.pc - o, by omega⟩
  rw [ha] at hins hout ⊢
  rw [hcode a] at hins
  cases hia : is[a]? with
  | none => rw [hia] at hins; cases hins
  | some i0 =>
    rw [hia] at hins
    have hi0 : i = Instr.shift o i0 := (Option.some.inj hins).symm
    have hk := allAt_spec hc hia
    have hnot : (decide (lo ≤ a) && decide (a ≤ hi)) = false := by
      cases h1 : decide (lo ≤ a) <;> cases h2 : decide (a ≤ hi)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨by have := decide_eq_true_iff.mp h1; omega, by have := decide_eq_true_iff.mp h2; omega⟩ hout
    rw [hnot, Bool.false_or] at hk
    cases hab : bs.contains a with
    | true => exact ⟨a, List.contains_iff_mem.mp hab, rfl⟩
    | false =>
      exfalso
      rw [hab, Bool.false_or, Bool.and_eq_true] at hk
      obtain ⟨htg, hft⟩ := hk
      rcases exec_pc hx with ⟨hp, hf⟩ | ht | hp | ⟨lb, hr⟩
      · rw [hi0, shift_fallsThrough] at hf
        rw [hf, Bool.not_true, Bool.or_false, Bool.not_eq_true', decide_eq_false_iff_not] at hft
        rw [hp, ha] at hin
        exact hft (by omega)
      · rw [hi0, shift_target] at ht
        cases htt : Instr.target i0 with
        | none => rw [htt] at ht; cases ht
        | some t =>
          rw [htt] at ht htg
          have hpt : t + o = l'.pc := Option.some.inj ht
          have h1 : decide (lo ≤ t) = true := decide_eq_true (by omega)
          have h2 : decide (t ≤ hi) = true := decide_eq_true (by omega)
          change (!(decide (lo ≤ t) && decide (t ≤ hi))) = true at htg
          rw [h1, h2] at htg
          cases htg
      · rw [hp, ha] at hin
        exact hout hin
      · exact hend lb hr

/-- Two instructions are of the same kind (the same constructor). -/
def sameKind (j i : Instr) : Bool := i.ctorIdx == j.ctorIdx

/-- The instructions with property `P` stand only at the addresses `as`. -/
def onlyAt (is : List Instr) (P : Instr → Bool) (as : List Nat) : Bool :=
  allAt is fun a i => !P i || as.contains a

/-- What `onlyAt` checks: an instruction with property `P` stands at one of the addresses `as`. -/
theorem only_at {is : List Instr} {P : Instr → Bool} {as : List Nat} (hc : onlyAt is P as = true)
    {a : Nat} {i : Instr} (hi : is[a]? = some i) (hp : P i = true) : a ∈ as := by
  have hk := allAt_spec hc hi
  rw [hp, Bool.not_true, Bool.false_or] at hk
  exact List.contains_iff_mem.mp hk

/-- The device code `is` placed at address zero as code of its own. -/
theorem ofList_placed (is : List Instr) (entry : Ctx → Nat) :
    ∀ a, (Code.ofList is entry).instr (a + 0) = (is[a]?).map (Instr.shift 0) := by
  intro a
  cases h : is[a]? with
  | none => exact h
  | some i =>
    show is[a + 0]? = some (Instr.shift 0 i)
    rw [Nat.add_zero, h]
    cases i <;> rfl

end Gabbro.Core.LibAB
