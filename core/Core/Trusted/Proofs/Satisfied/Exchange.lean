module

public import Core.Trusted.Proofs.Code
public import Core.Trusted.Proofs.Axiomatic.Constructions
public import Core.Trusted.Proofs.Memory.Found
public import Core.Trusted.Proofs.Platform.Locked

/-
  The rules of an exchange are inhabited over A, B and S: in a cell of label zero it is made where it finds the expected
  number, it fails on another one, and a weak one fails by a choice of the hardware where it would have been made.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Exchange in the word handle `0` names: expected in register `4`, new in `2`, what it finds goes to `3`. -/
def exchangeIn (weak : Bool) : Instr := .rmw (.cas 4 weak) 3 0 1 2 .sc 0 1

theorem exchangeIn_open (weak : Bool) : (exchangeIn weak).ExchangeOpen 0 0 := ⟨rfl, fun _ => rfl⟩

/-- A state with one cell of one word, which is zero. -/
def oneWord : State :=
  { State.empty (fun _ => 0) none with
    cells := fun b => if b = 0 then some ⟨1, 0, 0, 0, .data, 0, .live, fun _ => some (0, 1), false⟩ else none }

/-- The control before the exchange: `expected` in register `4`, seven in `2`. -/
def beforeExchange (expected : Nat) : Ctl :=
  { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with
    reg := fun r => if r = 4 then expected else if r = 2 then 7 else 0
    cap := fun _ => ⟨0, 0, true⟩ }

/-- An exchange over A is made and writes the new number, and it fails on another number and writes nothing. -/
theorem Exec.exchange_erfuellbar (hw : Hw) (weak : Bool) : ∃ (e₁ e₂ : Event) (l₁ l₂ : Ctl),
    cellLabel oneWord ⟨0, 0, true⟩ = 0 ∧
    Exec hw oneWord 0 (beforeExchange 0) 0 [] (exchangeIn weak) (some (.access 0 ⟨0, 0, true⟩ e₁ none 0)) l₁ ∧
      e₁.kind = .rmw ∧ e₁.value = 7 ∧ l₁.reg 4 = 1 ∧
    Exec hw oneWord 0 (beforeExchange 1) 0 [] (exchangeIn weak) (some (.access 0 ⟨0, 0, true⟩ e₂ none 0)) l₂ ∧
      e₂.kind = .read ∧ e₂.exch.isSome = true ∧ l₂.reg 3 = 0 ∧ l₂.reg 4 = 0 :=
  ⟨_, _, _, _, rfl, .rmw (.cas 4 weak) 3 0 1 2 .sc 0 1 7 rfl, rfl, rfl, rfl,
    .rmwFail (.cas 4 weak) 3 0 1 2 .sc 0 1 false rfl, rfl, rfl, rfl, rfl⟩

/-- A weak exchange over A that finds the expected number may fail all the same. -/
theorem Exec.weakExchange_erfuellbar (hw : Hw) : ∃ (e : Event) (l : Ctl),
    Exec hw oneWord 0 (beforeExchange 0) 0 [] (exchangeIn true) (some (.access 0 ⟨0, 0, true⟩ e none 0)) l ∧
      (Step.access 0 ⟨0, 0, true⟩ e none 0).refused = true ∧ l.reg 4 = 0 :=
  ⟨_, _, .rmwFail (.cas 4 true) 3 0 1 2 .sc 0 1 true rfl, rfl, rfl⟩

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An execution whose first event makes a cell of one word. -/
def oneCell : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0] fun _ => 0

/-- As A's `beforeExchange`. -/
def TCtl.beforeExchange (expected : Nat) : TCtl :=
  { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with
    reg := fun r => if r = 4 then expected else if r = 2 then 7 else 0
    cap := fun _ => ⟨0, 0, true⟩ }

theorem oneCell_label : oneCell.CellLabel 1 ⟨0, 0, true⟩ 0 :=
  .inl ⟨0, 1, 0, .data, 0, .live, Nat.one_pos, .inl ⟨0, 0, _, _, rfl⟩, rfl, nofun⟩

theorem oneCell_reads : ReadValue oneCell 0 (some 0) 0 :=
  .inr (.inl ⟨.inl ⟨0, 0, 1, 0, 0, 0, .data, 0, 0, _, _, rfl⟩, rfl⟩)

/-- An exchange over B is made and writes the new number, and it fails on another number and writes nothing. -/
theorem Emits.exchange_erfuellbar (hw : Hw) (dur : Instr → Nat) (weak : Bool) : ∃ (e₁ e₂ : Event) (t₁ t₂ : TCtl),
    oneCell.CellLabel 1 ⟨0, 0, true⟩ 0 ∧
    Emits oneCell hw dur 0 1 (.beforeExchange 0) (exchangeIn weak)
        (.access ⟨0, 0, true⟩ e₁ none (dur (exchangeIn weak))) t₁ ∧
      e₁.kind = .rmw ∧ e₁.value = 7 ∧ t₁.reg 4 = 1 ∧
    Emits oneCell hw dur 0 1 (.beforeExchange 1) (exchangeIn weak)
        (.access ⟨0, 0, true⟩ e₂ none (dur (exchangeIn weak))) t₂ ∧
      e₂.kind = .read ∧ e₂.exch.isSome = true ∧ t₂.reg 3 = 0 ∧ t₂.reg 4 = 0 :=
  ⟨_, _, _, _, oneCell_label,
    .rmw (.cas 4 weak) 3 0 1 2 .sc 0 1 (some 0) 0 0 none 0 7 oneCell_reads (fun _ h => by cases h; exact Nat.one_pos)
      oneCell_label ((if_pos rfl).mpr rfl) (fun h => absurd rfl h) rfl, rfl, rfl, rfl,
    .rmwFail (.cas 4 weak) 3 0 1 2 .sc 0 1 (some 0) 0 0 false oneCell_reads (fun _ h => by cases h; exact Nat.one_pos)
      oneCell_label rfl, rfl, rfl, rfl, rfl⟩

/-- A weak exchange over B that finds the expected number may fail all the same. -/
theorem Emits.weakExchange_erfuellbar (hw : Hw) (dur : Instr → Nat) : ∃ (e : Event) (t : TCtl),
    Emits oneCell hw dur 0 1 (.beforeExchange 0) (exchangeIn true)
        (.access ⟨0, 0, true⟩ e none (dur (exchangeIn true))) t ∧
      (Ev.access ⟨0, 0, true⟩ e none 0).refused = true ∧ t.reg 4 = 0 :=
  ⟨_, _, .rmwFail (.cas 4 true) 3 0 1 2 .sc 0 1 (some 0) 0 0 true oneCell_reads
    (fun _ h => by cases h; exact Nat.one_pos) oneCell_label rfl, rfl, rfl⟩

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.S

/-- Every locked instruction of S runs from every thread whose buffer is empty, whatever flags it leaves free. -/
theorem Exec.locked_erfuellbar (hw : SHw) (start : Nat) (m : Bytes) (t : Thread) (h : t.buf = []) (l : LockOp) (o : Mem)
    (r : GReg) (free : Flags) : ∃ t' m', Exec hw start m t (.locked l o r) t' m' ∧ t'.rip = t.rip + 1 :=
  ⟨_, _, .locked l o r free h, Thread.locked_rip⟩

end Gabbro.Core.S
