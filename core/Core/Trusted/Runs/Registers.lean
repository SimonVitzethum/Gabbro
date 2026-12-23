module

public import Core.Trusted.Runs.Forms

/-
  Whether an instruction has an effect beyond the registers it reads and writes (`Instr.flow`); and the rule that a text
  writes every register before it reads it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The instruction has an effect beyond its registers: it reaches memory, a handle, a lock, a context or the
    outside. -/
def Instr.effect : Instr → Bool
  | .const .. | .arith .. | .jump _ | .branch .. | .take .. | .pick .. | .clock _ | .ctEq .. | .assert _
  | .msgPayload .. | .msgPresent .. | .hash .. | .fence _ | .flushTiming | .mark _ | .require _ | .load .. => false
  | _ => true

/-- Address `pc` is reached from an entry with the number registers `D` and the handle registers `K` not written since:
    along every way an instruction goes on, and straight on past it, as a transient run may pass a jump, a lock or a
    stop. A start and a crash leave anything in a register, so at an entry none is written. -/
inductive Code.Unwritten (code : Code) : (Reg → Prop) → (Reg → Prop) → Nat → Prop where
  | entry (c : Ctx) : code.Unwritten (fun _ => True) (fun _ => True) (code.entry c)
  | next {D K : Reg → Prop} {pc q : Nat} {i : Instr} : code.Unwritten D K pc → code.instr pc = some i →
      q ∈ i.succs pc ∨ q = pc + 1 →
      code.Unwritten (fun r => D r ∧ r ∉ i.flow.1) (fun k => K k ∧ k ∉ i.flow.2.2.1) q

/-- The text writes every register before it reads it, on every way through it, those of transient runs included: what a
    loader or a crash left in a register reaches no instruction. -/
def Code.WritesFirst (code : Code) : Prop :=
  ∀ D K pc i, code.Unwritten D K pc → code.instr pc = some i →
    (∀ r ∈ i.flow.2.1, ¬ D r) ∧ ∀ k ∈ i.flow.2.2.2, ¬ K k

end Gabbro.Core.Ref
