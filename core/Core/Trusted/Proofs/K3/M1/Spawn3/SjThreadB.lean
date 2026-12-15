module

public import Core.Trusted.Proofs.K3.M1.Spawn2.RunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B thread classification at `p_spawnjoin` (assignment K3-W6), by induction on the
  `Thread` derivations, building on the control invariant `SjBInv0` of `Spawn2/RunsB.lean`:
  a context other than `1` starts at address `1` and runs the context-`0` shape
  (`const 1; send; spawn 1; send; join 1; send; jump` into its sending tail), and context `1`
  starts at its `stop` at address `8` and only ends (with the tick and touch its stop owes,
  answers, transient runs and crashes). The instruction table is a hypothesis on the code, so
  the classification is over any code with the `p_spawnjoin` shape.
-/

/-- The instruction table of the `p_spawnjoin` shape, as a hypothesis on a code. -/
def SjInstrTable (C : Code) : Prop :=
  ∀ pc i, C.instr pc = some i →
    (pc = 1 ∧ i = .const 0 1) ∨ (pc = 2 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 3 ∧ i = .spawn 0 0) ∨ (pc = 4 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 5 ∧ i = .join 0) ∨ (pc = 6 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 7 ∧ i = .jump 9) ∨ (pc = 8 ∧ i = .stop) ∨
    (pc = 9 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 10 ∧ i = .jump 9)

/-- The starting control of a context entering at `1` keeps `SjBInv0`. -/
theorem sjBInv0_init_gen {C : Code} {c : Ctx} (hentry : C.entry c = 1) :
    SjBInv0 (TCtl.init C c) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, Or.inl ⟨rfl, Or.inl hentry⟩⟩
  intro r'
  show (0 : Nat) = if r' = 0 ∧ ((TCtl.init C c).pc = 2 ∨ (TCtl.init C c).pc = 3 ∨
      (TCtl.init C c).pc = 4 ∨ (TCtl.init C c).pc = 5 ∨ (TCtl.init C c).pc = 6 ∨
      (TCtl.init C c).pc = 7 ∨ (TCtl.init C c).pc = 9 ∨ (TCtl.init C c).pc = 10) then 1 else 0
  rw [if_neg (by intro hh; have hpc1 : (TCtl.init C c).pc = 1 := hentry
    rw [hpc1] at hh
    rcases hh.2 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega)]

/-- The control invariant of a context-`1`-shaped thread of `p_spawnjoin`: every register,
    label, flag, handle and message register is empty and zero, no open branch, the program
    counter stands at the `stop` at address `8`, and nothing is owed. -/
def SjBInv1 (t : TCtl) : Prop :=
  (∀ r, t.reg r = 0) ∧ (∀ r, t.lab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧
  (∀ r, t.msg r = none) ∧ (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧ t.pc = 8 ∧ t.owed = none

/-- An event of a context-`1`-shaped thread of `p_spawnjoin`: its end, the tick and touch its
    stop owes, an answer, a crash, or a transient run at its stop. -/
def SjAllowedB1Ev (c : Ctx) (e : Ev) : Prop :=
  e = .endCtx c ∨ (∃ d rd, e = .tick c d rd) ∨ (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨ e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧ pc = 8

/-- The starting control of a context entering at `8` keeps `SjBInv1`. -/
theorem sjBInv1_init_gen {C : Code} {c : Ctx} (hentry : C.entry c = 8) :
    SjBInv1 (TCtl.init C c) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, hentry, rfl⟩

/-- At a `SjBInv0` control the open branches are empty after closing at the join. -/
theorem sjBInv0_atJoin_ctl {C : Code} {t : TCtl} (ht : SjBInv0 t) :
    (t.atJoin C.joinAt).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, hctl, -⟩ := ht
  simp only [TCtl.atJoin, hctl, List.filter_nil]

/-- The label of the open control at a `SjBInv0` control after closing at the join is zero. -/
theorem sjBInv0_atJoin_ctlLab {C : Code} {t : TCtl} (ht : SjBInv0 t) :
    (t.atJoin C.joinAt).ctlLab = 0 := by
  simp only [TCtl.ctlLab, sjBInv0_atJoin_ctl ht, List.foldl_nil]

/-- A `SjBInv0` control never stands at the `stop` of context `1`. -/
theorem sjBInv0_pc_ne8 {t : TCtl} (ht : SjBInv0 t) : t.pc ≠ 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht
  intro h8
  rcases howed with ⟨-, h⟩ | ⟨qd, -, -, h⟩ | ⟨qd, -, -, h⟩
  · omega
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- The register file of a `SjBInv0` control standing at a value-`1` address: register `0`
    holds `1` and every other register is zero. -/
theorem sjBInv0_reg_one {t : TCtl} (ht : SjBInv0 t)
    (hpc : t.pc = 2 ∨ t.pc = 3 ∨ t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨ t.pc = 9 ∨
      t.pc = 10) :
    (∀ r, t.reg r = if r = 0 then 1 else 0) ∧ t.reg 0 = 1 ∧ t.lab 0 = 0 := by
  obtain ⟨hreg, hlab, -⟩ := ht
  refine ⟨?_, ?_, hlab 0⟩
  · intro r
    rw [hreg r]
    by_cases hr : r = 0
    · subst hr
      rw [if_pos ⟨rfl, hpc⟩, if_pos rfl]
    · rw [if_neg (fun hh => hr hh.1), if_neg hr]
  · rw [hreg 0, if_pos ⟨rfl, hpc⟩]

end Gabbro.Core.Goal.M1
