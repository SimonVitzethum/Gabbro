module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Bridge
public import Core.Trusted.Proofs.K3.M1.F1.FamB.Rows

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B classification at `p_spawnjoin` (assignment K3-W6), by induction on the `Thread`
  derivations, over a control invariant for context `0` (and, in `RunsB2`, for context `1`):
  context `0` runs `const 1; send; spawn 1; send; join 1; send; jump` into its sending tail
  (register `0` holding `1` after the const, the sends carrying `⟨1, 0, 1⟩`), and context
  `1` only stops. The model-parametric forms are over `p_spawnjoin` under an elaboration
  pinning.
-/

/-- The control invariant of a context-`0`-shaped thread of `p_spawnjoin`: register `0` holds
    `1` exactly away from address `1`, every other register, label, flag, handle and message
    register is empty and zero, no open branch, and the program counter and the owed tick and
    touch are those of the instructions of the program. -/
def SjBInv0 (t : TCtl) : Prop :=
  (∀ r, t.reg r = if r = 0 ∧ (t.pc = 8 ∨ t.pc = 9 ∨ t.pc = 10 ∨ t.pc = 11 ∨ t.pc = 12 ∨
      t.pc = 13 ∨ t.pc = 15 ∨ t.pc = 13) then 1 else 0) ∧
  (∀ r, t.lab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧
  (∀ r, t.msg r = none) ∧ (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧
  ((t.owed = none ∧ (t.pc = 7 ∨ t.pc = 8 ∨ t.pc = 9 ∨ t.pc = 10 ∨ t.pc = 11 ∨ t.pc = 12 ∨
      t.pc = 13 ∨ t.pc = 15 ∨ t.pc = 13)) ∨
   (∃ p, t.owed = some p ∧ p.ticked = false ∧
     ((p.ins = .const 0 1 ∧ t.pc = 5) ∨
      (p.ins = .send 0 0 0 0 false none ∧ (t.pc = 9 ∨ t.pc = 11 ∨ t.pc = 13 ∨ t.pc = 13)) ∨
      (p.ins = .spawn 0 0 ∧ t.pc = 7) ∨ (p.ins = .join 0 ∧ t.pc = 9) ∨
      (p.ins = .jump 12 ∧ t.pc = 12))) ∨
   (∃ p, t.owed = some p ∧ p.ticked = true ∧
     ((p.ins = .const 0 1 ∧ t.pc = 5) ∨
      (p.ins = .send 0 0 0 0 false none ∧ (t.pc = 9 ∨ t.pc = 11 ∨ t.pc = 13 ∨ t.pc = 13)) ∨
      (p.ins = .spawn 0 0 ∧ t.pc = 7) ∨ (p.ins = .join 0 ∧ t.pc = 9) ∨
      (p.ins = .jump 12 ∧ t.pc = 12))))

/-- An event of a thread of `p_spawnjoin` running the context-`0` shape. -/
def SjAllowedB0Ev (c : Ctx) (e : Ev) : Prop :=
  e = .send c ⟨1, 0, 1⟩ 0 false none ∨ e = .spawn c 1 0 ∨ e = .join c 1 ∨
  (∃ d rd, e = .tick c d rd) ∨
  (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨
  e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧
    (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 ∨ pc = 12 ∨ pc = 10)

/-- The starting control of a context-`0`-shaped thread of `p_spawnjoin` keeps the
    invariant at address `1` under a model pinning (every context enters at `1` except
    context `1`, whose entry is its stop). -/
theorem sjBInv0_init {M : CodeModel} (hE : M.elaborate = elaborateText) {c : Ctx}
    (hc : c ≠ 1) : SjBInv0 (TCtl.init (M.code p_spawnjoin) c) := by
  have hentry : (M.code p_spawnjoin).entry c = 1 := by
    rw [pSpawnJoin_code_of hE, pSpawnJoin_entry_all]
    simp only [hc, ↓reduceIte]
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, Or.inl ⟨rfl, Or.inl hentry⟩⟩
  intro r'
  show (0 : Nat) = if r' = 0 ∧ ((TCtl.init (M.code p_spawnjoin) c).pc = 8 ∨
      (TCtl.init (M.code p_spawnjoin) c).pc = 9 ∨ (TCtl.init (M.code p_spawnjoin) c).pc = 10 ∨
      (TCtl.init (M.code p_spawnjoin) c).pc = 11 ∨ (TCtl.init (M.code p_spawnjoin) c).pc = 12 ∨
      (TCtl.init (M.code p_spawnjoin) c).pc = 13 ∨ (TCtl.init (M.code p_spawnjoin) c).pc = 15 ∨
      (TCtl.init (M.code p_spawnjoin) c).pc = 13) then 1 else 0
  rw [if_neg (by intro hh; have hpc1 : (TCtl.init (M.code p_spawnjoin) c).pc = 4 := hentry; rw [hpc1] at hh; rcases hh.2 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega)]

end Gabbro.Core.Goal.M1
