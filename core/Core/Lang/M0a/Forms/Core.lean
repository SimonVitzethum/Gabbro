module

public import Core.Lang.M0a.Forms.Source
public import Core.Lang.M0a.Forms.Names
public import Core.Staged.Decl.Print
public import Core.Trusted.Decl.Elaborate

/-
  The instruction lines of the thin forms, over numbered registers: every instruction of the core text but those every
  program of the first stage has (`Atom`), and those no line of a tree is (`const`, `arith`, `jump`, `branch`). The
  classes a layout gives words (`ty`, `width`) are those of plain words.

  What the templates of machine S have to keep. Some legs are shown to say something by a refused text whose image
  breaks them, so a template must not repair a wrong text; and it may not test at run time what the checker has
  decided, so no accepted program pays for that. The constructors name what binds them; for the lines of `Atom`:
  `load` and `store` have no test of the index; the `alloc` mark also stands for a size of zero words; `free` leaves the
  contents to the line `erase` before it; `payload` has no mark, for the mark `use` belongs to the effect that
  names the answer; the constant of a clause keeps its value.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The order of the core text. -/
def MemOrder.order : MemOrder → Order
  | .relaxed => .rlx
  | .acquire => .acq
  | .release => .rel
  | .acquireRelease => .acqRel
  | .sequential => .sc

/-- The order a core text names, if it is one of an atomic access. -/
def readOrder : Order → Option MemOrder
  | .na => none
  | .rlx => some .relaxed
  | .acq => some .acquire
  | .rel => some .release
  | .acqRel => some .acquireRelease
  | .sc => some .sequential
  | .beforeDevice => none
  | .afterDevice => none

/-- The instruction lines of the thin forms. -/
inductive Extra where
  /-- Start the threads of context `c` in domain `d`. The template makes the call without asking whether it was made
      before, and starts a context without an entry at an address after the code, never at `0`. -/
  | spawn (s c d : Nat)
  | join (c : Nat)
  | preempt (c : Nat)
  /-- Take lock `l` of rank `n`. Between it and its `unlock` in the text, an access to a cell of the lock carries the
      mark `shared`: the written form says so, not an analysis in the template. The lock is two words, the
      number of the next thread and the number served. -/
  | lock (l n : Nat)
  /-- The template releases without asking who holds the lock. -/
  | unlock (l : Nat)
  | loadO (x a i : Nat) (o : MemOrder)
  | storeO (a i v : Nat) (o : MemOrder)
  | swap (x a i v : Nat) (o : MemOrder)
  | fence (o : MemOrder)
  | grant (a c : Nat)
  /-- Give, by the right in register `g`. -/
  | grantBy (a c g : Nat)
  | share (a c : Nat)
  | pick (a i : Nat)
  | protect (a : Nat)
  | revoke (a : Nat)
  | quarantine (a : Nat)
  | allocP (a s w l p : Nat)
  | persist (a : Nat)
  /-- An allocation at level `l`, of kind `k` and purpose `p`, not all zero. -/
  | allocL (a s w l k p : Nat)
  /-- A message at level `l`, not zero. -/
  | sendL (z v l c : Nat)
  /-- A released message, by the declared release. -/
  | sendR (z v l c : Nat)
  /-- A released message, by the right in register `g`. -/
  | sendBy (z v l c g : Nat)
  /-- The template is the same whether the text declares `consttime` or not. -/
  | ctEq (x a b : Nat)
  | erase (a : Nat)
  | mac (x k v p : Nat)
  | hash (x a b : Nat)
  /-- Seal under key `k` with nonce `n`. The template makes no test of the nonce. -/
  | seal (k n p : Nat)
  | wrap (k a : Nat)
  /-- `mark` and `require` are operations without an instruction of their own; `require` makes no test. -/
  | mark (n : Nat)
  | require (n : Nat)
  | switchDomain (d : Nat)
  | flushTiming
  | clock (x : Nat)
  deriving DecidableEq

/-- The thin form an instruction line belongs to. -/
def Extra.thin : Extra → Thin
  | .spawn .. | .join _ | .preempt _ => .contexts
  | .lock .. | .unlock _ | .share .. | .pick .. | .grant .. => .locks
  | .loadO .. | .storeO .. | .swap .. | .fence _ => .atomics
  | .grantBy .. | .protect _ | .revoke _ | .quarantine _ | .allocP .. => .windows
  | .persist _ => .durable
  | .allocL _ _ _ l k _ => bif l == 0 && k == 0 then .locks else .secrets
  | .sendL .. | .sendR .. | .sendBy .. | .ctEq .. => .secrets
  | .erase _ | .mac .. | .hash .. | .seal .. | .wrap .. => .keys
  | .mark _ | .require _ => .order
  | .switchDomain _ | .flushTiming => .domains
  | .clock _ => .time

/-- The instruction line has the one form a text gives it: the plain lines of `Atom` are written as those. -/
def Extra.sole : Extra → Bool
  | .allocL _ _ _ l k p => l != 0 || k != 0 || p != 0
  | .sendL _ _ l _ => l != 0
  | _ => true

/-- The stage has the instruction line. -/
def Extra.on (x : Extra) : Bool := x.thin.on && x.sole

/-- The lines that are on are those of the contexts, of the locks and of their places. -/
theorem Extra.on_cases {x : Extra} (h : x.on = true) :
    (∃ s c d, x = .spawn s c d) ∨ (∃ c, x = .join c) ∨ (∃ c, x = .preempt c) ∨ (∃ l n, x = .lock l n) ∨
      (∃ l, x = .unlock l) ∨ (∃ a c, x = .share a c) ∨ (∃ a i, x = .pick a i) ∨
      (∃ a c, x = .grant a c) ∨ ∃ a s w p, x = .allocL a s w 0 0 p := by
  have h := Thin.on_cases (Bool.and_eq_true_iff.mp h).1
  cases x with
  | spawn s c d => exact .inl ⟨s, c, d, rfl⟩
  | join c => exact .inr (.inl ⟨c, rfl⟩)
  | preempt c => exact .inr (.inr (.inl ⟨c, rfl⟩))
  | lock l n => exact .inr (.inr (.inr (.inl ⟨l, n, rfl⟩)))
  | unlock l => exact .inr (.inr (.inr (.inr (.inl ⟨l, rfl⟩))))
  | share a c => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a, c, rfl⟩)))))
  | pick a i => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, i, rfl⟩))))))
  | grant a c => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, c, rfl⟩)))))))
  | allocL a s w l k p =>
    cases l <;> cases k <;> first | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, s, w, p, rfl⟩))))))) |
      (rcases h with h | h | h <;> cases h)
  | _ => rcases h with h | h | h <;> cases h

/-- A register as an operand. -/
def opReg (r : Nat) : Operand := .name (regName r)

/-- The form of the core text an instruction line is. -/
def Extra.stmt : Extra → Stmt
  | .spawn s c d => .spawn (opReg s) (opReg c) d
  | .join c => .join (opReg c)
  | .preempt c => .preempt (opReg c)
  | .lock l n => .lock l n
  | .unlock l => .unlock l
  | .loadO x a i o => .load (opReg x) (opReg a) (opReg i) o.order 0 1
  | .storeO a i v o => .store (opReg a) (opReg i) (opReg v) o.order 0 1 none
  | .swap x a i v o => .rmw .swap (opReg x) (opReg a) (opReg i) (opReg v) o.order 0 1
  | .fence o => .fence o.order
  | .grant a c => .grant (opReg a) (opReg c) none
  | .grantBy a c g => .grant (opReg a) (opReg c) (some (opReg g))
  | .share a c => .share (opReg a) (opReg c)
  | .pick a i => .pick (opReg a) (opReg i)
  | .protect a => .protect (opReg a)
  | .revoke a => .revoke (opReg a)
  | .quarantine a => .quarantine (opReg a)
  | .allocP a s w l p => .allocP (opReg a) (opReg s) (opReg w) l p
  | .persist a => .persist (opReg a)
  | .allocL a s w l k p => .allocS (opReg a) (opReg s) (opReg w) l k p false
  | .sendL z v l c => .send (opReg z) (opReg v) l c false none
  | .sendR z v l c => .send (opReg z) (opReg v) l c true none
  | .sendBy z v l c g => .send (opReg z) (opReg v) l c true (some (opReg g))
  | .ctEq x a b => .ctEq (opReg x) (opReg a) (opReg b)
  | .erase a => .erase (opReg a)
  | .mac x k v p => .mac (opReg x) (opReg k) (opReg v) p
  | .hash x a b => .hash (opReg x) (opReg a) (opReg b)
  | .seal k n p => .crypto (opReg k) (some (opReg n)) p none
  | .wrap k a => .wrap (opReg k) (opReg a)
  | .mark n => .mark n
  | .require n => .require n
  | .switchDomain d => .switchDomain d
  | .flushTiming => .flushTiming
  | .clock x => .clock (opReg x)

/-- The words of an instruction line. -/
def Extra.words (x : Extra) : List (List Char) := printStmt x.stmt

/-- The instruction line a form is, where no plain line is written so. -/
def readExtra : Stmt → Option Extra
  | .spawn s c d => do return .spawn (← regOfOperand s) (← regOfOperand c) d
  | .join c => do return .join (← regOfOperand c)
  | .preempt c => do return .preempt (← regOfOperand c)
  | .lock l n => some (.lock l n)
  | .unlock l => some (.unlock l)
  | .load x a i o 0 1 => do
    return .loadO (← regOfOperand x) (← regOfOperand a) (← regOfOperand i) (← readOrder o)
  | .store a i v o 0 1 none => do
    return .storeO (← regOfOperand a) (← regOfOperand i) (← regOfOperand v) (← readOrder o)
  | .rmw .swap x a i v o 0 1 => do
    return .swap (← regOfOperand x) (← regOfOperand a) (← regOfOperand i) (← regOfOperand v) (← readOrder o)
  | .fence o => do return .fence (← readOrder o)
  | .grant a c none => do return .grant (← regOfOperand a) (← regOfOperand c)
  | .grant a c (some g) => do return .grantBy (← regOfOperand a) (← regOfOperand c) (← regOfOperand g)
  | .share a c => do return .share (← regOfOperand a) (← regOfOperand c)
  | .pick a i => do return .pick (← regOfOperand a) (← regOfOperand i)
  | .protect a => do return .protect (← regOfOperand a)
  | .revoke a => do return .revoke (← regOfOperand a)
  | .quarantine a => do return .quarantine (← regOfOperand a)
  | .allocP a s w l p => do return .allocP (← regOfOperand a) (← regOfOperand s) (← regOfOperand w) l p
  | .persist a => do return .persist (← regOfOperand a)
  | .allocS a s w l k p false => do return .allocL (← regOfOperand a) (← regOfOperand s) (← regOfOperand w) l k p
  | .send z v l c false none => do return .sendL (← regOfOperand z) (← regOfOperand v) l c
  | .send z v l c true none => do return .sendR (← regOfOperand z) (← regOfOperand v) l c
  | .send z v l c true (some g) => do
    return .sendBy (← regOfOperand z) (← regOfOperand v) l c (← regOfOperand g)
  | .ctEq x a b => do return .ctEq (← regOfOperand x) (← regOfOperand a) (← regOfOperand b)
  | .erase a => do return .erase (← regOfOperand a)
  | .mac x k v p => do return .mac (← regOfOperand x) (← regOfOperand k) (← regOfOperand v) p
  | .hash x a b => do return .hash (← regOfOperand x) (← regOfOperand a) (← regOfOperand b)
  | .crypto k (some n) p none => do return .seal (← regOfOperand k) (← regOfOperand n) p
  | .wrap k a => do return .wrap (← regOfOperand k) (← regOfOperand a)
  | .mark n => some (.mark n)
  | .require n => some (.require n)
  | .switchDomain d => some (.switchDomain d)
  | .flushTiming => some .flushTiming
  | .clock x => do return .clock (← regOfOperand x)
  | _ => none

/-- The instruction of an instruction line, `ρ` giving the machine register of each register of the text. -/
def Extra.instr (ρ : Nat → Reg) : Extra → Instr
  | .spawn s c d => .spawn (ρ s) (ρ c) d
  | .join c => .join (ρ c)
  | .preempt c => .preempt (ρ c)
  | .lock l n => .lock l n
  | .unlock l => .unlock l
  | .loadO x a i o => .load (ρ x) (ρ a) (ρ i) o.order 0 1
  | .storeO a i v o => .store (ρ a) (ρ i) (ρ v) o.order 0 1 none
  | .swap x a i v o => .rmw .swap (ρ x) (ρ a) (ρ i) (ρ v) o.order 0 1
  | .fence o => .fence o.order
  | .grant a c => .grant (ρ a) (ρ c) none
  | .grantBy a c g => .grant (ρ a) (ρ c) (some (ρ g))
  | .share a c => .share (ρ a) (ρ c)
  | .pick a i => .pick (ρ a) (ρ i)
  | .protect a => .protect (ρ a)
  | .revoke a => .revoke (ρ a)
  | .quarantine a => .quarantine (ρ a)
  | .allocP a s w l p => .allocP (ρ a) (ρ s) (ρ w) l { purpose := p }
  | .persist a => .persist (ρ a)
  | .allocL a s w l k p => .allocS (ρ a) (ρ s) (ρ w) l k p (fun _ => some (0, 1)) false
  | .sendL z v l c => .send (ρ z) (ρ v) l c false none
  | .sendR z v l c => .send (ρ z) (ρ v) l c true none
  | .sendBy z v l c g => .send (ρ z) (ρ v) l c true (some (ρ g))
  | .ctEq x a b => .ctEq (ρ x) (ρ a) (ρ b)
  | .erase a => .erase (ρ a)
  | .mac x k v p => .mac (ρ x) (ρ k) (ρ v) p
  | .hash x a b => .hash (ρ x) (ρ a) (ρ b)
  | .seal k n p => .crypto (ρ k) (some (ρ n)) p none
  | .wrap k a => .wrap (ρ k) (ρ a)
  | .mark n => .mark n
  | .require n => .require n
  | .switchDomain d => .switchDomain d
  | .flushTiming => .flushTiming
  | .clock x => .clock (ρ x)

/-- The registers an instruction line reads. -/
def Extra.reads : Extra → List Nat
  | .spawn _ c _ | .join c | .preempt c => [c]
  | .loadO _ a i _ | .pick a i => [a, i]
  | .storeO a i v _ | .swap _ a i v _ => [a, i, v]
  | .grant a c | .share a c => [a, c]
  | .grantBy a c g => [a, c, g]
  | .protect a | .revoke a | .quarantine a | .persist a | .erase a => [a]
  | .allocP _ _ w _ _ | .allocL _ _ w _ _ _ => [w]
  | .sendL z v _ _ | .sendR z v _ _ => [z, v]
  | .sendBy z v _ _ g => [z, v, g]
  | .ctEq _ a b | .hash _ a b => [a, b]
  | .mac _ k v _ => [k, v]
  | .seal k n _ => [k, n]
  | .wrap k a => [k, a]
  | .lock .. | .unlock _ | .fence _ | .mark _ | .require _ | .switchDomain _ | .flushTiming | .clock _ => []

/-- The registers an instruction line writes. -/
def Extra.writes : Extra → List Nat
  | .spawn s _ _ => [s]
  | .preempt c => [c]
  | .loadO x _ _ _ | .swap x _ _ _ _ | .ctEq x _ _ | .mac x _ _ _ | .hash x _ _ | .clock x => [x]
  | .pick a _ => [a]
  | .allocP a s _ _ _ | .allocL a s _ _ _ _ => [a, s]
  | _ => []

end Gabbro.Core.Lang.M0a
