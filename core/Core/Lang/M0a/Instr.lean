module

public import Core.Lang.M0a.Code

/-
  The instructions a code tree means, at their addresses: what the elaboration of the printed text has to give back.
  `ρ` is the machine register of each register of the text, and `t` the first register for intermediate results.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The number of instructions of an expression. -/
def KExpr.size : KExpr → Nat
  | .lit _ | .reg _ => 1
  | .bin _ a b => a.size + b.size + 1

/-- The instructions that compute an expression into `dst`. -/
def KExpr.instrs (ρ : Nat → Reg) : KExpr → Reg → Reg → List Instr
  | .lit n, dst, _ => [.const dst n]
  | .reg r, dst, _ => [.arith .lor dst (ρ r) (ρ r)]
  | .bin o a b, dst, t => a.instrs ρ t (t + 2) ++ b.instrs ρ (t + 1) (t + 2) ++ [.arith o dst t (t + 1)]

/-- The instruction of an instruction line. -/
def Atom.instr (ρ : Nat → Reg) : Atom → Instr
  | .load x a i => .load (ρ x) (ρ a) (ρ i) .na 0 1
  | .store a i v => .store (ρ a) (ρ i) (ρ v) .na 0 1 none
  | .allocS a s w => .allocS (ρ a) (ρ s) (ρ w) 0 0 0 (fun _ => some (0, 1)) false
  | .free a => .free (ρ a)
  | .send z v c => .send (ρ z) (ρ v) 0 c false none
  | .ask z => .ask (ρ z)
  | .take m p => .take (ρ m) (ρ p)
  | .present h m => .msgPresent (ρ h) (ρ m)
  | .payload x m => .msgPayload (ρ x) (ρ m)
  | .assert r => .assert (ρ r)
  | .stop => .stop
  | .more x _ => x.instr ρ

/-- The registers of an expression. -/
def KExpr.regs : KExpr → List Nat
  | .lit _ => []
  | .reg r => [r]
  | .bin _ a b => a.regs ++ b.regs

/-- The registers an instruction line reads. -/
def Atom.reads : Atom → List Nat
  | .load _ a i => [a, i]
  | .store a i v => [a, i, v]
  | .allocS _ _ w => [w]
  | .free a => [a]
  | .send z v _ => [z, v]
  | .ask z => [z]
  | .take _ p => [p]
  | .present _ m | .payload _ m => [m]
  | .assert r => [r]
  | .stop => []
  | .more x _ => x.reads

/-- The registers an instruction line writes. -/
def Atom.writes : Atom → List Nat
  | .load x _ _ => [x]
  | .allocS a s _ => [a, s]
  | .take m _ => [m]
  | .present h _ => [h]
  | .payload x _ => [x]
  | .more x _ => x.writes
  | .store .. | .free _ | .send .. | .ask _ | .assert _ | .stop => []

/-- The registers of a line. -/
def KLine.regs : KLine → List Nat
  | .set r e => r :: e.regs
  | .atom a => a.writes ++ a.reads
  | .ifL r | .whileL r => [r]
  | .elseL | .endL => []

/-- The registers of a tree. -/
def KCode.regs (k : KCode) : List Nat := k.lines.flatMap KLine.regs

/-- The number of lines of a tree. -/
def KCode.len : KCode → Nat
  | .done => 0
  | .set _ _ k | .atom _ k => k.len + 1
  | .cond _ t k => t.len + k.len + 2
  | .alt _ t e k => t.len + e.len + k.len + 3
  | .loop _ b k => b.len + k.len + 2

/-- The number of instructions of a tree. -/
def KCode.size : KCode → Nat
  | .done => 0
  | .set _ e k => e.size + k.size
  | .atom _ k => k.size + 1
  | .cond _ t k => t.size + k.size + 3
  | .alt _ t e k => t.size + e.size + k.size + 4
  | .loop _ b k => b.size + k.size + 3

/-- The instructions of a tree whose first line is line `j` and whose first instruction is at address `a`, each
    instruction of a statement with its line. `if` and `while` begin with a branch to their block and a jump over it. -/
def KCode.instrs (ρ : Nat → Reg) (t : Reg) : KCode → Nat → Nat → List (Instr × Option Nat)
  | .done, _, _ => []
  | .set r e k, j, a => (e.instrs ρ (ρ r) t).map (·, none) ++ k.instrs ρ t (j + 1) (a + e.size)
  | .atom s k, j, a => (s.instr ρ, some j) :: k.instrs ρ t (j + 1) (a + 1)
  | .cond r b k, j, a =>
    (.branch (ρ r) (a + 2), none) :: (.jump (a + b.size + 3), none) :: b.instrs ρ t (j + 1) (a + 2) ++
      (.jump (a + b.size + 3), none) :: k.instrs ρ t (j + b.len + 2) (a + b.size + 3)
  | .alt r b e k, j, a =>
    (.branch (ρ r) (a + 2), none) :: (.jump (a + b.size + 3), none) :: b.instrs ρ t (j + 1) (a + 2) ++
      (.jump (a + b.size + e.size + 3), none) :: e.instrs ρ t (j + b.len + 2) (a + b.size + 3) ++
      (.jump (a + b.size + e.size + 4), none) :: k.instrs ρ t (j + b.len + e.len + 3) (a + b.size + e.size + 4)
  | .loop r b k, j, a =>
    (.branch (ρ r) (a + 2), none) :: (.jump (a + b.size + 3), none) :: b.instrs ρ t (j + 1) (a + 2) ++
      (.jump a, none) :: k.instrs ρ t (j + b.len + 2) (a + b.size + 3)

end Gabbro.Core.Lang.M0a
