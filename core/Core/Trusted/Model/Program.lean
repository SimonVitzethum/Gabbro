module

public import Core.Trusted.Machine

/-
  The programs of the one model machine that runs every Gabbro program. A program is a list of
  instructions shared by all its contexts; a context runs from an entry index. Local instructions
  compute on the registers of a context and are invisible to `Ref`. Every other instruction is one
  operation, and every operation stands for exactly one constructor of `Ref.Step`: its operands are read
  from the registers of the acting context (numbers), its handle registers (handles) and its message
  registers (answers). The surface syntax of Gabbro is the domain of the translation into these
  programs; nothing here depends on it.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- An operand: a constant or the contents of a number register. -/
inductive Val where
  | imm (n : Nat)
  | reg (r : Nat)
  deriving DecidableEq

/-- An operation: one constructor of `Ref.Step`. `k` names a handle register, `q` a message register,
    `r` a number register; an `Option Nat` message register is the answer that authorises an effect. -/
inductive Op where
  /-- Allocate `size` words at `base`; the new handle goes to handle register `dst`. -/
  | alloc (base size : Val) (label : Label) (kind : Kind) (purpose dur : Nat) (dst : Nat)
  | free (k : Nat) (dur : Nat)
  /-- Read the word at offset `off` of the cell of handle `k` into register `r`. -/
  | load (k : Nat) (off : Val) (order : Order) (r : Nat) (auth : Option Nat) (dur : Nat)
  /-- Write `v` to offset `off` of the cell of handle `k`. -/
  | store (k : Nat) (off : Val) (order : Order) (v : Val) (auth : Option Nat) (dur : Nat)
  /-- Read, then write `v`, at offset `off`; the old word goes to register `r`. -/
  | rmw (k : Nat) (off : Val) (order : Order) (v : Val) (r : Nat) (auth : Option Nat) (dur : Nat)
  | send (qid : Nat) (label : Label) (payload : Val) (channel : Label) (released : Bool) (auth : Option Nat)
  /-- Receive the answer to question `qid` with label `label`; its payload goes to register `r` and the
      answer to message register `q`. The payload is chosen by the outside. -/
  | recv (qid : Nat) (label : Label) (r q : Nat)
  /-- Give the handle of register `k` to the context named by `to`. -/
  | grant (to : Val) (k : Nat) (auth : Option Nat)
  | quarantine (k : Nat)
  /-- End the acting context. -/
  | halt
  /-- Start a new context at instruction `entry` in domain `d`; its name goes to register `r`. -/
  | spawn (entry : Nat) (d : Domain) (r : Nat)
  /-- Wait until the context named by `other` has ended by `halt`. -/
  | join (other : Val)
  | switchDomain (d : Domain)
  /-- Read the clock into register `r`; the reading is chosen by the outside. -/
  | clockRead (r : Nat)
  /-- A cryptographic operation with the key of handle register `key` and the nonce cell of handle
      register `nonce`, if any. -/
  | crypto (key : Nat) (nonce : Option Nat) (purpose : Nat) (algoFrom : Option Nat) (dur : Nat)
  /-- Wrap the key of handle register `key` into the cell of handle register `dest`. -/
  | wrap (key dest : Nat)
  | lockAcquire (l : Lock) (rank : Nat)
  | lockRelease (l : Lock)
  | ask (qid : Nat)
  /-- Change the phase of the device whose cell handle register `k` holds. -/
  | devicePhase (k : Nat) (phase : Val)
  | suspend
  | resume (core : Nat)
  | stopCore (core : Nat)
  | persist (k : Nat)
  /-- Compare the cells of handle registers `a` and `b` at the fixed duration `dur`. -/
  | ctEq (a b : Nat) (dur : Nat)
  | barrier (grp : GroupId)
  | protect (k : Nat) (rights : Nat)
  /-- Declare the instruction index `target` as a jump target. -/
  | declare (target : Nat)
  /-- Jump to the declared instruction index `target`. -/
  | jump (target : Nat)
  | fence (order : Order)
  | revoke (k : Nat)
  | erase (k : Nat)
  | takeBack (k : Nat)
  /-- Arrive at the barrier of group `grp`. -/
  | arrive (grp : GroupId)

/-- An instruction: a local computation, a branch, or an operation. -/
inductive Instr where
  /-- Register `r` gets the value `v`. -/
  | set (r : Nat) (v : Val)
  /-- Register `r` gets `a + b`. -/
  | add (r : Nat) (a b : Val)
  /-- Register `r` gets `a - b`, truncated at zero. -/
  | sub (r : Nat) (a b : Val)
  /-- Register `r` gets `1` when `a = b`, else `0`. -/
  | eq (r : Nat) (a b : Val)
  /-- Register `r` gets `1` when `a < b`, else `0`. -/
  | lt (r : Nat) (a b : Val)
  /-- Continue at `target` when `v` is not zero, else at the next instruction. -/
  | branch (v : Val) (target : Nat)
  /-- Continue at `target`. -/
  | goto (target : Nat)
  /-- Move the oldest handle given to the context into handle register `k`; waits while none is given. -/
  | take (k : Nat)
  | op (o : Op)

/-- A program: its instructions, the members of each barrier group, the starting domain of context
    `0`, the declared budget of each domain, the declared duration of a comparison, whether it runs in a
    persistence domain (only then a crash is a step of its runs), and what the outside answers: the
    `n`-th payload or clock reading the program receives is `inputs n`. Every run of the machine with
    freely chosen answers is a run of the same instructions with some input stream. -/
structure Program where
  code : List Instr
  groups : GroupId → List Ctx
  dom0 : Domain
  budget : Domain → Option Nat
  ctDuration : Nat
  persistent : Bool
  inputs : Nat → Nat

end Gabbro.Core.Model
