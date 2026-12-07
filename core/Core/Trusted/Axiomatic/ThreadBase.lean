module

public import Core.Trusted.Instr
public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Axiomatic.Consistent
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Timing

/-
  The control state of a context of machine B and what its steps read: what an executed instruction still
  owes, the registers and handles of the control, the values reads return, the handles a context holds in the
  order machine A keeps them.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What an executed instruction still owes: its tick, which charges the duration the instruction takes from
    the state `w` of the timing cell `cell` of its context's domain (the state the cell has when the tick
    comes), and then its touch, which changes that state; `ticked` once the tick has come. -/
structure Pending where
  ins : Instr
  view : View
  touch : Touch
  cell : Nat
  w : Nat
  ticked : Bool

/-- The control of one context in B: its address and registers; a message register holds the event
    index of an answer together with the answer. -/
structure TCtl where
  pc : Nat
  reg : Reg → Nat
  cap : Reg → Handle
  msg : Reg → Option (Nat × Message)
  /-- The label of the value in each number register. -/
  lab : Reg → Nat
  /-- The number register holds the direct result of a release function. -/
  rel : Reg → Bool
  /-- What the last instruction owes while its tick or its touch has not come yet. -/
  owed : Option Pending

/-- The handle an empty handle register holds. -/
def noHandle : Handle := ⟨0, 0, false, 0⟩

/-- The control after a domain switch, as A's `Ctl.cleared`: the next instruction, with every register empty. -/
def TCtl.cleared (t : TCtl) : TCtl :=
  ⟨t.pc + 1, fun _ => 0, fun _ => noHandle, fun _ => none, fun _ => 0, fun _ => false, t.owed⟩

/-- The control of context `c` at its entry. -/
def TCtl.init (code : Code) (c : Ctx) : TCtl :=
  ⟨code.entry c, fun _ => 0, fun _ => noHandle, fun _ => none, fun _ => 0, fun _ => false, none⟩

/-- The memory address an instruction accesses from the control `t`, or zero. -/
def TCtl.touchAddr (t : TCtl) : Instr → Nat
  | .load _ k off .. => (t.cap k).base + t.reg off
  | .store k off .. => (t.cap k).base + t.reg off
  | .swap _ k off .. => (t.cap k).base + t.reg off
  | _ => 0

/-- What an instruction shows the hardware before it executes from the control `t`. -/
def TCtl.view (t : TCtl) (ins : Instr) : View := ⟨t.pc, t.reg, t.touchAddr ins⟩

/-- What an instruction executed from `t` to `t'` shows the timing state. -/
def TCtl.touchOf (t t' : TCtl) (ins : Instr) : Touch := ⟨t.pc, t'.pc, t.touchAddr ins, t.reg, t'.reg⟩

/-- The next address. -/
def TCtl.next (t : TCtl) : TCtl := { t with pc := t.pc + 1 }

/-- Set a number register to a value of label `lb`, a word: it keeps the low 64 bits, as A's `Ctl.set`. -/
def TCtl.put (t : TCtl) (r : Reg) (v lb : Nat) : TCtl :=
  { t with reg := fun q => if q = r then v % 2 ^ 64 else t.reg q, lab := fun q => if q = r then lb else t.lab q,
           rel := fun q => if q = r then false else t.rel q }

/-- Put the result `v` of a release function into a number register. -/
def TCtl.putRel (t : TCtl) (r : Reg) (v lb : Nat) : TCtl :=
  { t.put r v lb with rel := fun q => if q = r then true else t.rel q }

/-- The cell kind of an allocation from its number. -/
def cellKindOf : Nat → CellKind
  | 0 => .data
  | 1 => .key
  | _ => .nonce

/-- The answer index an event at `i` of context `c` names for the authorising question register `a`: none when
    no register is named; otherwise the newest answer to the question in `a` that `c` received before `i`
    since the last crash, taken by the event itself, or none when there is no such answer. An answer is used
    where it is read, never kept for a later decision. -/
def AuthIdx (x : Execution) (c : Ctx) (i : Nat) (t : TCtl) (a : Option Reg) (j : Option Nat) : Prop :=
  match a with
  | none => j = none
  | some q =>
    (∃ k msg, j = some k ∧ x.event k = some (.recv c msg) ∧ msg.qid = t.reg q ∧ Hb x k i ∧ ¬ x.CrashBetween k i ∧
      ∀ k' msg', x.event k' = some (.recv c msg') → msg'.qid = t.reg q → Hb x k' i → ¬ x.CrashBetween k' i →
        k' = k ∨ Hb x k' k) ∨
    (j = none ∧ ∀ k msg, x.event k = some (.recv c msg) → msg.qid = t.reg q → Hb x k i → x.CrashBetween k i)

/-- The value a read event returns: the value of the update it reads from (zero for an allocation or
    erasure), or zero when it names none. -/
def ReadValue (x : Execution) (rf : Option Nat) (v : Nat) : Prop :=
  match rf with
  | none => v = 0
  | some w => x.UpdateValue w v

/-- The word a write event writes, with its value: what a later load of a transient run may be forwarded. -/
def Ev.stores : Ev → List (Nat × Nat)
  | .access _ e _ _ => if e.kind.writes then [(e.loc, e.value)] else []
  | _ => []

/-- The event `e` names the update `w` as a source of what it reads: a read access, a comparison or a nonce. -/
def Ev.ReadsFrom : Ev → Nat → Prop
  | .access _ ev _ _, w => ev.rf = some w
  | .ctEq _ _ _ _ fa fb, w => fa = some w ∨ fb = some w
  | .crypto _ _ _ _ _ _ nf, w => nf = some w
  | _, _ => False

/-- The value `v` of the word `l` read at event `i` from the update `w` the event records, by an instruction
    that reads it besides an access (a nonce, a comparison): the value of that update of `l`, which does not
    happen after `i`, may still hold at `i` and has no update that certainly holds between it and `i`; or, when
    it records none, zero, and no update of `l` that certainly holds happens before `i`. This is the coherence
    a read of B has (`Runtime.coherent`, `Runtime.fresh`). -/
def ReadsAt (x : Execution) (i l : Nat) : Option Nat → Nat → Prop
  | some w, v => x.Updates w l ∧ x.UpdateValue w v ∧ ¬ Hb x i w ∧ x.Survives w l i ∧
      ∀ u, x.Updates u l → Hb x w u → Hb x u i → ¬ x.SurelySurvives u l i
  | none, v => v = 0 ∧ ∀ u, x.Updates u l → Hb x u i → ¬ x.SurelySurvives u l i

/-- How the event `e` changes the handles context `c` holds, kept in the order machine A keeps them: the
    handle of a cell it creates and a handle granted or shared to it come first, a handle it loses is dropped,
    a handle it shrinks changes in place, its end or a crash drops every handle, and a context that forces another
    out takes its handles after its own. -/
def heldStep (c : Ctx) (hs : List Handle) : Ev → List Handle
  | .alloc c' base _ gen .. => if c' = c then ⟨base, gen, true, 0⟩ :: hs else hs
  | .free c' h _ => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .grant c' d h _ => if d = c then h :: hs else if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .quarantine c' h => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .revoke c' h => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .protect c' h r => if c' = c then hs.map fun h' => if h' = h then { h' with rights := r, write := false } else h'
      else hs
  | .share _ d h => if d = c then h :: hs else hs
  | .endCtx c' => if c' = c then [] else hs
  | .crash => []
  | .preempt c₀ c' hs' => if c' = c then [] else if c₀ = c then hs ++ hs' else hs
  | _ => hs

/-- The handles context `c` holds before event `n`, in order: the events before `n` applied in the order of
    their indices, the order in which the run takes them. A `pick` reads its handle from this list. -/
def Execution.heldList (x : Execution) (c : Ctx) (n : Nat) : List Handle :=
  ((List.range n).filterMap x.event).foldl (heldStep c) []

end Gabbro.Core.Axiomatic
