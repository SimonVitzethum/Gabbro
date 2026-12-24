module

public import Core.Lang.M0a.Facts
public import Core.Lang.M0a.Syntax

/-
  The decisions about numbers and conditions: names, types, and the table of the operators.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- What a variable is at a place. -/
inductive Shape where
  /-- A word of type `t`, changeable if `mu`. -/
  | word (mu : Bool) (t : Ty)
  /-- A living array, allocated where its length was at most `most`, and at least one word large. -/
  | arr (mu : Bool) (most : Nat)
  /-- The pending answer to question `q`. -/
  | ans (q : Name)
  /-- An array that was freed or an answer that was taken. -/
  | gone
  /-- A context that was started. -/
  | ctx
  /-- The guard of lock `l`, which is held. -/
  | cell (l : Nat)
  deriving DecidableEq, Repr

/-- A variable with the term of its word or of its length. -/
structure Slot where
  name : Name
  shape : Shape
  term : Term
  deriving DecidableEq, Repr

/-- The declarations as the statements need them. -/
structure Decls where
  usesMemory : Bool
  /-- The `memory` of the domain. -/
  memory : Nat
  channels : List Name
  questions : List Name
  /-- Every other name that is known everywhere. -/
  others : List Name
  /-- The functions of the contexts. -/
  workers : List Name
  /-- The locks whose places the context has, with their numbers. -/
  locks : List (Name × Nat)
  /-- The names no text may give. -/
  own : List Name

/-- The names that are known everywhere. -/
def Decls.known (g : Decls) : List Name := g.channels ++ g.questions ++ g.others ++ g.workers

/-- What is known at a place: the facts, the variables from the last to the first, and the values of the measures of
    the open loops at the start of their passes. -/
structure Place where
  facts : Facts
  vars : List Slot
  marks : List Term

/-- The variable `x`. -/
def findSlot (vars : List Slot) (x : Name) : Option Slot := vars.find? fun s => s.name == x

/-- The refusal of a name that is not the variable asked for. -/
def wrongName (g : Decls) (vars : List Slot) (x : Name) : Refusal :=
  if x == "memory".toList then (if g.usesMemory then .typeMismatch else .nameUnknown)
  else if g.known.contains x || (findSlot vars x).isSome then .typeMismatch else .nameUnknown

/-- The two sides of an operator or a comparison have one type if both have one. -/
def sameTy : Option Ty → Option Ty → Res (Option Ty)
  | some a, some b => if a = b then .ok (some a) else .error .typeMismatch
  | some a, none => .ok (some a)
  | none, t => .ok t

/-- The type a number has of its own; its names are words and living arrays. -/
def Num.ty (g : Decls) (vars : List Slot) : Num → Res (Option Ty)
  | .lit n => if n < wordBound then .ok none else .error .overflowPossible
  | .var x => match findSlot vars x with
    | some ⟨_, .word _ t, _⟩ => .ok (some t)
    | _ => .error (wrongName g vars x)
  | .len a => match findSlot vars a with
    | some ⟨_, .arr _ _, _⟩ => .ok (some .usize)
    | some ⟨_, .gone, _⟩ => .error .usedAfterMove
    | _ => .error (wrongName g vars a)
  | .paren e => e.ty g vars
  | .cast e t => do
    let _ ← e.ty g vars
    return some t
  | .bin _ a b => do sameTy (← a.ty g vars) (← b.ty g vars)

/-- The number has the type `t` of its place. -/
def Num.asked (g : Decls) (vars : List Slot) (e : Num) (t : Ty) : Res Unit := do
  match ← e.ty g vars with
  | none => return ()
  | some u => need (u == t) .typeMismatch

/-- The condition of the table for `a o b`; a wrapping operator has that of its plain one. -/
def Op.fits (o : Op) (f : Facts) (a b : Term) : Bool :=
  match o with
  | .add | .addW => decide (f.high a + f.high b ≤ maxWord)
  | .sub | .subW => decide (f.diff b a ≤ 0)
  | .mul | .mulW => decide (f.high a * f.high b ≤ maxWord)
  | .div | .mod => decide (1 ≤ f.low b)

/-- The operator wraps, so it has no condition. -/
def Op.wraps : Op → Bool
  | .addW | .subW | .mulW => true
  | _ => false

/-- The refusal where the condition of the table does not follow. -/
def Op.refusal : Op → Refusal
  | .div | .mod => .divisionByZero
  | _ => .overflowPossible

/-- The result of `a o b` for two numbers that fit. -/
def Op.const (o : Op) (a b : Int) : Int :=
  match o with
  | .add | .addW => a + b
  | .sub | .subW => a - b
  | .mul | .mulW => a * b
  | .div => a / b
  | .mod => a % b

/-- The result of `a o b` where it is a term already known. -/
def Op.known (o : Op) (a b : Term) : Option Term :=
  if a.isConst && b.isConst then some (.const (o.const a.k b.k))
  else match o with
    | .add | .addW => if b.isConst then some ⟨a.v, a.k + b.k⟩ else if a.isConst then some ⟨b.v, b.k + a.k⟩ else none
    | .sub | .subW =>
      if b.isConst then some ⟨a.v, a.k - b.k⟩ else if a.v = b.v then some (.const (a.k - b.k)) else none
    | _ => none

/-- The facts about the result `r` of `a o b` where its condition follows in `f`. -/
def Op.facts (o : Op) (f : Facts) (a b r : Term) : List (Term × Term × Int) :=
  let a0 := max 0 (f.low a)
  let a1 := f.high a
  let b0 := max 0 (f.low b)
  let b1 := f.high b
  let z := Term.const 0
  match o with
  | .add | .addW => [(a, r, -b0), (r, a, b1), (b, r, -a0), (r, b, a1)]
  | .sub | .subW => [(z, r, f.diff b a), (r, z, f.diff a b), (a, r, b1), (r, a, -b0)]
  | .mul | .mulW => [(z, r, -(a0 * b0)), (r, z, a1 * b1)] ++ (if 1 ≤ b0 then [(a, r, 0)] else []) ++
      (if 1 ≤ a0 then [(b, r, 0)] else [])
  | .div => [(z, r, -(a0 / b1)), (r, z, a1 / b0), (r, a, 0)]
  | .mod => [(r, a, 0), (r, b, -1)]

/-- Add the facts one after another. -/
def Facts.addAll (f : Facts) (l : List (Term × Term × Int)) : Facts := l.foldl (fun f x => f.add x.1 x.2.1 x.2.2) f

/-- The term of `a o b` and the facts after it. In a clause (`cl`) the result has to be a term already known; where the
    facts contradict each other an operator with a side that is no number gives a new value. -/
def Op.eval (cl : Bool) (o : Op) (f : Facts) (a b : Term) : Res (Term × Facts) :=
  if f.bot && !(a.isConst && b.isConst) then .ok f.fresh
  else if o.fits f a b then
    match o.known a b with
    | some t => .ok (t, f)
    | none => if cl then .error .notInModel else
      let (r, g) := f.fresh
      .ok (r, g.addAll (o.facts f a b r))
  else if cl then .error .notInModel
  else if o.wraps then .ok f.fresh
  else .error o.refusal

/-- The term of a number whose names are words and living arrays, and the facts after it. -/
def Num.eval (cl : Bool) (vars : List Slot) : Num → Facts → Res (Term × Facts)
  | .lit n, f => .ok (.const n, f)
  | .var x, f | .len x, f => match findSlot vars x with
    | some s => .ok (s.term, f)
    | none => .error .nameUnknown
  | .paren e, f | .cast e _, f => e.eval cl vars f
  | .bin o a b, f => do
    let (s, f) ← a.eval cl vars f
    let (t, f) ← b.eval cl vars f
    o.eval cl f s t

/-- The comparison `s o t` follows. -/
def CmpOp.follows (o : CmpOp) (f : Facts) (s t : Term) : Bool :=
  match o with
  | .eq => f.follows s t 0 && f.follows t s 0
  | .ne => f.follows s t (-1) || f.follows t s (-1)
  | .lt => f.follows s t (-1)
  | .le => f.follows s t 0
  | .gt => f.follows t s (-1)
  | .ge => f.follows t s 0

/-- Add the comparison `s o t` as a fact. -/
def CmpOp.assume (o : CmpOp) (f : Facts) (s t : Term) : Facts :=
  match o with
  | .eq => (f.add s t 0).add t s 0
  | .ne => if f.follows s t 0 then f.add s t (-1) else if f.follows t s 0 then f.add t s (-1) else f
  | .lt => f.add s t (-1)
  | .le => f.add s t 0
  | .gt => f.add t s (-1)
  | .ge => f.add t s 0

/-- The opposite of a comparison. -/
def CmpOp.opposite : CmpOp → CmpOp
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le

/-- The comparison has two sides of one type. -/
def Cmp.ty (g : Decls) (vars : List Slot) (c : Cmp) : Res Unit := do
  need (← sameTy (← c.a.ty g vars) (← c.b.ty g vars)).isSome .typeNeeded

/-- Every comparison of a condition has two sides of one type. -/
def Cond.ty (g : Decls) (vars : List Slot) (c : Cond) : Res Unit := c.all.forM (Cmp.ty g vars)

/-- How a comparison becomes a fact: as a premise, or only after it follows (with the refusal otherwise). -/
abbrev Demand := Option Refusal

/-- The facts after the comparisons `cs` hold, each decided with those before it. -/
def assumeAll (cl : Bool) (d : Demand) (vars : List Slot) : List Cmp → Facts → Res Facts
  | [], f => .ok f
  | c :: cs, f => do
    let (s, f) ← c.a.eval cl vars f
    let (t, f) ← c.b.eval cl vars f
    match d with
    | none => pure ()
    | some r => need (c.op.follows f s t) r
    assumeAll cl d vars cs (c.op.assume f s t)

/-- The facts where the condition does not hold: if it is one comparison, its opposite. -/
def Cond.unless (c : Cond) (vars : List Slot) (f : Facts) : Res Facts :=
  match c.more with
  | [] => assumeAll false none vars [⟨c.first.op.opposite, c.first.a, c.first.b⟩] f
  | _ :: _ => .ok f

/-- The facts after the clauses `cs`, one after another. -/
def clauses (d : Demand) (vars : List Slot) (cs : List Cond) (f : Facts) : Res Facts :=
  cs.foldlM (fun f c => assumeAll true d vars c.all f) f

end Gabbro.Core.Lang.M0a
