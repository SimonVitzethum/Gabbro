module

public import Core.Lang.M0a.Forms.Source
public import Core.Lang.M0a.Parse.Token

/-
  The abstract syntax of the minimal language. The statements of a block are one inductive family in which every form
  carries the statements after it, so a proof over programs is a structural induction with one case a form, and a later
  stage adds constructors at the end.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The types of words. -/
inductive Ty where
  | u64 | usize
  deriving DecidableEq, Repr

/-- The operators between numbers; the last three wrap. -/
inductive Op where
  | add | sub | mul | div | mod | addW | subW | mulW
  deriving DecidableEq, Repr

/-- The comparisons. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- A number. -/
inductive Num where
  | lit (n : Nat)
  | var (x : Name)
  | len (a : Name)
  | paren (e : Num)
  | cast (e : Num) (t : Ty)
  | bin (o : Op) (a b : Num)
  deriving DecidableEq, Repr

/-- A comparison of two numbers. -/
structure Cmp where
  op : CmpOp
  a : Num
  b : Num
  deriving DecidableEq, Repr

/-- A condition: its comparisons from left to right, at least one. -/
structure Cond where
  first : Cmp
  more : List Cmp
  deriving DecidableEq, Repr

/-- All comparisons of a condition. -/
def Cond.all (c : Cond) : List Cmp := c.first :: c.more

/-- The statements of a block, each form with the statements `k` after it. -/
inductive Body where
  /-- The end of the block. -/
  | done
  /-- `return;` -/
  | ret
  /-- `let x: t = e;` -/
  | letNum (x : Name) (mu : Bool) (t : Option Ty) (e : Num) (k : Body)
  /-- `x = e;` -/
  | setNum (x : Name) (e : Num) (k : Body)
  /-- `let x = a[e];` -/
  | letLoad (x : Name) (mu : Bool) (a : Name) (e : Num) (k : Body)
  /-- `x = a[e];` -/
  | setLoad (x a : Name) (e : Num) (k : Body)
  /-- `a[e] = f;` -/
  | store (a : Name) (e f : Num) (k : Body)
  /-- `let a = memory.allocate_slice::[u64](e) else {h}` -/
  | alloc (a : Name) (mu : Bool) (e : Num) (h k : Body)
  /-- `a.free();` -/
  | free (a : Name) (k : Body)
  /-- `c.send(e);` -/
  | send (c : Name) (e : Num) (k : Body)
  /-- `let p = q.ask(e);` -/
  | ask (p q : Name) (e : Num) (k : Body)
  /-- `let x = p.poll(n) else {h}` -/
  | poll (x : Name) (mu : Bool) (p : Name) (n : Nat) (h k : Body)
  /-- `if c {t}` -/
  | ite (c : Cond) (t k : Body)
  /-- `if c {t} else {e}` -/
  | alt (c : Cond) (t e k : Body)
  /-- `while c invariant .. decreases m {b}` -/
  | loop (c : Cond) (invs : List Cond) (m : Num) (b k : Body)
  /-- `assert c;` -/
  | assert (c : Cond) (k : Body)
  /-- A statement of a thin form with its names and numbers, its block, the block after `else`, and what follows. -/
  | more (f : Form) (on : f.on = true) (xs : List Name) (es : List Num) (b e k : Body)
  deriving DecidableEq, Repr

/-- The parts of a measure: without parentheses and `as` around it, the two sides of a `-`, else the number itself. -/
def Num.measure : Num → Num × Option Num
  | .paren e => e.measure
  | .cast e _ => e.measure
  | .bin .sub a b => (a, some b)
  | e => (e, none)

/-- Whether the control never reaches the end of a block: its last statement is `return`, or an `if` whose blocks both
    end. -/
def Body.ends : Body → Bool
  | .done => false
  | .ret => true
  | .alt _ t e .done => t.ends && e.ends
  | .alt _ _ _ k => k.ends
  | .letNum _ _ _ _ k | .setNum _ _ k | .letLoad _ _ _ _ k | .setLoad _ _ _ k | .store _ _ _ k
  | .alloc _ _ _ _ k | .free _ k | .send _ _ k | .ask _ _ _ k | .poll _ _ _ _ _ k | .ite _ _ k
  | .loop _ _ _ _ k | .assert _ k | .more _ _ _ _ _ _ k => k.ends

/-- The block has no `while`, however deep. -/
def Body.whileless : Body → Bool
  | .done | .ret => true
  | .letNum _ _ _ _ k | .setNum _ _ k | .letLoad _ _ _ _ k | .setLoad _ _ _ k | .store _ _ _ k | .free _ k
  | .send _ _ k | .ask _ _ _ k | .assert _ k => k.whileless
  | .alloc _ _ _ h k | .poll _ _ _ _ h k | .ite _ h k => h.whileless && k.whileless
  | .alt _ t e k => t.whileless && e.whileless && k.whileless
  | .loop .. => false
  | .more _ _ _ _ b e k => b.whileless && e.whileless && k.whileless

/-- The variables a block assigns, however deep. -/
def Body.assigned : Body → List Name
  | .done | .ret => []
  | .setNum x _ k | .setLoad x _ _ k => x :: k.assigned
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .send _ _ k | .ask _ _ _ k
  | .assert _ k => k.assigned
  | .alloc _ _ _ h k | .poll _ _ _ _ h k | .ite _ h k | .loop _ _ _ h k => h.assigned ++ k.assigned
  | .alt _ t e k => t.assigned ++ e.assigned ++ k.assigned
  | .more _ _ _ _ b e k => b.assigned ++ e.assigned ++ k.assigned

/-- The channels a block sends to and the questions it asks, once for each place. -/
def Body.exchanges : Body → List Name
  | .done | .ret => []
  | .send c _ k | .ask _ c _ k => c :: k.exchanges
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k => k.exchanges
  | .alloc _ _ _ h k | .poll _ _ _ _ h k | .ite _ h k | .loop _ _ _ h k => h.exchanges ++ k.exchanges
  | .alt _ t e k => t.exchanges ++ e.exchanges ++ k.exchanges
  | .more _ _ _ _ b e k => b.exchanges ++ e.exchanges ++ k.exchanges

/-- The questions a block asks, once for each place. -/
def Body.asked : Body → List Name
  | .done | .ret => []
  | .ask _ q _ k => q :: k.asked
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k | .send _ _ k => k.asked
  | .alloc _ _ _ h k | .poll _ _ _ _ h k | .ite _ h k | .loop _ _ _ h k => h.asked ++ k.asked
  | .alt _ t e k => t.asked ++ e.asked ++ k.asked
  | .more _ _ _ _ b e k => b.asked ++ e.asked ++ k.asked

/-- No allocation, no question and no start stands inside a loop (`inLoop`: the block is inside one). -/
def Body.placesOk (inLoop : Bool) : Body → Bool
  | .done | .ret => true
  | .alloc _ _ _ h k => !inLoop && h.placesOk inLoop && k.placesOk inLoop
  | .ask _ _ _ k => !inLoop && k.placesOk inLoop
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k | .send _ _ k => k.placesOk inLoop
  | .poll _ _ _ _ h k | .ite _ h k => h.placesOk inLoop && k.placesOk inLoop
  | .loop _ _ _ b k => b.placesOk true && k.placesOk inLoop
  | .alt _ t e k => t.placesOk inLoop && e.placesOk inLoop && k.placesOk inLoop
  | .more f _ _ _ b e k =>
    (f != .start || !inLoop) && b.placesOk inLoop && e.placesOk inLoop && k.placesOk inLoop

/-- The contexts a block starts, once for each place: the name of the handle, and the function the context runs. -/
def Body.started : Body → List (Name × Name)
  | .done | .ret => []
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k | .send _ _ k | .ask _ _ _ k => k.started
  | .alloc _ _ _ h k | .poll _ _ _ _ h k | .ite _ h k | .loop _ _ _ h k => h.started ++ k.started
  | .alt _ t e k => t.started ++ e.started ++ k.started
  | .more f _ xs _ b e k =>
    (match f, xs with | .start, [j, g] => [(j, g)] | _, _ => []) ++ b.started ++ e.started ++ k.started

/-- Whether a block starts a context. -/
def Body.starts : Body → Bool
  | .done | .ret => false
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k | .send _ _ k | .ask _ _ _ k => k.starts
  | .alloc _ _ _ h k | .poll _ _ _ _ h k | .ite _ h k | .loop _ _ _ h k => h.starts || k.starts
  | .alt _ t e k => t.starts || e.starts || k.starts
  | .more f _ _ _ b e k => f == .start || b.starts || e.starts || k.starts

/-- The name of the word behind the guard `g`: `*g`, which no text gives to a variable. -/
def guarded (g : Name) : Name := '*' :: g

/-- The locks a block takes, once for each place. -/
def Body.takes : Body → List Name
  | .done | .ret => []
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k | .send _ _ k | .ask _ _ _ k => k.takes
  | .alloc _ _ _ h k | .poll _ _ _ _ h k | .ite _ h k | .loop _ _ _ h k => h.takes ++ k.takes
  | .alt _ t e k => t.takes ++ e.takes ++ k.takes
  | .more f _ xs _ b e k =>
    (match f, xs with | .lock, [_, x] => [x] | _, _ => []) ++ b.takes ++ e.takes ++ k.takes

/-- The numbers of the names of a program, as one context needs them: of the channels and questions, of the contexts
    the handles stand for, and of the locks. -/
structure Numbers where
  of : Name → Nat
  /-- The locks whose places a context gets when it is started. -/
  gifts : Nat → List Nat := fun _ => []
  /-- The locks whose places this context has. -/
  locks : List Nat := []
  /-- The locks whose places this context made, and gives up at its end. -/
  drops : List Nat := []
  /-- The locks whose handles this context was given, and gives back at its end. -/
  backs : List Nat := []

instance : CoeFun Numbers fun _ => Name → Nat := ⟨Numbers.of⟩

/-- A declaration of a thin form with its names and numbers, and the body of its function. -/
structure Item where
  kind : ItemKind
  on : kind.on = true
  names : List Name
  nums : List Nat
  body : Body
  deriving DecidableEq, Repr

/-- A static variable: its name, its value, and the names of those that are initialised before it. -/
structure Static where
  name : Name
  value : Nat
  after : List Name
  deriving DecidableEq, Repr

/-- The function of the contexts a program starts: its name, the name of its domain, the most of them at once, and
    its body. -/
structure Worker where
  name : Name
  home : Name
  count : Nat
  body : Body
  deriving DecidableEq, Repr

/-- The declaration as one of a static variable. -/
def Item.static? (i : Item) : Option Static :=
  match i.kind, i.names, i.nums with
  | .plain, x :: ys, [v] => some ⟨x, v, ys⟩
  | _, _, _ => none

/-- A lock with its value: its name, the value at the start, and the names of those that are initialised before it. -/
structure LockDecl where
  name : Name
  value : Nat
  after : List Name
  deriving DecidableEq, Repr

/-- The declaration as one of a lock. -/
def Item.lock? (i : Item) : Option LockDecl :=
  match i.kind, i.names, i.nums with
  | .locked, x :: ys, [v] => some ⟨x, v, ys⟩
  | _, _, _ => none

/-- The declaration as one of a worker. -/
def Item.worker? (i : Item) : Option Worker :=
  match i.kind, i.names, i.nums with
  | .worker, [f, d], [n] => some ⟨f, d, n, i.body⟩
  | _, _, _ => none

/-- A channel or a question that goes to a party. -/
structure Link where
  name : Name
  isQuestion : Bool
  party : Name
  deriving DecidableEq, Repr

/-- A program: its declarations in the order of the text, by kind, and the body of its entry. -/
structure Prog where
  /-- The names of the domains with their `memory` in words, eight bytes each; a program has one. -/
  domains : List (Name × Nat)
  parties : List Name
  links : List Link
  entry : Name
  /-- The domain the entry starts in. -/
  home : Name
  body : Body
  /-- The declarations of the thin forms. -/
  items : List Item
  deriving DecidableEq, Repr

/-- The static variables of a program. -/
def Prog.statics (p : Prog) : List Static := p.items.filterMap Item.static?

/-- The place of the static variable `x` in the order of start, from 1. -/
def Prog.point (p : Prog) (x : Name) : Nat := (p.statics.map Static.name).findIdx (· == x) + 1

/-- The workers of a program. -/
def Prog.workers (p : Prog) : List Worker := p.items.filterMap Item.worker?

/-- A block after the static variables `l`. No statement assigns a static variable, so its value is the one the text
    gives it, in every context. -/
def Body.under : List Static → Body → Body
  | [], b => b
  | s :: l, b => .letNum s.name false (some .u64) (.lit s.value) (Body.under l b)

/-- The locks of a program. -/
def Prog.locks (p : Prog) : List LockDecl := p.items.filterMap Item.lock?

/-- The locks with their numbers, from `n` on. -/
def numbered : Nat → List LockDecl → List (LockDecl × Nat)
  | _, [] => []
  | n, x :: l => (x, n) :: numbered (n + 1) l

/-- The locks of a program with their numbers: their places in the text, from 1. It is their order too. -/
def Prog.latches (p : Prog) : List (LockDecl × Nat) := numbered 1 p.locks

/-- The locks of a program with the values at the start. -/
def Prog.places (p : Prog) : List (Nat × Nat) := p.latches.map fun l => (l.2, l.1.value)

/-- The locks the block names, with their numbers. -/
def Prog.heldBy (p : Prog) (b : Body) : List (LockDecl × Nat) := p.latches.filter fun l => b.takes.contains l.1.name

/-- The block with `return` as its last statement. -/
def Body.closed : Body → Body
  | .done | .ret => .ret
  | .letNum x mu t e k => .letNum x mu t e k.closed
  | .setNum x e k => .setNum x e k.closed
  | .letLoad x mu a e k => .letLoad x mu a e k.closed
  | .setLoad x a e k => .setLoad x a e k.closed
  | .store a e f k => .store a e f k.closed
  | .alloc a mu e h k => .alloc a mu e h k.closed
  | .free a k => .free a k.closed
  | .send c e k => .send c e k.closed
  | .ask p q e k => .ask p q e k.closed
  | .poll x mu p n h k => .poll x mu p n h k.closed
  | .ite c t k => .ite c t k.closed
  | .alt c t e k => .alt c t e k.closed
  | .loop c invs m b k => .loop c invs m b k.closed
  | .assert c k => .assert c k.closed
  | .more f on xs es b e k => .more f on xs es b e k.closed

/-- The body of a context that has places of locks ends with `return`, which gives them up. -/
def Body.sealed (l : List (LockDecl × Nat)) (b : Body) : Body := if l.isEmpty || b.ends then b else b.closed

/-- The body of the entry, after the static variables. -/
def Prog.main (p : Prog) : Body := .under p.statics (p.body.sealed p.latches)

/-- The bodies of the contexts the entry starts, in the order of the places that start them. -/
def Prog.crew (p : Prog) : List Body := p.body.started.map fun x =>
  let b := ((p.workers.find? fun w => w.name == x.2).map Worker.body).getD .done
  .under p.statics (b.sealed (p.heldBy b))

end Gabbro.Core.Lang.M0a
