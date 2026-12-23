module

public import Core.Lang.M0a.Syntax

/-
  What a program of the minimal language means. A block runs from the values of its variables, exchanges with the
  outside one event after another, and comes to an end, to a `return`, or to a statement without a meaning (`wrong`);
  a run may also be watched only up to some point (`cut`). The outside decides every answer and every refusal of
  memory. Nothing here knows the checker or the translation; an accepted program never goes wrong.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The value of a variable. -/
inductive Val where
  | word (w : Nat)
  /-- A living array with its words. -/
  | arr (ws : List Nat)
  /-- The pending answer to the question with this number. -/
  | ans (q : Nat)
  /-- An array that was freed, or an answer that was taken. -/
  | gone
  /-- A context that was started, by its number. -/
  | ctx (c : Nat)
  deriving DecidableEq

/-- The variables with their values, from the last to the first. -/
abbrev Vals := List (Name × Val)

/-- The value of `x`. -/
def Vals.find (s : Vals) (x : Name) : Option Val := (List.find? (fun v => v.1 == x) s).map Prod.snd
/-- The variables with a new value `v` of `x`, the one `find` gives. -/
def Vals.put : Vals → Name → Val → Vals
  | [], _, _ => []
  | y :: s, x, v => if y.1 == x then (y.1, v) :: s else y :: Vals.put s x v
/-- The word `x`. -/
def Vals.word (s : Vals) (x : Name) : Option Nat := match s.find x with | some (.word w) => some w | _ => none
/-- The words of the living array `a`. -/
def Vals.array (s : Vals) (a : Name) : Option (List Nat) := match s.find a with | some (.arr ws) => some ws | _ => none
/-- The number of the question whose answer `p` waits for. -/
def Vals.quest (s : Vals) (p : Name) : Option Nat := match s.find p with | some (.ans q) => some q | _ => none

/-- The number of the context `j` that was started. -/
def Vals.context (s : Vals) (j : Name) : Option Nat := match s.find j with | some (.ctx c) => some c | _ => none

/-- The result of an operator on two words, if it has one: the plain ones are those of the integers and have to be
    words again, the wrapping ones are taken modulo `2 ^ 64`. -/
def Op.run : Op → Nat → Nat → Option Nat
  | .add, a, b => if a + b < wordBound then some (a + b) else none
  | .sub, a, b => if b ≤ a then some (a - b) else none
  | .mul, a, b => if a * b < wordBound then some (a * b) else none
  | .div, a, b => if b = 0 then none else some (a / b)
  | .mod, a, b => if b = 0 then none else some (a % b)
  | .addW, a, b => some ((a + b) % wordBound)
  | .subW, a, b => some ((a + (wordBound - b)) % wordBound)
  | .mulW, a, b => some (a * b % wordBound)

/-- The value of a number, if it has one. -/
def Num.run (s : Vals) : Num → Option Nat
  | .lit n => if n < wordBound then some n else none
  | .var x => s.word x
  | .len a => (s.array a).map List.length
  | .paren e => e.run s
  | .cast e _ => e.run s
  | .bin o a b => (a.run s).bind fun x => (b.run s).bind fun y => o.run x y

/-- A comparison of two words. -/
def CmpOp.run : CmpOp → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (b < a)
  | .ge, a, b => decide (b ≤ a)

/-- Whether a comparison holds, if its sides have values. -/
def Cmp.run (s : Vals) (c : Cmp) : Option Bool :=
  (c.a.run s).bind fun x => (c.b.run s).map fun y => c.op.run x y

/-- Whether all comparisons hold: from left to right, the first that does not hold decides. -/
def cmpsRun (s : Vals) : List Cmp → Option Bool
  | [] => some true
  | c :: cs => (c.run s).bind fun b => if b then cmpsRun s cs else some false

/-- Whether a condition holds. -/
def Cond.run (s : Vals) (c : Cond) : Option Bool := cmpsRun s c.all

/-- All clauses hold. -/
def Holds (s : Vals) (cs : List Cond) : Prop := ∀ c ∈ cs, c.run s = some true

/-- The two sides of a measure that is a difference; of a single number, itself and zero. -/
def Num.sides (s : Vals) (m : Num) : Option (Nat × Nat) :=
  (m.measure.1.run s).bind fun a => match m.measure.2 with
    | none => some (a, 0)
    | some e => (e.run s).map fun b => (a, b)

/-- A measure with the sides `d` at the end of a pass is smaller than with the sides `u` at its start: both are
    differences no less than zero. -/
def Smaller (d u : Nat × Nat) : Prop := d.2 ≤ d.1 ∧ u.2 ≤ u.1 ∧ d.1 - d.2 < u.1 - u.2

/-- An exchange with the outside or with the other contexts. -/
inductive Exchange where
  /-- The word `w` goes out on channel or question `c`. -/
  | send (c w : Nat)
  /-- The program waits for an answer to question `q` from here. -/
  | ask (q : Nat)
  /-- `n` words are asked for, and granted or refused. -/
  | room (n : Nat) (granted : Bool)
  /-- A look for the answer to question `q` finds it, or nothing. -/
  | look (q : Nat) (answer : Option Nat)
  /-- Context `c` is started, or the start is refused. -/
  | start (c : Nat) (ok : Bool)
  /-- Context `c` has come to its end. -/
  | wait (c : Nat)
  /-- Point `p` of the order of start is reached. -/
  | mark (p : Nat)
  /-- What follows relies on point `p`. -/
  | require (p : Nat)
  deriving DecidableEq

/-- How the run of a block goes on: to its end with these values, to a `return`, only watched up to here, where the
    values are these, or wrong. -/
inductive Outcome where
  | fin (s : Vals)
  | ret
  | cut (s : Vals)
  | wrong

/-- The run does not reach the end of its block. -/
def Outcome.stops : Outcome → Prop
  | .fin _ => False
  | _ => True

/-- The run is not only watched up to here. -/
def Outcome.over : Outcome → Prop
  | .cut _ => False
  | _ => True

/-- The values after a block that began with `n` variables. -/
def Vals.leave (n : Nat) (s : Vals) : Vals := s.drop (s.length - n)

/-- The first statement of the block has no meaning with these values. -/
def Body.stuck (s : Vals) : Body → Prop
  | .done | .ret => False
  | .letNum _ _ _ e _ => e.run s = none
  | .setNum x e _ => e.run s = none ∨ s.word x = none
  | .letLoad _ _ a e _ => ∀ ws i, s.array a = some ws → e.run s = some i → ws.length ≤ i
  | .setLoad x a e _ => s.word x = none ∨ ∀ ws i, s.array a = some ws → e.run s = some i → ws.length ≤ i
  | .store a e f _ => f.run s = none ∨ ∀ ws i, s.array a = some ws → e.run s = some i → ws.length ≤ i
  | .alloc _ _ e _ _ => e.run s = none
  | .free a _ => s.array a = none
  | .send _ e _ => e.run s = none
  | .ask _ _ e _ => e.run s = none
  | .poll _ _ p n _ _ => s.quest p = none ∨ n = 0 ∨ wordBound ≤ n
  | .ite c _ _ | .alt c _ _ _ => c.run s = none
  | .loop c invs m _ _ => ¬ Holds s invs ∨ c.run s = none ∨ (c.run s = some true ∧ m.sides s = none)
  | .assert c _ => c.run s ≠ some true
  | .more f _ xs .. => match f, xs with
    | .start, [_, _] => False
    | .wait, [j] => s.context j = none
    | _, _ => True

/-- The first `j` looks for the answer to question `q` find nothing. -/
abbrev missed (q j : Nat) : List Exchange := List.replicate j (.look q none)

/-- The runs of a block; `num` gives the numbers of channels and questions. -/
inductive Run (num : Name → Nat) : Vals → Body → List Exchange → Outcome → Prop where
  | cut (s : Vals) (b : Body) : Run num s b [] (.cut s)
  | wrong {s : Vals} {b : Body} : b.stuck s → Run num s b [] .wrong
  | done (s : Vals) : Run num s .done [] (.fin s)
  | ret (s : Vals) : Run num s .ret [] .ret
  | letNum {s : Vals} {x : Name} {mu : Bool} {t : Option Ty} {e : Num} {k : Body} {w : Nat} {tr : List Exchange}
      {o : Outcome} : e.run s = some w → Run num ((x, .word w) :: s) k tr o → Run num s (.letNum x mu t e k) tr o
  | setNum {s : Vals} {x : Name} {e : Num} {k : Body} {v w : Nat} {tr : List Exchange} {o : Outcome} :
      s.word x = some v → e.run s = some w → Run num (s.put x (.word w)) k tr o → Run num s (.setNum x e k) tr o
  | letLoad {s : Vals} {x a : Name} {mu : Bool} {e : Num} {k : Body} {ws : List Nat} {i w : Nat}
      {tr : List Exchange} {o : Outcome} :
      s.array a = some ws → e.run s = some i → ws[i]? = some w → Run num ((x, .word w) :: s) k tr o →
      Run num s (.letLoad x mu a e k) tr o
  | setLoad {s : Vals} {x a : Name} {e : Num} {k : Body} {ws : List Nat} {i v w : Nat} {tr : List Exchange}
      {o : Outcome} :
      s.word x = some v → s.array a = some ws → e.run s = some i → ws[i]? = some w →
      Run num (s.put x (.word w)) k tr o → Run num s (.setLoad x a e k) tr o
  | store {s : Vals} {a : Name} {e f : Num} {k : Body} {ws : List Nat} {i w : Nat} {tr : List Exchange}
      {o : Outcome} :
      s.array a = some ws → e.run s = some i → i < ws.length → f.run s = some w →
      Run num (s.put a (.arr (ws.set i w))) k tr o → Run num s (.store a e f k) tr o
  /-- The memory is granted: an array of zeros. -/
  | granted {s : Vals} {a : Name} {mu : Bool} {e : Num} {h k : Body} {n : Nat} {tr : List Exchange} {o : Outcome} :
      e.run s = some n → Run num ((a, .arr (List.replicate n 0)) :: s) k tr o →
      Run num s (.alloc a mu e h k) (.room (max 1 n) true :: tr) o
  /-- The memory is refused. -/
  | refused {s : Vals} {a : Name} {mu : Bool} {e : Num} {h k : Body} {n : Nat} {tr : List Exchange} {o : Outcome} :
      e.run s = some n → Run num s h tr o → o.stops →
      Run num s (.alloc a mu e h k) (.room (max 1 n) false :: tr) o
  /-- The block for the refusal comes to its end. -/
  | refusedOn {s s' : Vals} {a : Name} {mu : Bool} {e : Num} {h k : Body} {n : Nat} {tr : List Exchange} :
      e.run s = some n → Run num s h tr (.fin s') → Run num s (.alloc a mu e h k) (.room (max 1 n) false :: tr) .wrong
  | free {s : Vals} {a : Name} {k : Body} {ws : List Nat} {tr : List Exchange} {o : Outcome} :
      s.array a = some ws → Run num (s.put a .gone) k tr o → Run num s (.free a k) tr o
  | send {s : Vals} {c : Name} {e : Num} {k : Body} {w : Nat} {tr : List Exchange} {o : Outcome} :
      e.run s = some w → Run num s k tr o → Run num s (.send c e k) (.send (num c) w :: tr) o
  | ask {s : Vals} {p q : Name} {e : Num} {k : Body} {w : Nat} {tr : List Exchange} {o : Outcome} :
      e.run s = some w → Run num ((p, .ans (num q)) :: s) k tr o →
      Run num s (.ask p q e k) (.send (num q) w :: .ask (num q) :: tr) o
  /-- The question is sent, and the run is watched no further. -/
  | askSent {s : Vals} {p q : Name} {e : Num} {k : Body} {w : Nat} : e.run s = some w →
      Run num s (.ask p q e k) [.send (num q) w] (.cut s)
  /-- The answer `w` is there at one of the first `n` looks. -/
  | answered {s : Vals} {x p : Name} {mu : Bool} {n q j w : Nat} {h k : Body} {tr : List Exchange} {o : Outcome} :
      s.quest p = some q → j < n → w < wordBound → Run num ((x, .word w) :: s.put p .gone) k tr o →
      Run num s (.poll x mu p n h k) (missed q j ++ .look q (some w) :: tr) o
  /-- No answer is there at any of the `n` looks. -/
  | late {s : Vals} {x p : Name} {mu : Bool} {n q : Nat} {h k : Body} {tr : List Exchange} {o : Outcome} :
      s.quest p = some q → Run num (s.put p .gone) h tr o → o.stops →
      Run num s (.poll x mu p n h k) (missed q n ++ tr) o
  /-- The block for the missing answer comes to its end. -/
  | lateOn {s s' : Vals} {x p : Name} {mu : Bool} {n q : Nat} {h k : Body} {tr : List Exchange} :
      s.quest p = some q → Run num (s.put p .gone) h tr (.fin s') →
      Run num s (.poll x mu p n h k) (missed q n ++ tr) .wrong
  /-- The run is watched only up to one of the looks. -/
  | looking {s : Vals} {x p : Name} {mu : Bool} {n q j : Nat} {h k : Body} :
      s.quest p = some q → j ≤ n → Run num s (.poll x mu p n h k) (missed q j) (.cut s)
  /-- The block of an `if` is left, by its end or for good; without `else` the other block is empty. -/
  | ite {s s' : Vals} {c : Cond} {b : Bool} {t k : Body} {tr tr' : List Exchange} {o : Outcome} :
      c.run s = some b → Run num s (if b then t else .done) tr (.fin s') → Run num (s'.leave s.length) k tr' o →
      Run num s (.ite c t k) (tr ++ tr') o
  | iteStop {s : Vals} {c : Cond} {b : Bool} {t k : Body} {tr : List Exchange} {o : Outcome} :
      c.run s = some b → Run num s (if b then t else .done) tr o → o.stops → Run num s (.ite c t k) tr o
  | alt {s s' : Vals} {c : Cond} {b : Bool} {t e k : Body} {tr tr' : List Exchange} {o : Outcome} :
      c.run s = some b → Run num s (if b then t else e) tr (.fin s') → Run num (s'.leave s.length) k tr' o →
      Run num s (.alt c t e k) (tr ++ tr') o
  | altStop {s : Vals} {c : Cond} {b : Bool} {t e k : Body} {tr : List Exchange} {o : Outcome} :
      c.run s = some b → Run num s (if b then t else e) tr o → o.stops → Run num s (.alt c t e k) tr o
  /-- The loop is over. -/
  | loopEnd {s : Vals} {c : Cond} {invs : List Cond} {m : Num} {b k : Body} {tr : List Exchange} {o : Outcome} :
      Holds s invs → c.run s = some false → Run num s k tr o → Run num s (.loop c invs m b k) tr o
  /-- A pass: the invariants hold and the measure has become smaller at its end. -/
  | loopPass {s s' : Vals} {c : Cond} {invs : List Cond} {m : Num} {b k : Body} {x y : Nat × Nat}
      {tr tr' : List Exchange} {o : Outcome} :
      Holds s invs → c.run s = some true → m.sides s = some x → Run num s b tr (.fin s') →
      Holds (s'.leave s.length) invs → m.sides (s'.leave s.length) = some y → Smaller y x →
      Run num (s'.leave s.length) (.loop c invs m b k) tr' o → Run num s (.loop c invs m b k) (tr ++ tr') o
  | loopStop {s : Vals} {c : Cond} {invs : List Cond} {m : Num} {b k : Body} {x : Nat × Nat} {tr : List Exchange}
      {o : Outcome} :
      Holds s invs → c.run s = some true → m.sides s = some x → Run num s b tr o → o.stops →
      Run num s (.loop c invs m b k) tr o
  /-- A pass after which an invariant does not hold, or the measure is not smaller. -/
  | loopWrong {s s' : Vals} {c : Cond} {invs : List Cond} {m : Num} {b k : Body} {x : Nat × Nat} {tr : List Exchange} :
      Holds s invs → c.run s = some true → m.sides s = some x → Run num s b tr (.fin s') →
      ¬ (Holds (s'.leave s.length) invs ∧ ∃ y, m.sides (s'.leave s.length) = some y ∧ Smaller y x) →
      Run num s (.loop c invs m b k) tr .wrong
  | assert {s : Vals} {c : Cond} {k : Body} {tr : List Exchange} {o : Outcome} :
      c.run s = some true → Run num s k tr o → Run num s (.assert c k) tr o
  /-- The context runs. -/
  | started {s : Vals} {on : Form.start.on = true} {j f : Name} {es : List Num} {b e k : Body} {tr : List Exchange}
      {o : Outcome} : Run num ((j, .ctx (num j)) :: s) k tr o →
      Run num s (.more .start on [j, f] es b e k) (.start (num j) true :: tr) o
  /-- The start is refused. -/
  | startRefused {s : Vals} {on : Form.start.on = true} {j f : Name} {es : List Num} {b e k : Body}
      {tr : List Exchange} {o : Outcome} : Run num s e tr o → o.stops →
      Run num s (.more .start on [j, f] es b e k) (.start (num j) false :: tr) o
  /-- The block for the refusal comes to its end. -/
  | startRefusedOn {s s' : Vals} {on : Form.start.on = true} {j f : Name} {es : List Num} {b e k : Body}
      {tr : List Exchange} : Run num s e tr (.fin s') →
      Run num s (.more .start on [j, f] es b e k) (.start (num j) false :: tr) .wrong
  | waited {s : Vals} {on : Form.wait.on = true} {j : Name} {es : List Num} {b e k : Body} {c : Nat}
      {tr : List Exchange} {o : Outcome} : s.context j = some c → Run num (s.put j .gone) k tr o →
      Run num s (.more .wait on [j] es b e k) (.wait c :: tr) o

/-- The initialisation of the static variables from the `n`-th on: each relies on those named after `after`, and is a
    point of the order of start. -/
def openingFrom (point : Name → Nat) : Nat → List Static → List Exchange
  | _, [] => []
  | n, s :: l => s.after.map (fun x => .require (point x)) ++ .mark n :: openingFrom point (n + 1) l

/-- The initialisation of the static variables. -/
def Prog.opening (p : Prog) : List Exchange := openingFrom p.point 1 p.statics

/-- The program runs with the exchanges `tr` to the outcome `o`: the static variables are initialised, then its entry
    starts, and where its body comes to its end the program has ended. -/
def Prog.Runs (num : Name → Nat) (p : Prog) (tr : List Exchange) (o : Outcome) : Prop :=
  (o = .cut [] ∧ tr <+: p.opening) ∨ ∃ tr', tr = p.opening ++ tr' ∧ Run num [] p.main tr' o

end Gabbro.Core.Lang.M0a
