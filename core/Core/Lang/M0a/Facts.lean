module

public import Core.Lang.M0a.Parse.Token

/-
  The facts of a place of the program: for each two values `v`, `w` the least `k` with `v <= w + k` that follows from
  the facts. Value `0` is nothing (the number zero). The table always holds what follows (shortest paths), so dropping a
  value is not looking at it any more.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The largest word. -/
abbrev maxWord : Int := 2 ^ 64 - 1

/-- A term `v + k`. -/
structure Term where
  v : Nat
  k : Int
  deriving DecidableEq, Repr

/-- The term of a number. -/
def Term.const (n : Int) : Term := ⟨0, n⟩
/-- The term is a number. -/
def Term.isConst (t : Term) : Bool := t.v == 0

/-- The facts of a place: `bot` when they contradict each other, and the table of what follows. -/
structure Facts where
  bot : Bool
  tab : Array (Array Int)

/-- The least `k` with `v <= w + k`. A value outside the table is only known to be a word. -/
def Facts.get (f : Facts) (v w : Nat) : Int := ((f.tab[v]?.bind fun r => r[w]?).getD maxWord)

/-- The table of a function. -/
def table (n : Nat) (g : Nat → Nat → Int) : Array (Array Int) :=
  Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => g i j

/-- The facts at the start: no value but zero. -/
def Facts.start : Facts := ⟨false, table 1 fun _ _ => 0⟩

/-- A new value, of which only the two facts of every value are known. -/
def Facts.fresh (f : Facts) : Term × Facts :=
  let n := f.tab.size
  (⟨n, 0⟩, { f with tab := table (n + 1) fun i j =>
    if i = n then (if j = n then 0 else maxWord + f.get 0 j)
    else if j = n then f.get i 0 else f.get i j })

/-- The least `k` with `s <= t + k`. -/
def Facts.diff (f : Facts) (s t : Term) : Int := f.get s.v t.v + s.k - t.k

/-- The fact `s <= t + k` follows. -/
def Facts.follows (f : Facts) (s t : Term) (k : Int) : Bool := f.bot || decide (f.diff s t ≤ k)

/-- Add the fact `s <= t + k`. -/
def Facts.add (f : Facts) (s t : Term) (k : Int) : Facts :=
  let c := t.k + k - s.k
  if f.bot || decide (f.get s.v t.v ≤ c) then f
  else if f.get t.v s.v + c < 0 then { f with bot := true }
  else { f with tab := table f.tab.size fun i j => min (f.get i j) (f.get i s.v + c + f.get t.v j) }

/-- The smallest value that follows for `t`. -/
def Facts.low (f : Facts) (t : Term) : Int := t.k - f.get 0 t.v
/-- The largest value that follows for `t`. -/
def Facts.high (f : Facts) (t : Term) : Int := f.get t.v 0 + t.k

/-- The facts among the values of the terms `ts` alone: value `i + 1` is `ts[i]`. -/
def Facts.view (f : Facts) (ts : List Term) : Facts :=
  let us := (Term.const 0 :: ts).toArray
  { f with tab := table us.size fun i j => f.diff (us.getD i (.const 0)) (us.getD j (.const 0)) }

/-- What follows in both. -/
def Facts.join (f g : Facts) : Facts :=
  if f.bot then g else if g.bot then f
  else ⟨false, table f.tab.size fun i j => max (f.get i j) (g.get i j)⟩

end Gabbro.Core.Lang.M0a
