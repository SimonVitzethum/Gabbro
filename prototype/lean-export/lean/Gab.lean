/-!
# What the text of a translated program rests on

Whole numbers of every width are `Int`: the checker has decided that nothing leaves its range. Slices and arrays are
`List`. A block of statements that something can leave is a `Flow`.
-/

attribute [default_instance 2000] instOfNat

/-- How many values there are. -/
def List.len {α : Type} (xs : List α) : Int := xs.length

/-- `xs[i]!` for a whole number: the value at place `i`. -/
instance {α : Type} [Inhabited α] : GetElem? (List α) Int α (fun xs i => 0 ≤ i ∧ i.toNat < xs.length) where
  getElem xs i h := xs[i.toNat]'h.2
  getElem? xs i := if 0 ≤ i then xs[i.toNat]? else none
  getElem! xs i := (if 0 ≤ i then xs[i.toNat]? else none).getD default

/-- `xs[(a, b)]!`: the part from place `a` up to place `b`. -/
instance {α : Type} : GetElem? (List α) (Int × Int) (List α) (fun _ _ => True) where
  getElem xs p _ := (xs.take p.2.toNat).drop p.1.toNat
  getElem? xs p := some ((xs.take p.2.toNat).drop p.1.toNat)
  getElem! xs p := (xs.take p.2.toNat).drop p.1.toNat

/-- Signs for bits, for numbers that are not negative. -/
instance : AndOp Int := ⟨fun a b => (a.toNat &&& b.toNat : Nat)⟩
instance : OrOp Int := ⟨fun a b => (a.toNat ||| b.toNat : Nat)⟩
instance : XorOp Int := ⟨fun a b => (a.toNat ^^^ b.toNat : Nat)⟩
instance : ShiftLeft Int := ⟨fun a b => a * 2 ^ b.toNat⟩
instance : ShiftRight Int := ⟨fun a b => a / 2 ^ b.toNat⟩

namespace Gab'

variable {α β γ σ τ ρ ε : Type}

/-- `xs` with `v` at place `i`. -/
def set (xs : List α) (i : Int) (v : α) : List α := xs.set i.toNat v
/-- A claim as a value. -/
abbrev dec (p : Prop) [Decidable p] : Bool := decide p

/-- How a block ends that something can leave: it runs on with `a`; the loop around it stops or goes on with the next
pass, its variables being `s`; the function gives `r`. -/
inductive Flow (α σ ρ : Type) where
  | go (a : α) | stop (s : σ) | again (s : σ) | ret (r : ρ)

/-- What follows a block. -/
def next (x : Flow α σ ρ) (f : α → Flow β σ ρ) : Flow β σ ρ :=
  match x with
  | .go a => f a | .stop s => .stop s | .again s => .again s | .ret r => .ret r

/-- A call that may fail, what happens then, and what follows it. -/
def must (x : Except ε α) (g : ε → β) (f : α → β) : β :=
  match x with
  | .error e => g e | .ok a => f a

/-- The value of a function. -/
def body (x : Flow Empty Empty ρ) : ρ :=
  match x with
  | .ret r => r

/-- What is known of a loop whose measure did not fall: nothing. Where a program is run it says so. -/
@[noinline] opaque lost (a : α) : α := @panic α ⟨a⟩ "a measure did not fall: this is not what the program does"

/-- `while c` with the measure `m`. -/
def «while» (s : σ) (m : σ → Int) (c : σ → Bool) (f : σ → σ) : σ :=
  if c s then
    if (m (f s)).toNat < (m s).toNat then «while» (f s) m c f else lost (f s)
  else s
termination_by (m s).toNat

/-- The same where something in it can leave it. -/
def loop (s : σ) (m : σ → Int) (c : σ → Bool) (f : σ → Flow σ σ ρ) : Flow σ τ ρ :=
  if c s then
    match f s with
    | .go t | .again t => if (m t).toNat < (m s).toNat then loop t m c f else lost (.go t)
    | .stop t => .go t
    | .ret r => .ret r
  else .go s
termination_by (m s).toNat

def eachN : Nat → Int → σ → (Int → σ → σ) → σ
  | 0, _, s, _ => s
  | n + 1, i, s, f => eachN n (i + 1) (f i s) f
/-- `for i in a ..< b`. -/
def each (a b : Int) (s : σ) (f : Int → σ → σ) : σ := eachN (b - a).toNat a s f

def eachFlowN : Nat → Int → σ → (Int → σ → Flow σ σ ρ) → Flow σ τ ρ
  | 0, _, s, _ => .go s
  | n + 1, i, s, f => match f i s with
    | .go t | .again t => eachFlowN n (i + 1) t f
    | .stop t => .go t
    | .ret r => .ret r
/-- The same where something in it can leave it. -/
def eachFlow (a b : Int) (s : σ) (f : Int → σ → Flow σ σ ρ) : Flow σ τ ρ := eachFlowN (b - a).toNat a s f

/-- `for x in xs`. -/
def every (xs : List α) (s : σ) (f : α → σ → σ) : σ := xs.foldl (fun s x => f x s) s
/-- The same where something in it can leave it. -/
def everyFlow : List α → σ → (α → σ → Flow σ σ ρ) → Flow σ τ ρ
  | [], s, _ => .go s
  | x :: xs, s, f => match f x s with
    | .go t | .again t => everyFlow xs t f
    | .stop t => .go t
    | .ret r => .ret r

end Gab'
