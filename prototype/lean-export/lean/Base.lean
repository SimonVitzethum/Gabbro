/-!
# What the text of a translated program rests on

Whole numbers of every width are `Int`: the checker has decided that nothing leaves its range where the program says a plain
sign; the other signs name the width. Slices and arrays are `List`. A block of statements that something can leave is a `Flow`.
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

/-- `a << n` and `a >> n`, exactly. -/
instance : ShiftLeft Int := ⟨fun a b => a * 2 ^ b.toNat⟩
instance : ShiftRight Int := ⟨fun a b => a / 2 ^ b.toNat⟩

namespace Gab'

variable {α β γ σ τ ρ ε : Type}

universe u

/-- The whole numbers of so many bits, with a sign or without. -/
structure Width where
  bits : Nat
  signed : Bool

@[reducible] def u8 : Width := ⟨8, false⟩
@[reducible] def u16 : Width := ⟨16, false⟩
@[reducible] def u32 : Width := ⟨32, false⟩
@[reducible] def u64 : Width := ⟨64, false⟩
@[reducible] def u128 : Width := ⟨128, false⟩
@[reducible] def i8 : Width := ⟨8, true⟩
@[reducible] def i16 : Width := ⟨16, true⟩
@[reducible] def i32 : Width := ⟨32, true⟩
@[reducible] def i64 : Width := ⟨64, true⟩
@[reducible] def i128 : Width := ⟨128, true⟩

namespace Width
def least (w : Width) : Int := if w.signed then -(2 ^ (w.bits - 1)) else 0
def most (w : Width) : Int := if w.signed then 2 ^ (w.bits - 1) - 1 else 2 ^ w.bits - 1
end Width

/-- The number of this width with the same last bits. -/
def wrap (w : Width) (x : Int) : Int :=
  if w.signed then (x + 2 ^ (w.bits - 1)) % 2 ^ w.bits - 2 ^ (w.bits - 1) else x % 2 ^ w.bits
/-- The nearest number of this width. -/
def saturate (w : Width) (x : Int) : Int := max w.least (min w.most x)
/-- The number if it has this width, else the error, which has no parts. -/
def checked {ε : Type} [Inhabited ε] (w : Width) (x : Int) : Except ε Int :=
  if w.least ≤ x ∧ x ≤ w.most then .ok x else .error default

/-- The bits of a number, and the number that they are. -/
def bitsOf (w : Width) (x : Int) : Nat := (x % 2 ^ w.bits).toNat
def ofBits (w : Width) (n : Nat) : Int := wrap w n
def and (w : Width) (a b : Int) : Int := ofBits w (bitsOf w a &&& bitsOf w b)
def or (w : Width) (a b : Int) : Int := ofBits w (bitsOf w a ||| bitsOf w b)
def xor (w : Width) (a b : Int) : Int := ofBits w (bitsOf w a ^^^ bitsOf w b)
def not (w : Width) (a : Int) : Int := ofBits w (2 ^ w.bits - 1 - bitsOf w a)

/-- The `n` numbers of `bits` bits that `x` is made of, the first one in its highest bits, in front of `xs`. -/
def unpack (bits : Nat) : Nat → Nat → List Int → List Int
  | 0, _, xs => xs
  | n + 1, x, xs => unpack bits n (x / 2 ^ bits) (Int.ofNat (x % 2 ^ bits) :: xs)
/-- A long table of numbers. -/
def table (bits n x : Nat) : List Int := unpack bits n x []

/-- The list with `x` in new places behind it, until it has `n`. -/
def padded (xs : List α) (n : Int) (x : α) : List α := xs ++ List.replicate (n.toNat - xs.length) x

/-- `xs` with `v` at place `i`. -/
def set (xs : List α) (i : Int) (v : α) : List α := xs.set i.toNat v
/-- `xs` with the values `vs` from place `i` on. -/
def setRange (xs : List α) (i : Int) (vs : List α) : List α := xs.take i.toNat ++ vs ++ xs.drop (i.toNat + vs.length)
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

/-- The value of a function. -/
def body (x : Flow Empty Empty ρ) : ρ :=
  match x with
  | .ret r => r

/-- One pass of a loop: the state behind it, and whether another pass may follow; or what the function gives. -/
inductive Pass (σ ρ : Type) where
  | more (s : σ) | over (s : σ) | ret (r : ρ)

def pass (c : σ → Bool) (f : σ → Flow σ σ ρ) (s : σ) : Pass σ ρ :=
  if c s then
    match f s with
    | .go t | .again t => .more t
    | .stop t => .over t
    | .ret r => .ret r
  else .over s

/-- At most `n` passes; `none` where that is not the end. -/
def passes (c : σ → Bool) (f : σ → Flow σ σ ρ) : Nat → σ → Option (Flow σ τ ρ)
  | 0, _ => none
  | n + 1, s => match pass c f s with
    | .more t => passes c f n t
    | .over t => some (.go t)
    | .ret r => some (.ret r)

/-- What the loop does if it ends; one that never ends has no state behind it, and here it is the first one. -/
unsafe def loopRun (s : σ) (c : σ → Bool) (f : σ → Flow σ σ ρ) : Flow σ τ ρ :=
  match pass c f s with
  | .more t => loopRun t c f
  | .over t => .go t
  | .ret r => .ret r

open Classical in
@[implemented_by loopRun]
def loop (s : σ) (c : σ → Bool) (f : σ → Flow σ σ ρ) : Flow σ τ ρ :=
  if h : ∃ n, (passes (τ := τ) c f n s).isSome then (passes c f (Classical.choose h) s).getD (.go s) else .go s

theorem passes_mono {c : σ → Bool} {f : σ → Flow σ σ ρ} {n m : Nat} {s : σ} {x : Flow σ τ ρ} (h : passes c f n s = some x)
    (le : n ≤ m) : passes c f m s = some x := by
  induction n generalizing m s with
  | zero => cases h
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [passes] at h ⊢
    cases hp : pass c f s with
    | more t => simp only [hp] at h ⊢; exact ih h (by omega)
    | over t => simp only [hp] at h ⊢; exact h
    | ret r => simp only [hp] at h ⊢; exact h

theorem loop_of {c : σ → Bool} {f : σ → Flow σ σ ρ} {n : Nat} {s : σ} {x : Flow σ τ ρ} (h : passes c f n s = some x) :
    loop s c f = x := by
  have ex : ∃ n, (passes (τ := τ) c f n s).isSome := ⟨n, by rw [h]; rfl⟩
  unfold loop
  rw [dite_eq_left ex]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Classical.choose_spec ex)
  have a := passes_mono hy (Nat.le_max_left _ n)
  have b := passes_mono h (Nat.le_max_right (Classical.choose ex) n)
  rw [hy, Option.getD_some]
  exact Option.some.inj (a.symm.trans b)

/-- `while c`. -/
def «while» (s : σ) (c : σ → Bool) (f : σ → σ) : σ :=
  match loop (τ := Empty) (ρ := Empty) s c (fun s => .go (f s)) with
  | .go t => t | .stop e => nomatch e | .again e => nomatch e | .ret e => nomatch e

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
def every {α : Type u} (xs : List α) (s : σ) (f : α → σ → σ) : σ := xs.foldl (fun s x => f x s) s
/-- The same where something in it can leave it. -/
def everyFlow {α : Type u} : List α → σ → (α → σ → Flow σ σ ρ) → Flow σ τ ρ
  | [], s, _ => .go s
  | x :: xs, s, f => match f x s with
    | .go t | .again t => everyFlow xs t f
    | .stop t => .go t
    | .ret r => .ret r

/-- The numbers from `a` up to `b`, the last one first. -/
def down (a b : Int) : List Int := (List.range (b - a).toNat).reverse.map fun (n : Nat) => a + Int.ofNat n
/-- Each value with its place. -/
def counted (xs : List α) : List (Int × α) := xs.zipIdx.map fun p => ((p.2 : Int), p.1)

private theorem inside (a b : Int) (p : Int → Prop) :
    (∀ n : Nat, n < (b - a).toNat → p (a + n)) ↔ ∀ i, a ≤ i → i < b → p i := by
  constructor
  · intro h i low high
    have e : a + ((i - a).toNat : Int) = i := by omega
    exact e ▸ h (i - a).toNat (by omega)
  · intro h n less
    exact h _ (by omega) (by omega)

/-- What a program says about all numbers of a range, or about one of them, can be looked up. -/
instance (a b : Int) (p : Int → Prop) [DecidablePred p] : Decidable (∀ i, a ≤ i → i < b → p i) :=
  decidable_of_iff _ (inside a b p)
instance (a b : Int) (p : Int → Prop) [DecidablePred p] : Decidable (∃ i, a ≤ i ∧ i < b ∧ p i) :=
  decidable_of_iff (¬ ∀ i, a ≤ i → i < b → ¬ p i) <| by
    constructor
    · intro h
      apply Classical.byContradiction
      intro no
      exact h fun i low high holds => no ⟨i, low, high, holds⟩
    · rintro ⟨i, low, high, holds⟩ all
      exact all i low high holds

/-- No program compares functions or values that hold themselves; a run that did would stop. -/
unsafe def anyEqRun {α : Type u} (a b : α) : Decidable (a = b) := unsafeCast (panic! "compared" : Bool)

open Classical in
@[implemented_by anyEqRun]
def anyEq {α : Type u} (a b : α) : Decidable (a = b) := propDecidable _

instance (priority := low) {α : Type u} : DecidableEq α := anyEq

/-- What a program does that asks the world for something: it gives a value, or asks `o` about `x` and goes on with the
answer; `cut` is a run that is not at its end there. -/
inductive Act (α : Type) : Type 1 where
  | give (a : α)
  | cut
  | ask {X Y : Type} (o : String) (x : X) (k : Y → Act α)

instance : Inhabited (Act α) := ⟨.cut⟩

namespace A

def bind (x : Act α) (f : α → Act β) : Act β :=
  match x with
  | .give a => f a
  | .cut => .cut
  | .ask o x k => .ask o x fun y => bind (k y) f

/-- Asks `o` about `x`. -/
def request (o : String) (x : X) : Act α := .ask o x .give
/-- What a place has that others may write; the program says of it only what it was at first. -/
def load (_was : α) (which : X) : Act α := request "load" which

def pure (x : α) : Act α := .give x
def go (a : α) : Act (Flow α σ ρ) := .give (.go a)
def stop (s : σ) : Act (Flow α σ ρ) := .give (.stop s)
def again (s : σ) : Act (Flow α σ ρ) := .give (.again s)
def ret (r : ρ) : Act (Flow α σ ρ) := .give (.ret r)

def next (x : Act (Flow α σ ρ)) (f : α → Act (Flow β σ ρ)) : Act (Flow β σ ρ) :=
  bind x fun
    | .go a => f a | .stop s => stop s | .again s => again s | .ret r => ret r

def body (x : Act (Flow Empty Empty ρ)) : Act ρ :=
  bind x fun
    | .ret r => .give r

def passes (c : σ → Bool) (f : σ → Act (Flow σ σ ρ)) : Nat → σ → Act (Flow σ τ ρ)
  | 0, _ => .cut
  | n + 1, s =>
    if c s then
      bind (f s) fun
        | .go t | .again t => passes c f n t
        | .stop t => go t
        | .ret r => ret r
    else go s

/-- `while c`: the world says after how many passes the run is looked at. A loop that ends sooner is at its end. -/
def loop (s : σ) (c : σ → Bool) (f : σ → Act (Flow σ σ ρ)) : Act (Flow σ τ ρ) :=
  bind (request "passes" ()) fun n => passes c f n s

def eachFlowN : Nat → Int → σ → (Int → σ → Act (Flow σ σ ρ)) → Act (Flow σ τ ρ)
  | 0, _, s, _ => go s
  | n + 1, i, s, f => bind (f i s) fun
    | .go t | .again t => eachFlowN n (i + 1) t f
    | .stop t => go t
    | .ret r => ret r
/-- `for i in a ..< b`. -/
def eachFlow (a b : Int) (s : σ) (f : Int → σ → Act (Flow σ σ ρ)) : Act (Flow σ τ ρ) := eachFlowN (b - a).toNat a s f

/-- `for x in xs`. -/
def everyFlow {α : Type u} : List α → σ → (α → σ → Act (Flow σ σ ρ)) → Act (Flow σ τ ρ)
  | [], s, _ => go s
  | x :: xs, s, f => bind (f x s) fun
    | .go t | .again t => everyFlow xs t f
    | .stop t => go t
    | .ret r => ret r

end A

/-- A function that asks nothing, where one that may ask is wanted. -/
def lift1 {X1 : Type} (f : X1 → α) : X1 → Act α := fun x1 => .give (f x1)
def lift2 {X1 X2 : Type} (f : X1 → X2 → α) : X1 → X2 → Act α := fun x1 x2 => .give (f x1 x2)
def lift3 {X1 X2 X3 : Type} (f : X1 → X2 → X3 → α) : X1 → X2 → X3 → Act α := fun x1 x2 x3 => .give (f x1 x2 x3)
def lift4 {X1 X2 X3 X4 : Type} (f : X1 → X2 → X3 → X4 → α) : X1 → X2 → X3 → X4 → Act α := fun x1 x2 x3 x4 => .give (f x1 x2 x3 x4)
def lift5 {X1 X2 X3 X4 X5 : Type} (f : X1 → X2 → X3 → X4 → X5 → α) : X1 → X2 → X3 → X4 → X5 → Act α := fun x1 x2 x3 x4 x5 => .give (f x1 x2 x3 x4 x5)
def lift6 {X1 X2 X3 X4 X5 X6 : Type} (f : X1 → X2 → X3 → X4 → X5 → X6 → α) : X1 → X2 → X3 → X4 → X5 → X6 → Act α := fun x1 x2 x3 x4 x5 x6 => .give (f x1 x2 x3 x4 x5 x6)
def lift7 {X1 X2 X3 X4 X5 X6 X7 : Type} (f : X1 → X2 → X3 → X4 → X5 → X6 → X7 → α) : X1 → X2 → X3 → X4 → X5 → X6 → X7 → Act α := fun x1 x2 x3 x4 x5 x6 x7 => .give (f x1 x2 x3 x4 x5 x6 x7)
def lift8 {X1 X2 X3 X4 X5 X6 X7 X8 : Type} (f : X1 → X2 → X3 → X4 → X5 → X6 → X7 → X8 → α) : X1 → X2 → X3 → X4 → X5 → X6 → X7 → X8 → Act α := fun x1 x2 x3 x4 x5 x6 x7 x8 => .give (f x1 x2 x3 x4 x5 x6 x7 x8)

/-- The bytes of a name. -/
def letters (s : String) : List Int := s.toUTF8.toList.map fun b => (b.toNat : Int)

/-- A field of the type `S`, whose own type does what `I` asks: `T: fields[I]`. -/
structure FieldOf (I : Type → Type u) (S : Type) where
  T : Type
  does : I T
  «name» : List Int
  get : S → T
  put : S → T → S
  [some_value : Inhabited T]
  [same : DecidableEq T]
attribute [instance] FieldOf.some_value FieldOf.same

end Gab'
