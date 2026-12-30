/-!
# The words of an exported Gabbro program

A function of a program whose loops and recursions end and that touches nothing but its values becomes a definition of
Lean. A number of the program is an `Int`: the checker showed that `+`, `-`, `*` never leave their type, so they are
those of mathematics, and only `+%`, `+|` and a narrowing cast say here what they do. A slice or an array is a `List`.
Nothing here uses an axiom of its own.
-/
namespace Gab

/-! ## Numbers -/

/-- The value of an unsigned word of `w` bits. -/
def wrapU (w : Nat) (x : Int) : Int := x % 2 ^ w
/-- The value of a signed word of `w` bits. -/
def wrapS (w : Nat) (x : Int) : Int := (x + 2 ^ (w - 1)) % 2 ^ w - 2 ^ (w - 1)
/-- What stops at the ends of the type. -/
def clamp (lo hi x : Int) : Int := max lo (min hi x)
def bitU (w : Nat) (f : BitVec w → BitVec w → BitVec w) (a b : Int) : Int := (f (.ofInt w a) (.ofInt w b)).toNat
def bitS (w : Nat) (f : BitVec w → BitVec w → BitVec w) (a b : Int) : Int := (f (.ofInt w a) (.ofInt w b)).toInt
def notU (w : Nat) (a : Int) : Int := 2 ^ w - 1 - a
def notS (a : Int) : Int := -1 - a
def shl (a n : Int) : Int := a * 2 ^ n.toNat
def shr (a n : Int) : Int := a / 2 ^ n.toNat
def ofBool (b : Bool) : Int := if b then 1 else 0

theorem wrapU_of (w : Nat) {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) : wrapU w x = x := Int.emod_eq_of_lt h0 h1
theorem wrapU_nonneg (w : Nat) (x : Int) : 0 ≤ wrapU w x :=
  Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide)))
theorem wrapU_lt (w : Nat) (x : Int) : wrapU w x < 2 ^ w := Int.emod_lt_of_pos _ (Int.pow_pos (by decide))

/-! ## Lists -/

variable {α β σ ρ : Type}

def len (xs : List α) : Int := xs.length
def get [Inhabited α] (xs : List α) (i : Int) : α := xs.getD i.toNat default
def set (xs : List α) (i : Int) (v : α) : List α := xs.set i.toNat v
def slice (xs : List α) (lo hi : Int) : List α := (xs.take hi.toNat).drop lo.toNat
/-- `xs` with `ys` in the places from `lo` on. -/
def splice (xs : List α) (lo : Int) (ys : List α) : List α :=
  xs.take lo.toNat ++ ys ++ xs.drop (lo.toNat + ys.length)
def swap [Inhabited α] (xs : List α) (i j : Int) : List α := set (set xs i (get xs j)) j (get xs i)
def rep (v : α) (n : Int) : List α := List.replicate n.toNat v

@[simp] theorem len_set (xs : List α) (i : Int) (v : α) : len (set xs i v) = len xs := by simp [len, set]
@[simp] theorem len_swap [Inhabited α] (xs : List α) (i j : Int) : len (swap xs i j) = len xs := by simp [swap]
theorem len_nonneg (xs : List α) : 0 ≤ len xs := by simp [len]
theorem len_slice (xs : List α) {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ len xs) :
    len (slice xs lo hi) = hi - lo := by
  simp only [len, slice, List.length_drop, List.length_take] at *; omega
theorem get_set_same [Inhabited α] (xs : List α) {i : Int} (v : α) (h0 : 0 ≤ i) (h1 : i < len xs) :
    get (set xs i v) i = v := by
  have h : i.toNat < xs.length := by simp only [len] at h1; omega
  simp [get, set, h]
theorem get_set_other [Inhabited α] (xs : List α) {i j : Int} (v : α) (h0 : 0 ≤ i) (h1 : 0 ≤ j) (h : i ≠ j) :
    get (set xs i v) j = get xs j := by
  have h2 : i.toNat ≠ j.toNat := by omega
  simp [get, set, List.getElem?_set_ne h2]
theorem get_mem [Inhabited α] (xs : List α) {i : Int} (h0 : 0 ≤ i) (h1 : i < len xs) : get xs i ∈ xs := by
  have h : i.toNat < xs.length := by simp only [len] at h1; omega
  simp [get, h]

/-! ## Loops and recursion -/

/-- How a pass ends: the next one follows, the loop is left, the function (or an outer loop) is left. -/
inductive Exit (σ ρ : Type) where
  | go (s : σ) | stop (s : σ) | ret (r : ρ)
/-- How a loop ends: its passes are used up, it was left, the function was left inside it. -/
inductive Done (σ ρ : Type) where
  | fell (s : σ) | broke (s : σ) | ret (r : ρ)

/-- The value `a`; where a program is run it says that a measure did not fall. -/
def lost (a : α) : α := @panic α ⟨a⟩ "a measure did not fall: this is not what the program does"

def rangeN : Nat → Int → σ → (Int → σ → σ) → σ
  | 0, _, s, _ => s
  | n + 1, i, s, f => rangeN n (i + 1) (f i s) f
/-- `for i in lo ..< hi`, without a way out. -/
def range (lo hi : Int) (s : σ) (f : Int → σ → σ) : σ := rangeN (hi - lo).toNat lo s f

def rangeXN : Nat → Int → σ → (Int → σ → Exit σ ρ) → Done σ ρ
  | 0, _, s, _ => .fell s
  | n + 1, i, s, f => match f i s with
    | .go s => rangeXN n (i + 1) s f
    | .stop s => .broke s
    | .ret r => .ret r
/-- `for i in lo ..< hi`. -/
def rangeX (lo hi : Int) (s : σ) (f : Int → σ → Exit σ ρ) : Done σ ρ := rangeXN (hi - lo).toNat lo s f

/-- A loop with a measure. -/
def loop (m : σ → Int) (s : σ) (f : σ → Exit σ ρ) : Done σ ρ :=
  match f s with
  | .go t => if (m t).toNat < (m s).toNat then loop m t f else lost (.broke t)
  | .stop t => .broke t
  | .ret r => .ret r
termination_by (m s).toNat

/-- A function that calls itself where its measure is smaller. -/
def fix [Inhabited β] (m : α → Int) (F : (α → β) → α → β) (a : α) : β :=
  F (fun b => if (m b).toNat < (m a).toNat then fix m F b else lost default) a
termination_by (m a).toNat

theorem fix_eq [Inhabited β] (m : α → Int) (F : (α → β) → α → β) (a : α) :
    fix m F a = F (fun b => if (m b).toNat < (m a).toNat then fix m F b else lost default) a := by rw [fix]

/-- What holds of a body when it holds of every call with a smaller measure holds of the function. -/
theorem fix_induct [Inhabited β] {m : α → Int} {F : (α → β) → α → β} (P : α → β → Prop)
    (h : ∀ a g, (∀ b, (m b).toNat < (m a).toNat → P b (g b)) → P a (F g a)) (a : α) : P a (fix m F a) := by
  rw [fix_eq]
  apply h
  intro b hb
  rw [ite_eq_left hb]
  exact fix_induct P h b
termination_by (m a).toNat

theorem rangeN_inv {f : Int → σ → σ} (I : Int → σ → Prop) (n : Nat) (i : Int) (s : σ) (h0 : I i s)
    (h : ∀ j s, i ≤ j → j < i + n → I j s → I (j + 1) (f j s)) : I (i + n) (rangeN n i s f) := by
  induction n generalizing i s with
  | zero => simpa [rangeN] using h0
  | succ n ih =>
    have := ih (i + 1) (f i s) (h i s (by omega) (by omega) h0) (fun j s h1 h2 => h j s (by omega) (by omega))
    simpa [rangeN, show i + 1 + (n : Int) = i + ((n + 1 : Nat) : Int) by omega] using this

/-- An invariant of a loop without a way out. -/
theorem range_inv {lo hi : Int} {s : σ} {f : Int → σ → σ} (I : Int → σ → Prop) (hle : lo ≤ hi) (h0 : I lo s)
    (h : ∀ i s, lo ≤ i → i < hi → I i s → I (i + 1) (f i s)) : I hi (range lo hi s f) := by
  have := rangeN_inv I (hi - lo).toNat lo s h0 (fun j s h1 h2 => h j s h1 (by omega))
  rwa [show lo + ((hi - lo).toNat : Int) = hi by omega] at this

theorem rangeXN_inv {f : Int → σ → Exit σ ρ} (I : Int → σ → Prop) (Q : Done σ ρ → Prop) (n : Nat) (i : Int) (s : σ)
    (h0 : I i s) (h : ∀ j s, i ≤ j → j < i + n → I j s → match f j s with
      | .go t => I (j + 1) t | .stop t => Q (.broke t) | .ret r => Q (.ret r))
    (hq : ∀ s, I (i + n) s → Q (.fell s)) : Q (rangeXN n i s f) := by
  induction n generalizing i s with
  | zero => exact hq s (by simpa using h0)
  | succ n ih =>
    have h1 := h i s (by omega) (by omega) h0
    unfold rangeXN
    split at h1 <;> rename_i he
    · refine ih (i + 1) _ h1 (fun j s h1 h2 => h j s (by omega) (by omega)) (fun s hs => hq s ?_)
      rwa [show i + ((n + 1 : Nat) : Int) = i + 1 + n by omega]
    · exact h1
    · exact h1

/-- An invariant `I` of a counted loop, and what holds of each way it ends. -/
theorem rangeX_inv {lo hi : Int} {s : σ} {f : Int → σ → Exit σ ρ} (I : Int → σ → Prop) (Q : Done σ ρ → Prop)
    (hle : lo ≤ hi) (h0 : I lo s) (h : ∀ i s, lo ≤ i → i < hi → I i s → match f i s with
      | .go t => I (i + 1) t | .stop t => Q (.broke t) | .ret r => Q (.ret r))
    (hq : ∀ s, I hi s → Q (.fell s)) : Q (rangeX lo hi s f) :=
  rangeXN_inv I Q _ lo s h0 (fun j s h1 h2 => h j s h1 (by omega))
    (by rwa [show lo + ((hi - lo).toNat : Int) = hi by omega])

/-- An invariant `I` of a loop with a measure, and what holds of each way it ends. -/
theorem loop_inv {m : σ → Int} {s : σ} {f : σ → Exit σ ρ} (I : σ → Prop) (Q : Done σ ρ → Prop) (h0 : I s)
    (h : ∀ s, I s → match f s with
      | .go t => I t ∧ (m t).toNat < (m s).toNat | .stop t => Q (.broke t) | .ret r => Q (.ret r)) :
    Q (loop m s f) := by
  have h1 := h s h0
  unfold loop
  split at h1 <;> rename_i he
  · rw [ite_eq_left h1.2]
    exact loop_inv I Q h1.1 h
  · exact h1
  · exact h1
termination_by (m s).toNat

/-- The sum of `f i` for `i` in `lo ..< hi`. -/
def sum (lo hi : Int) (f : Int → Int) : Int := range lo hi 0 fun i s => s + f i

theorem rangeN_succ (f : Int → σ → σ) (n : Nat) (i : Int) (s : σ) :
    rangeN (n + 1) i s f = f (i + n) (rangeN n i s f) := by
  induction n generalizing i s with
  | zero => simp [rangeN]
  | succ n ih =>
    rw [rangeN, ih (i + 1) (f i s), rangeN, show i + 1 + (n : Int) = i + ((n + 1 : Nat) : Int) by omega]

theorem range_empty {lo hi : Int} (h : hi ≤ lo) (s : σ) (f : Int → σ → σ) : range lo hi s f = s := by
  simp [range, show (hi - lo).toNat = 0 by omega, rangeN]
/-- The last pass of a loop. -/
theorem range_last {lo hi : Int} (h : lo ≤ hi) (s : σ) (f : Int → σ → σ) :
    range lo (hi + 1) s f = f hi (range lo hi s f) := by
  rw [range, show (hi + 1 - lo).toNat = (hi - lo).toNat + 1 by omega, rangeN_succ,
    show lo + ((hi - lo).toNat : Int) = hi by omega, range]
theorem sum_empty {lo hi : Int} (h : hi ≤ lo) (f : Int → Int) : sum lo hi f = 0 := range_empty h 0 _
theorem sum_last {lo hi : Int} (h : lo ≤ hi) (f : Int → Int) : sum lo (hi + 1) f = sum lo hi f + f hi :=
  range_last h 0 _

end Gab
