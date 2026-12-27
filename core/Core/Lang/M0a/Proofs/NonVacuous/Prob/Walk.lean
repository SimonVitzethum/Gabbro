module
public import Core.Trusted.Runs.ProbSecure
public import Core.Trusted.Proofs.Runs.Flow.SameChoice

@[expose] public section

/-!
An adversary that follows one sequence of choices, whatever happens. Where nothing is drawn it reaches exactly the
beginnings of the sequence, decides from what it sees at every level, and an event has the probability one or zero.
-/

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {fresh : Bool} {ℓ : Nat} {f g : Nat → Choice}

/-- The state before choice `n`. -/
def before (u₀ : CSys) (f : Nat → Choice) : Nat → CSys
  | 0 => u₀
  | n + 1 => (f n).2

/-- The first `n` choices. -/
def runOf (f : Nat → Choice) (n : Nat) : List Choice := (List.range n).map f

/-- The adversary that follows `f`. -/
def follow (f : Nat → Choice) : Adversary := fun h => f h.length

theorem runOf_length (n : Nat) : (runOf f n).length = n := by
  rw [runOf, List.length_map, List.length_range]

theorem runOf_succ (n : Nat) : runOf f (n + 1) = runOf f n ++ [f n] := by
  rw [runOf, List.range_succ, List.map_append]
  rfl

theorem follow_runOf (n : Nat) : follow f (runOf f n) = f n := congrArg f (runOf_length n)

theorem lastState_runOf : ∀ n, lastState u₀ (runOf f n) = before u₀ f n
  | 0 => rfl
  | n + 1 => by
    rw [runOf_succ]
    unfold lastState
    rw [List.getLast?_concat]
    rfl

/-- Nothing is drawn along `f`. -/
def Undrawn (decl : Decl) (f : Nat → Choice) : Prop := ∀ n, randomDraw decl (f n).1 = none

theorem Undrawn.none (h : Undrawn decl f) (n : Nat) : rndF fresh decl (f n).1 = none := by
  cases fresh
  · rfl
  · exact congrArg (Option.map _) (h n)

theorem follow_reached (hd : Undrawn decl f) {h : List Choice} (hh : ReachedF fresh decl u₀ (follow f) h) :
    h = runOf f h.length := by
  induction hh with
  | nil => rfl
  | @step h d _ _ ih =>
    have h1 : rndF fresh decl (follow f h).1 = none := hd.none _
    rw [h1]
    show h ++ [f h.length] = _
    rw [List.length_append, List.length_singleton, runOf_succ, ← ih]

theorem follow_reaches (hd : Undrawn decl f) : ∀ n, ReachedF fresh decl u₀ (follow f) (runOf f n)
  | 0 => .nil
  | n + 1 => by
    have h1 : rndF fresh decl (follow f (runOf f n)).1 = none := hd.none _
    have h2 : ReachedF fresh decl u₀ (follow f) _ :=
      ReachedG.step 0 (fun ws h => nomatch h1.symm.trans h) (follow_reaches hd n)
    rw [h1, follow_runOf] at h2
    rw [runOf_succ]
    exact h2

theorem follow_valid (hd : Undrawn decl f)
    (hs : ∀ n, CStepOrWait code decl hw (before u₀ f n) (f n).1 (f n).2) :
    (follow f).ValidF fresh code decl hw u₀ := by
  intro h d hh _
  have h1 : withDrawF fresh decl (lastState u₀ h) (follow f h) d = follow f h := by
    cases fresh
    · rfl
    · show withDraw decl _ _ _ = _
      unfold withDraw
      rw [show randomDraw decl (follow f h).1 = none from hd _]
  rw [h1, follow_reached hd hh, lastState_runOf, follow_runOf]
  exact hs _

theorem follow_once (hd : Undrawn decl f) : (follow f).OncePerAskF fresh decl u₀ :=
  fun _ _ _ _ _ he => nomatch (hd _).symm.trans he

theorem alike_length {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

/-- Two sequences that look the same at `ℓ`, choice by choice. -/
theorem follow_same {Obs : Type} (obs : List Choice → Obs) (hp : ∀ n, PickMatch ℓ (f n) (g n))
    (ht : ∀ n x y, toldOf (f n).1 = some x → toldOf (g n).1 = some y → x = y) :
    (follow f).SameLowF fresh decl u₀ ℓ obs (follow g) := by
  intro h h' _ _ _ h1
  have h2 : follow g h' = g h.length := congrArg g (alike_length h1).symm
  rw [h2]
  exact ⟨hp _, ht _⟩

theorem follow_blind {Obs : Type} (obs : List Choice → Obs) : (follow f).BlindAtF fresh decl u₀ ℓ obs := by
  intro h h' _ _ _ h1
  have h2 : follow f h' = follow f h := congrArg f (alike_length h1).symm
  rw [h2]
  exact .same _

open Classical in
theorem follow_prob (hd : Undrawn decl f) (P : List Choice → Prop) (n : Nat) :
    probOfF fresh decl u₀ (follow f) P n = if P (runOf f n) then 1 else 0 := by
  have key : ∀ n k, expOfG (fun _ ch => rndF fresh decl ch.1)
      (fun h ch d => withDrawF fresh decl (lastState u₀ h) ch d) (follow f)
      (fun h => if P h then (1 : ℚ) else 0) n (runOf f k) = if P (runOf f (k + n)) then 1 else 0 := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      have h1 : rndF fresh decl (follow f (runOf f k)).1 = none := hd.none _
      rw [expOfG, h1, follow_runOf, ← runOf_succ]
      show expOfG _ _ _ _ n (runOf f (k + 1)) = _
      rw [ih, Nat.add_right_comm, Nat.add_assoc]
  have h2 := key n 0
  rw [Nat.zero_add] at h2
  exact h2

/-- **A leak refutes the leg in probability over A.** Two sequences of steps that look the same at `ℓ` and of which the
    observer sees different things. -/
theorem leak_refutes {Obs : Type} {obs : List Choice → Obs} (hf : Undrawn decl f) (hg : Undrawn decl g)
    (vf : ∀ n, CStepOrWait code decl hw (before u₀ f n) (f n).1 (f n).2)
    (vg : ∀ n, CStepOrWait code decl hw (before u₀ g n) (g n).1 (g n).2)
    (hp : ∀ n, PickMatch ℓ (f n) (g n))
    (ht : ∀ n x y, toldOf (f n).1 = some x → toldOf (g n).1 = some y → x = y) {n : Nat}
    (hn : obs (runOf f n) ≠ obs (runOf g n)) : ¬ ProbNoninterferent code decl hw u₀ ℓ obs := by
  intro h
  have h1 := h.2 (follow f) (follow g) (follow_valid hf vf) (follow_valid hg vg) (fun _ => follow_once hf)
    (fun _ => follow_once hg) (follow_blind obs) (follow_blind obs) (follow_same obs hp ht) n
    fun o => o = obs (runOf f n)
  rw [follow_prob hf, follow_prob hg, if_pos rfl, if_neg fun h => hn h.symm] at h1
  exact one_ne_zero h1

end Gabbro.Core.Ref
