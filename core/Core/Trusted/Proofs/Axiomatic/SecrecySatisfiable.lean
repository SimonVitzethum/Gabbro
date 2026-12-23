module

public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.OfEvents
import Mathlib.Tactic.IntervalCases

/-
  The secrecy leg over B is satisfiable with a secret that changes the number of private steps: an answer
  of label `1` with payload `1` is followed by three ticks of lengths `40`, `30`, `26` before the low
  observations settle, the same answer zeroed by three ticks of lengths `96` in one stretch and `0`, at the
  same wall times, with the same (empty) timed inputs, timed observations, shared timing cells and transient
  starts, and with the same changes of the contexts that can act: the enabled context is the same throughout,
  so both change lists are the initial set at time `0` and, past the last tick that this finite set offers,
  the empty set at time `96`. The two executions that carry the secret and its zeroing have different
  lengths, so no length condition can be part of the leg. The set is the ten prefixes of the two executions
  (each with one further tick of length `0` offered, so that enabledness at their ends is the same), and
  extensions match prefix by prefix.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

open Classical in
/-- One unfolding of `changesB`: a head entry is kept, and the tail is the changes of the rest, dropping the
    head's own entry when the next kept entry has the same first component. -/
theorem changesB_cons_step {α : Type} (a : α × Nat) (l : List (α × Nat)) :
    changesB (a :: l) = match changesB l with
      | [] => [a]
      | x :: rest => if a.1 = x.1 then a :: rest else a :: x :: rest := by
  show List.foldr (fun a acc => match acc with
        | b :: rest => if a.1 = b.1 then a :: rest else a :: acc
        | [] => [a]) [] (a :: l) =
      match List.foldr (fun a acc => match acc with
        | b :: rest => if a.1 = b.1 then a :: rest else a :: acc
        | [] => [a]) [] l with
      | [] => [a]
      | x :: rest => if a.1 = x.1 then a :: rest else a :: x :: rest
  rw [List.foldr_cons]
  cases h : List.foldr (fun a acc => match acc with
      | b :: rest => if a.1 = b.1 then a :: rest else a :: acc
      | [] => [a]) [] l with
  | nil => rfl
  | cons x rest => rfl

/-- A list whose entries all have first component `f` has the one change `(f, first time)`. -/
theorem changesB_const_head {α : Type} {f : α} (a : α × Nat) (l : List (α × Nat))
    (h : ∀ x ∈ a :: l, x.1 = f) : changesB (a :: l) = [(f, a.2)] := by
  induction l generalizing a with
  | nil =>
    have haf : a.1 = f := h a (List.mem_cons_self)
    rw [show changesB [a] = [a] from rfl, show a = (f, a.2) from Prod.ext haf rfl]
  | cons b l ih =>
    have haf : a.1 = f := h a (List.mem_cons_self)
    rw [changesB_cons_step, ih b (fun x hx => h x (List.mem_cons_of_mem a hx))]
    dsimp only
    rw [if_pos haf,
      show a = (f, a.2) from Prod.ext haf rfl]

/-- A constant first block followed by a list whose first change differs: the changes are the block's one
    change before the changes of the rest. -/
theorem changesB_const_append {α : Type} {f : α} (a : α × Nat) (l l' : List (α × Nat))
    (h : ∀ x ∈ a :: l, x.1 = f)
    (hex : ∃ x rest, changesB l' = x :: rest ∧ x.1 ≠ f) :
    changesB ((a :: l) ++ l') = (f, a.2) :: changesB l' := by
  induction l generalizing a with
  | nil =>
    obtain ⟨x, rest, hx, hxne⟩ := hex
    have haf : a.1 = f := h a (List.mem_cons_self)
    show changesB (a :: l') = (f, a.2) :: changesB l'
    rw [changesB_cons_step, hx]
    dsimp only
    rw [if_neg (fun he : a.1 = x.1 => hxne (he.symm.trans haf)),
      show a = (f, a.2) from Prod.ext haf rfl]
  | cons b l ih =>
    have haf : a.1 = f := h a (List.mem_cons_self)
    show changesB (a :: ((b :: l) ++ l')) = (f, a.2) :: changesB l'
    rw [changesB_cons_step, ih b (fun x hx => h x (List.mem_cons_of_mem a hx))]
    dsimp only
    rw [if_pos haf,
      show a = (f, a.2) from Prod.ext haf rfl]

/-- The map of a function over a nonempty range, head first. -/
theorem map_range_succ_cons {α : Type} (g : Nat → α) : ∀ n,
    (List.range (n + 1)).map g = g 0 :: (List.range n).map (fun j => g (j + 1)) := by
  intro n
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    calc (List.range (n + 1 + 1)).map g
        = (List.range (n + 1)).map g ++ [g (n + 1)] := by
          rw [List.range_succ, List.map_append]
          rfl
      _ = (g 0 :: (List.range n).map (fun j => g (j + 1))) ++ [g (n + 1)] := by rw [ih g]
      _ = g 0 :: ((List.range n).map (fun j => g (j + 1)) ++ [g (n + 1)]) := rfl
      _ = g 0 :: (List.range (n + 1)).map (fun j => g (j + 1)) := by
          rw [List.range_succ, List.map_append]
          rfl

/-- The map over a nonempty range, all of whose entries have first component `f`, changes once. -/
theorem changesB_map_range_const {α : Type} {f : α} (g : Nat → α × Nat) (h : ∀ j, (g j).1 = f) :
    ∀ n, changesB ((List.range (n + 1)).map g) = [(f, (g 0).2)] := by
  intro n
  induction n generalizing g with
  | zero =>
    rw [show (List.range (0 + 1)).map g = [g 0] from rfl,
      show changesB [g 0] = [g 0] from rfl,
      show g 0 = (f, (g 0).2) from Prod.ext (h 0) rfl]
  | succ n _ =>
    rw [map_range_succ_cons]
    refine changesB_const_head (g 0) _ (fun x hx => ?_)
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h 0
    · rw [List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact h (j + 1)

/-- The secret run: an answer of label `1` and payload `1`, then ticks of lengths `40`, `30`, `26`, `0`. -/
def secEvs : List Ev := [.recv 0 ⟨0, 1, 1⟩, .tick 0 40 false, .tick 0 30 false, .tick 0 26 false, .tick 0 0 false]

/-- The zeroed run: the same answer zeroed, then ticks of lengths `96`, `0`: the same wall times. -/
def zeroEvs : List Ev := [.recv 0 ⟨0, 1, 0⟩, .tick 0 96 false, .tick 0 0 false]

/-- The prefix of length `j` of the secret run. -/
def secExec (j : Nat) : Execution := (Execution.ofList secEvs (fun _ => 0)).truncate j

/-- The prefix of length `j` of the zeroed run. -/
def zeroExec (j : Nat) : Execution := (Execution.ofList zeroEvs (fun _ => 0)).truncate j

/-- The ten prefixes of the two runs. -/
def secZeroE : Execution → Prop := fun y =>
  y = secExec 0 ∨ y = secExec 1 ∨ y = secExec 2 ∨ y = secExec 3 ∨ y = secExec 4 ∨ y = secExec 5 ∨
  y = zeroExec 0 ∨ y = zeroExec 1 ∨ y = zeroExec 2 ∨ y = zeroExec 3

/-- A prefix extends to a longer prefix of the same run. -/
theorem secExec_extends {j k : Nat} (h : j ≤ k) : (secExec j).Extends (secExec k) := by
  refine ⟨h, rfl, ?_, ?_⟩
  · intro i _
    rfl
  · intro i j' _ _
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- A prefix of the zeroed run extends likewise. -/
theorem zeroExec_extends {j k : Nat} (h : j ≤ k) : (zeroExec j).Extends (zeroExec k) := by
  refine ⟨h, rfl, ?_, ?_⟩
  · intro i _
    rfl
  · intro i j' _ _
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- The empty prefix is extended by every execution starting in domain `0`: no event is constrained. -/
theorem secExec_zero_extends {y : Execution} (hy : y.domain0 = fun _ => 0) : (secExec 0).Extends y := by
  refine ⟨Nat.zero_le _, hy, ?_, ?_⟩
  · intro i hi
    exact (Nat.not_lt_zero i hi).elim
  · intro i j' hi _
    exact (Nat.not_lt_zero i hi).elim

/-- The empty zeroed prefix likewise. -/
theorem zeroExec_zero_extends {y : Execution} (hy : y.domain0 = fun _ => 0) : (zeroExec 0).Extends y := by
  refine ⟨Nat.zero_le _, hy, ?_, ?_⟩
  · intro i hi
    exact (Nat.not_lt_zero i hi).elim
  · intro i j' hi _
    exact (Nat.not_lt_zero i hi).elim

/-- Over the ten prefixes, a secret prefix `j` (with `0 < j < 5`) can be extended by an action of context
    `0` (its next tick), and no other prefix or context can. -/
theorem enabledB_secExec {j c : Nat} : EnabledB secZeroE (secExec j) c ↔ (0 < j ∧ j < 5) ∧ c = 0 := by
  constructor
  · intro h
    obtain ⟨y, e, hy, hext, hsize, hev, hctx, hact⟩ := h
    simp only [secZeroE] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h1 : (0 : Nat) = j + 1 := hsize
      omega
    · exfalso
      have hj : j = 0 := by
        have h1 : (1 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some e at hev
      have he : e = .recv 0 ⟨0, 1, 1⟩ := (Option.some.inj hev).symm
      rw [he] at hact
      rcases hact with h1 | ⟨cell, w, h2⟩
      · cases h1
      · cases h2
    · have hj : j = 1 := by
        have h1 : (2 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 40 false) = some e at hev
      have he : e = .tick 0 40 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · have hj : j = 2 := by
        have h1 : (3 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 30 false) = some e at hev
      have he : e = .tick 0 30 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · have hj : j = 3 := by
        have h1 : (4 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 26 false) = some e at hev
      have he : e = .tick 0 26 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · have hj : j = 4 := by
        have h1 : (5 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 0 false) = some e at hev
      have he : e = .tick 0 0 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · exfalso
      have h1 : (0 : Nat) = j + 1 := hsize
      omega
    · exfalso
      have hj : j = 0 := by
        have h1 : (1 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (Ev.recv 0 ⟨0, 1, 0⟩) = some e at hev
      have he : e = .recv 0 ⟨0, 1, 0⟩ := (Option.some.inj hev).symm
      rw [he] at hact
      rcases hact with h1 | ⟨cell, w, h2⟩
      · cases h1
      · cases h2
    · exfalso
      have hj : j = 1 := by
        have h1 : (2 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 1 by omega)
      change some (Ev.recv 0 ⟨0, 1, 0⟩) = some (.recv 0 ⟨0, 1, 1⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have hj : j = 2 := by
        have h1 : (3 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 2 by omega)
      change some (Ev.recv 0 ⟨0, 1, 0⟩) = some (.recv 0 ⟨0, 1, 1⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
  · intro h
    obtain ⟨⟨hj1, hj2⟩, rfl⟩ := h
    interval_cases j
    · exact ⟨secExec 2, .tick 0 40 false, Or.inr (Or.inr (Or.inl rfl)), secExec_extends (Nat.le_succ 1), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨secExec 3, .tick 0 30 false, Or.inr (Or.inr (Or.inr (Or.inl rfl))), secExec_extends (Nat.le_succ 2), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨secExec 4, .tick 0 26 false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), secExec_extends (Nat.le_succ 3), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨secExec 5, .tick 0 0 false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), secExec_extends (Nat.le_succ 4), rfl, rfl, rfl, Or.inl rfl⟩

/-- Over the ten prefixes, a zeroed prefix `j` (with `0 < j < 3`) can be extended by an action of context
    `0`, and no other prefix or context can. -/
theorem enabledB_zeroExec {j c : Nat} : EnabledB secZeroE (zeroExec j) c ↔ (0 < j ∧ j < 3) ∧ c = 0 := by
  constructor
  · intro h
    obtain ⟨y, e, hy, hext, hsize, hev, hctx, hact⟩ := h
    simp only [secZeroE] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h1 : (0 : Nat) = j + 1 := hsize
      omega
    · exfalso
      have hj : j = 0 := by
        have h1 : (1 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some e at hev
      have he : e = .recv 0 ⟨0, 1, 1⟩ := (Option.some.inj hev).symm
      rw [he] at hact
      rcases hact with h1 | ⟨cell, w, h2⟩
      · cases h1
      · cases h2
    · exfalso
      have hj : j = 1 := by
        have h1 : (2 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 1 by omega)
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (.recv 0 ⟨0, 1, 0⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have hj : j = 2 := by
        have h1 : (3 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 2 by omega)
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (.recv 0 ⟨0, 1, 0⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have hj : j = 3 := by
        have h1 : (4 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 3 by omega)
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (.recv 0 ⟨0, 1, 0⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have hj : j = 4 := by
        have h1 : (5 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 4 by omega)
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (.recv 0 ⟨0, 1, 0⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have h1 : (0 : Nat) = j + 1 := hsize
      omega
    · exfalso
      have hj : j = 0 := by
        have h1 : (1 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (Ev.recv 0 ⟨0, 1, 0⟩) = some e at hev
      have he : e = .recv 0 ⟨0, 1, 0⟩ := (Option.some.inj hev).symm
      rw [he] at hact
      rcases hact with h1 | ⟨cell, w, h2⟩
      · cases h1
      · cases h2
    · have hj : j = 1 := by
        have h1 : (2 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 96 false) = some e at hev
      have he : e = .tick 0 96 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · have hj : j = 2 := by
        have h1 : (3 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 0 false) = some e at hev
      have he : e = .tick 0 0 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
  · intro h
    obtain ⟨⟨hj1, hj2⟩, rfl⟩ := h
    interval_cases j
    · exact ⟨zeroExec 2, .tick 0 96 false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), zeroExec_extends (Nat.le_succ 1), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨zeroExec 3, .tick 0 0 false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))), zeroExec_extends (Nat.le_succ 2), rfl, rfl, rfl, Or.inl rfl⟩


/-- The wall clock of the two runs: total duration. -/
def secWall : List (Ctx × Nat) → Nat := fun tl => (tl.map Prod.snd).sum

/-- No timed input at level `0` in any prefix: the only answer has label `1`, and ticks are no inputs. -/
theorem secZeroE_lowInputs {y : Execution} (hy : secZeroE y) :
    y.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => false) 0 = [] := by
  simp only [secZeroE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- No timed observation at level `0` in any prefix: answers and ticks are not observed. -/
theorem secZeroE_lowOutputs {y : Execution} (hy : secZeroE y) :
    y.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun _ => 0)
      (fun _ => false) 0 = [] := by
  simp only [secZeroE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- No transient start, noise touch or register fault in any prefix. -/
theorem secZeroE_noiseList {y : Execution} (hy : secZeroE y) : y.noiseList = [] := by
  simp only [secZeroE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The shared timing cells never change (none are shared): the empty prefix shows nothing, every other
    prefix the one unchanged state at time `0` (its first event is the answer, which takes no time). -/
theorem secZeroE_sharedSeen {y : Execution} (hy : secZeroE y) :
    y.sharedSeen (fun _ => false) secWall = if y.size = 0 then [] else [(fun _ => none, 0)] := by
  simp only [secZeroE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · show changesB ((List.range (0 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (1 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (2 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (3 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (4 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · rfl
  · show changesB ((List.range (0 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (1 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (2 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl

/-- Membership of the secret prefixes in the ten. -/
theorem secExec_mem (j : Nat) (hj : j ≤ 5) : secZeroE (secExec j) := by
  interval_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- Membership of the zeroed prefixes in the ten. -/
theorem zeroExec_mem (j : Nat) (hj : j ≤ 3) : secZeroE (zeroExec j) := by
  interval_cases j
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))


end Gabbro.Core.Axiomatic
