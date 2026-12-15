module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Proofs.K3.M1.Conc.Swap.Untimed
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Index folds under a tick swap (assignment K3-W6b r4): the event list of an
  execution, the take characterisation of the range folds (`locksAt`,
  `ticketsAt`, `heldList`, `uarchAt`), and their invariance when a tick crosses
  a foreign event, since a tick is the identity step of every one of these
  folds. At the tick's own index the timing fold is the one value that
  changes, by exactly the foreign event it crosses.
-/

/-- The events of an execution as a list, in index order. -/
def evList (x : Execution) : List Ev := (List.range x.size).filterMap x.event

/-- A range filter-map with every value present has the range's length and
    lookup. -/
theorem filterMap_range_getElem? {f : Nat → Option Ev} :
    ∀ (n : Nat), (∀ j, j < n → (f j).isSome = true) →
      ((List.range n).filterMap f).length = n ∧
      ∀ i, i < n → ((List.range n).filterMap f)[i]? = f i := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro hf
    have hf' : ∀ j, j < n → (f j).isSome = true := fun j hj => hf j (by omega)
    obtain ⟨hlen, hget⟩ := ih hf'
    have hsplit : ((List.range (n + 1)).filterMap f) =
        ((List.range n).filterMap f) ++ (f n).toList := by
      rw [List.range_succ, List.filterMap_append]
      cases hfn : f n with
      | none =>
        simp only [hfn, List.filterMap_cons, List.filterMap_nil, Option.toList]
      | some e =>
        simp only [hfn, List.filterMap_cons, List.filterMap_nil, Option.toList_some,
          Option.toList_none, List.append_nil, List.cons_append]
    have hfn : (f n).isSome = true := hf n (by omega)
    constructor
    · rw [hsplit, List.length_append, hlen]
      cases hfn' : f n with
      | none =>
        rw [hfn'] at hfn
        cases hfn
      | some e =>
        simp only [hfn', Option.toList_some, List.length_cons, List.length_nil]
    · intro i hi
      rw [hsplit]
      by_cases hin : i < n
      · have hinl : i < ((List.range n).filterMap f).length := by rw [hlen]; exact hin
        rw [List.getElem?_append_left hinl]
        exact hget i hin
      · have hi2 : i = n := by omega
        rw [hi2, List.getElem?_append_right (l₁ := (List.range n).filterMap f) (i := n) (by rw [hlen])]
        simp only [hlen, Nat.sub_self]
        cases hfn' : f n with
        | none =>
          rw [hfn'] at hfn
          cases hfn
        | some e =>
          rfl

/-- The list lookup of an execution's event list is its event below its size. -/
theorem evList_getElem? {x : Execution} (hwf : x.WellFormed) {i : Nat} (hi : i < x.size) :
    (evList x)[i]? = x.event i :=
  (filterMap_range_getElem? x.size (fun j hj => (hwf.domain j).mpr hj)).2 i hi

/-- The event list of a well-formed execution has its size as length. -/
theorem evList_length {x : Execution} (hwf : x.WellFormed) :
    (evList x).length = x.size :=
  (filterMap_range_getElem? x.size (fun j hj => (hwf.domain j).mpr hj)).1

/-- The range filter-map of a list lookup is the take of the list. -/
theorem filterMap_range_eq_take {L : List Ev} :
    ∀ (n : Nat), n ≤ L.length →
      ((List.range n).filterMap (fun j => L[j]?)) = L.take n := by
  intro n
  induction n with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro hn
    have hn' : n ≤ L.length := by omega
    have ih' := ih hn'
    have hlt : n < L.length := by omega
    rw [List.range_succ, List.filterMap_append, ih']
    have h1 : (L.take n ++ [L[n]'hlt]) = L.take (n + 1) := swap_take_snoc L n hlt
    have h2 : List.filterMap (fun j => L[j]?) [n] = [L[n]'hlt] := by
      simp only [List.filterMap_cons, List.filterMap_nil, List.getElem?_eq_getElem hlt,
        Option.toList_some, List.append_nil]
    rw [h2, h1]

/-- The range filter-map of a well-formed execution is the take of its event
    list. -/
theorem filterMap_event_eq_take {x : Execution} (hwf : x.WellFormed) :
    ∀ (n : Nat), n ≤ x.size →
      ((List.range n).filterMap x.event) = (evList x).take n := by
  intro n hn
  have h1 := filterMap_range_eq_take (L := evList x) n (by rw [evList_length hwf]; exact hn)
  have h2 : (fun j => (evList x)[j]?) = x.event := by
    funext j
    by_cases hj : j < x.size
    · exact evList_getElem? hwf hj
    · have h3 : (evList x)[j]? = none := by
        rw [List.getElem?_eq_none_iff]
        rw [evList_length hwf]
        omega
      have h4 : x.event j = none := by
        by_contra hcon
        cases hev : x.event j with
        | none => exact hcon hev
        | some e =>
          have h5 : (x.event j).isSome = true := by rw [hev]; rfl
          have h6 : j < x.size := (hwf.domain j).mp h5
          omega
      rw [h3, h4]
  rw [← h2]
  exact h1

/-- Folding a step that ignores ticks over a tick swap does not change. -/
theorem foldl_swap_tick {α : Type} {step : α → Ev → α} {pre suf : List Ev} {f t t' : Ev}
    (ht : ∀ a, step a t' = a) (ht2 : ∀ a, step a t = a) (init : α) :
    (pre ++ [f, t] ++ suf).foldl step init = (pre ++ [t', f] ++ suf).foldl step init := by
  simp only [List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil, ht, ht2]

/-- The index swap of an adjacent pair. -/
def swapIdx (p i : Nat) : Nat := if i = p then p + 1 else if i = p + 1 then p else i

/-- Taking a swapped pair at an index other than the tick's own index folds a
    tick-ignoring step to the same value. -/
theorem foldl_take_swapIdx {α : Type} {step : α → Ev → α} {init : α} {pre suf : List Ev}
    {f t t' : Ev} (ht : ∀ a, step a t' = a) (ht2 : ∀ a, step a t = a) {i : Nat}
    (hi : i ≠ pre.length + 1) :
    ((pre ++ [t', f] ++ suf).take (swapIdx pre.length i)).foldl step init =
      ((pre ++ [f, t] ++ suf).take i).foldl step init := by
  by_cases hip : i < pre.length
  · have hsw : swapIdx pre.length i = i := by
      simp only [swapIdx]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hsw]
    have h1 : (pre ++ [t', f] ++ suf).take i = pre.take i := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega : i ≤ pre.length)]
    have h2 : (pre ++ [f, t] ++ suf).take i = pre.take i := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega : i ≤ pre.length)]
    rw [h1, h2]
  · by_cases hieq : i = pre.length
    · subst hieq
      have hsw : swapIdx pre.length pre.length = pre.length + 1 := by
        simp only [swapIdx, ↓reduceIte]
      rw [hsw]
      have h1 : (pre ++ [t', f] ++ suf).take (pre.length + 1) = pre ++ [t'] := by
        rw [List.append_assoc, List.take_append,
          List.take_of_length_le (by omega : pre.length ≤ pre.length + 1)]
        simp only [Nat.add_sub_cancel_left, List.cons_append]
        rfl
      have h2 : (pre ++ [f, t] ++ suf).take pre.length = pre := by
        rw [List.append_assoc, List.take_append_of_le_length (le_refl _),
          List.take_of_length_le (le_refl _)]
      rw [h1, h2]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ht, ht2]
    · have higt : pre.length + 1 < i := by omega
      have hsw : swapIdx pre.length i = i := by
        simp only [swapIdx]
        rw [if_neg (by omega), if_neg (by omega)]
      rw [hsw]
      have h1 : (pre ++ [t', f] ++ suf).take i =
          pre ++ [t', f] ++ suf.take (i - (pre.length + 2)) := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega : pre.length ≤ i),
          List.take_append]
        have e1 : ([t', f]).take (i - pre.length) = [t', f] :=
          List.take_of_length_le (by simp only [List.length_cons, List.length_nil]; omega)
        rw [e1]
        simp only [List.length_cons, List.length_nil]
        rw [show i - pre.length - 2 = i - (pre.length + 2) from by omega]
        simp only [List.append_assoc]
      have h2 : (pre ++ [f, t] ++ suf).take i =
          pre ++ [f, t] ++ suf.take (i - (pre.length + 2)) := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega : pre.length ≤ i),
          List.take_append]
        have e1 : ([f, t]).take (i - pre.length) = [f, t] :=
          List.take_of_length_le (by simp only [List.length_cons, List.length_nil]; omega)
        rw [e1]
        simp only [List.length_cons, List.length_nil]
        rw [show i - pre.length - 2 = i - (pre.length + 2) from by omega]
        simp only [List.append_assoc]
      rw [h1, h2]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ht, ht2]

/-- The timing state at a swapped index other than the tick's own is unchanged
    by a tick swap. -/
theorem uarchAt_swapIdx {x : Execution} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {pre suf : List Ev} {f t t' : Ev} {cell : Nat}
    (hwf : x.WellFormed) (hL : evList x = pre ++ [f, t] ++ suf)
    (ht : t.setsCell = none) (ht' : t'.setsCell = none) {i : Nat}
    (hi : i ≠ pre.length + 1) (hi2 : i ≤ x.size) :
    (Execution.ofList (pre ++ [t', f] ++ suf) dom dur).uarchAt (swapIdx pre.length i) cell =
      x.uarchAt i cell := by
  have hy : ∀ j, j ≤ (pre ++ [t', f] ++ suf).length →
      (Execution.ofList (pre ++ [t', f] ++ suf) dom dur).uarchAt j cell =
        ((pre ++ [t', f] ++ suf).take j).foldl
          (fun w e => e.setsCell.elim w (fun p => if p.1 = cell then p.2 else w)) 0 := by
    intro j hj
    apply swap_uarchAt_eq_take_fold _ j hj
    intro k _
    rw [ofList_event]
  have hx : ∀ j, j ≤ (evList x).length → x.uarchAt j cell =
      ((evList x).take j).foldl
        (fun w e => e.setsCell.elim w (fun p => if p.1 = cell then p.2 else w)) 0 := by
    intro j hj
    apply swap_uarchAt_eq_take_fold _ j hj
    intro k hk
    rw [evList_getElem? hwf (by rw [evList_length hwf] at hk; exact hk)]
  have hlen : (pre ++ [t', f] ++ suf).length = (evList x).length := by
    rw [hL]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hle1 : swapIdx pre.length i ≤ (pre ++ [t', f] ++ suf).length := by
    rw [hlen, evList_length hwf]
    by_cases hip : i = pre.length
    · rw [hip]
      simp only [swapIdx, ↓reduceIte]
      rw [← evList_length hwf, hL]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have hsw : swapIdx pre.length i = i := by
        simp only [swapIdx]
        rw [if_neg (by intro hh; omega), if_neg hi]
      rw [hsw]
      exact hi2
  rw [hy _ hle1, hx i (by rw [evList_length hwf]; exact hi2), hL]
  apply foldl_take_swapIdx _ _ hi
  · intro a
    simp only [ht', Option.elim_none]
  · intro a
    simp only [ht, Option.elim_none]

/-- The locks before a swapped index other than the tick's own are unchanged
    by a tick swap, when a tick is the identity lock step. -/
theorem locksAt_swapIdx {x : Execution} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {pre suf : List Ev} {f t t' : Ev}
    (hwf : x.WellFormed) (hL : evList x = pre ++ [f, t] ++ suf)
    (ht : ∀ a, lockStep a t = a) (ht' : ∀ a, lockStep a t' = a) {i : Nat}
    (hi : i ≠ pre.length + 1) (hi2 : i ≤ x.size) :
    (Execution.ofList (pre ++ [t', f] ++ suf) dom dur).locksAt (swapIdx pre.length i) =
      x.locksAt i := by
  have hfun : (Execution.ofList (pre ++ [t', f] ++ suf) dom dur).event =
      fun j => (pre ++ [t', f] ++ suf)[j]? := funext fun j => ofList_event _ _ _
  have hlen : (pre ++ [t', f] ++ suf).length = (evList x).length := by
    rw [hL]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hle1 : swapIdx pre.length i ≤ (pre ++ [t', f] ++ suf).length := by
    rw [hlen, evList_length hwf]
    by_cases hip : i = pre.length
    · rw [hip]
      simp only [swapIdx, ↓reduceIte]
      rw [← evList_length hwf, hL]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have hsw : swapIdx pre.length i = i := by
        simp only [swapIdx]
        rw [if_neg (by intro hh; omega), if_neg hi]
      rw [hsw]
      exact hi2
  simp only [Execution.locksAt, hfun, filterMap_event_eq_take hwf (n := i) hi2]
  rw [filterMap_range_eq_take (n := swapIdx pre.length i) hle1, hL]
  exact foldl_take_swapIdx ht' ht hi

/-- The tickets before a swapped index other than the tick's own are unchanged
    by a tick swap, when a tick is the identity ticket step. -/
theorem ticketsAt_swapIdx {x : Execution} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {pre suf : List Ev} {f t t' : Ev}
    (hwf : x.WellFormed) (hL : evList x = pre ++ [f, t] ++ suf)
    (ht : ∀ a, ticketStep a t = a) (ht' : ∀ a, ticketStep a t' = a) {i : Nat}
    (hi : i ≠ pre.length + 1) (hi2 : i ≤ x.size) :
    (Execution.ofList (pre ++ [t', f] ++ suf) dom dur).ticketsAt (swapIdx pre.length i) =
      x.ticketsAt i := by
  have hfun : (Execution.ofList (pre ++ [t', f] ++ suf) dom dur).event =
      fun j => (pre ++ [t', f] ++ suf)[j]? := funext fun j => ofList_event _ _ _
  have hlen : (pre ++ [t', f] ++ suf).length = (evList x).length := by
    rw [hL]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hle1 : swapIdx pre.length i ≤ (pre ++ [t', f] ++ suf).length := by
    rw [hlen, evList_length hwf]
    by_cases hip : i = pre.length
    · rw [hip]
      simp only [swapIdx, ↓reduceIte]
      rw [← evList_length hwf, hL]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have hsw : swapIdx pre.length i = i := by
        simp only [swapIdx]
        rw [if_neg (by intro hh; omega), if_neg hi]
      rw [hsw]
      exact hi2
  simp only [Execution.ticketsAt, hfun, filterMap_event_eq_take hwf (n := i) hi2]
  rw [filterMap_range_eq_take (n := swapIdx pre.length i) hle1, hL]
  exact foldl_take_swapIdx ht' ht hi

/-- The handles held before a swapped index other than the tick's own are
    unchanged by a tick swap, when a tick is the identity held step. -/
theorem heldList_swapIdx {x : Execution} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {pre suf : List Ev} {f t t' : Ev} {c : Ctx}
    (hwf : x.WellFormed) (hL : evList x = pre ++ [f, t] ++ suf)
    (ht : ∀ a, heldStep c a t = a) (ht' : ∀ a, heldStep c a t' = a) {i : Nat}
    (hi : i ≠ pre.length + 1) (hi2 : i ≤ x.size) :
    (Execution.ofList (pre ++ [t', f] ++ suf) dom dur).heldList c (swapIdx pre.length i) =
      x.heldList c i := by
  have hfun : (Execution.ofList (pre ++ [t', f] ++ suf) dom dur).event =
      fun j => (pre ++ [t', f] ++ suf)[j]? := funext fun j => ofList_event _ _ _
  have hlen : (pre ++ [t', f] ++ suf).length = (evList x).length := by
    rw [hL]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hle1 : swapIdx pre.length i ≤ (pre ++ [t', f] ++ suf).length := by
    rw [hlen, evList_length hwf]
    by_cases hip : i = pre.length
    · rw [hip]
      simp only [swapIdx, ↓reduceIte]
      rw [← evList_length hwf, hL]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have hsw : swapIdx pre.length i = i := by
        simp only [swapIdx]
        rw [if_neg (by intro hh; omega), if_neg hi]
      rw [hsw]
      exact hi2
  simp only [Execution.heldList, hfun, filterMap_event_eq_take hwf (n := i) hi2]
  rw [filterMap_range_eq_take (n := swapIdx pre.length i) hle1, hL]
  exact foldl_take_swapIdx ht' ht hi

end Gabbro.Core.Goal.M1
