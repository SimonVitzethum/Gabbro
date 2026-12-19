module

public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Axiomatic.Timing

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  General facts for reordering arguments over machine B (assignment K3-W6b):
  `Ev.untimed` preserves the constructor of an event, so at a position whose
  untimed event is a tick, send, spawn, end or touch, the timed event there is
  of the same kind (a touch even with the same cell and value, since untimed
  keeps touches). Hence the cell-setting effect of an event is read off its
  untimed image except for transient runs, whose cell and starting state the
  untimed image zeroes. The timing state before an index is then the fold over
  the untimed prefix list.
-/

/-- An event whose untimed image is a touch is that touch. -/
theorem swap_untimed_touch {e : Ev} {c cell w : Nat}
    (h : e.untimed = .touch c cell w) : e = .touch c cell w := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  cases h
  rfl

/-- An event whose untimed image is a tick sets no timing cell. -/
theorem swap_untimed_tick_setsCell {e : Ev} {c d : Nat} {rd : Bool}
    (h : e.untimed = .tick c d rd) : e.setsCell = none := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  rfl

/-- An event whose untimed image is a send sets no timing cell. -/
theorem swap_untimed_send_setsCell {e : Ev} {c ch : Nat} {m : Message} {r : Bool}
    (h : e.untimed = .send c m ch r none) : e.setsCell = none := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  rfl

/-- An event whose untimed image is a spawn sets no timing cell. -/
theorem swap_untimed_spawn_setsCell {e : Ev} {c c' d : Nat}
    (h : e.untimed = .spawn c c' d) : e.setsCell = none := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  rfl

/-- An event whose untimed image is an end of context sets no timing cell. -/
theorem swap_untimed_endCtx_setsCell {e : Ev} {c : Nat}
    (h : e.untimed = .endCtx c shp) : e.setsCell = none := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  rfl

/-- The cell-setting effect at an optional position whose untimed image is a
    touch is that touch's cell and value. -/
theorem swap_bind_setsCell_touch {o : Option Ev} {c cell w : Nat}
    (h : o.map Ev.untimed = some (.touch c cell w)) :
    o.bind Ev.setsCell = some (cell, w) := by
  cases o with
  | none => cases h
  | some e =>
    simp only [Option.map_some, Option.some.injEq] at h
    show e.setsCell = some (cell, w)
    rw [swap_untimed_touch h]
    rfl

/-- The cell-setting effect at an optional position whose untimed image is a
    tick is none. -/
theorem swap_bind_setsCell_tick {o : Option Ev} {c d : Nat} {rd : Bool}
    (h : o.map Ev.untimed = some (.tick c d rd)) :
    o.bind Ev.setsCell = none := by
  cases o with
  | none => cases h
  | some e =>
    simp only [Option.map_some, Option.some.injEq] at h
    show e.setsCell = none
    rw [swap_untimed_tick_setsCell h]

/-- The cell-setting effect at an optional position whose untimed image is a
    send is none. -/
theorem swap_bind_setsCell_send {o : Option Ev} {c ch : Nat} {m : Message} {r : Bool}
    (h : o.map Ev.untimed = some (.send c m ch r none)) :
    o.bind Ev.setsCell = none := by
  cases o with
  | none => cases h
  | some e =>
    simp only [Option.map_some, Option.some.injEq] at h
    show e.setsCell = none
    rw [swap_untimed_send_setsCell h]

/-- The cell-setting effect at an optional position whose untimed image is a
    spawn is none. -/
theorem swap_bind_setsCell_spawn {o : Option Ev} {c c' d : Nat}
    (h : o.map Ev.untimed = some (.spawn c c' d)) :
    o.bind Ev.setsCell = none := by
  cases o with
  | none => cases h
  | some e =>
    simp only [Option.map_some, Option.some.injEq] at h
    show e.setsCell = none
    rw [swap_untimed_spawn_setsCell h]

/-- The cell-setting effect at an optional position whose untimed image is an
    end of context is none. -/
theorem swap_bind_setsCell_endCtx {o : Option Ev} {c : Nat}
    (h : o.map Ev.untimed = some (.endCtx c shp)) :
    o.bind Ev.setsCell = none := by
  cases o with
  | none => cases h
  | some e =>
    simp only [Option.map_some, Option.some.injEq] at h
    show e.setsCell = none
    rw [swap_untimed_endCtx_setsCell h]

/-- Taking `k` elements and appending the next one gives the take of `k + 1`. -/
theorem swap_take_snoc {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    l.take k ++ [l[k]'hk] = l.take (k + 1) := by
  revert hk
  induction k generalizing l with
  | zero =>
    intro hk
    cases l with
    | nil =>
      simp only [List.length_nil, Nat.not_lt_zero] at hk
    | cons a l' => rfl
  | succ n ih =>
    intro hk
    cases l with
    | nil =>
      simp only [List.length_nil, Nat.not_lt_zero] at hk
    | cons a l' =>
      have hk' : n < l'.length := by
        simp only [List.length_cons] at hk
        omega
      show (a :: l'.take n) ++ [l'[n]'hk'] = a :: l'.take (n + 1)
      rw [List.cons_append, ih l' hk']

/-- The timing state of `y` at `cell` before index `j` is the fold of the
    cell-setting effects of the first `j` events of `l`, when those effects
    agree with `y`'s at every index below the length of `l`. -/
theorem swap_uarchAt_eq_take_fold {y : Execution} {l : List Ev} {cell : Nat}
    (h : ∀ i, i < l.length → ((y.event i).bind Ev.setsCell) = ((l[i]?).bind Ev.setsCell)) :
    ∀ j, j ≤ l.length → y.uarchAt j cell =
      (l.take j).foldl (fun w e => e.setsCell.elim w (fun p => if p.1 = cell then p.2 else w)) 0 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hlt : j < l.length := by omega
    have ih' := ih (by omega)
    have hstep := h j hlt
    rw [Execution.uarchAt, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← swap_take_snoc l j hlt, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← ih', Execution.uarchAt, hstep, List.getElem?_eq_getElem hlt]
    rfl

end Gabbro.Core.Goal.M1
