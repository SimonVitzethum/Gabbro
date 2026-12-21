module

public import Core.Trusted.Axiomatic.Thread.Base2
public import Core.Trusted.Reading
public import Core.Trusted.Proofs.AB.Inv.Snoc

/-
  The queue of posted device writes a reading carries, newest first, and how it moves under one
  appended event: a landed drain removes only the named entry, a coalescing drain every queued
  write at its word, a crash or reset all of them.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The capability a handle names. -/
def capOfHandle (h : Handle) : Cap := ⟨h.base, h.gen, h.write⟩

theorem toHandle_capOfHandle (h : Handle) : toHandle (capOfHandle h) = h := by
  cases h
  rfl

theorem capOfHandle_toHandle (c : Cap) : capOfHandle (toHandle c) = c := by
  cases c
  rfl

/-- The queued device writes of a reading, newest first: a device write enters the queue at its
    index and leaves it at the first event after it that consumes it (a coalescing drain of its
    word, a landed drain naming it, a crash or a reset); each entry is recorded by the writing
    handle's capability and its event. -/
def queueOf (evs : List Ev) : List (Cap × Event) :=
  (List.range evs.length).reverse.filterMap fun w => match evs[w]? with
    | some (Ev.devWrite h e) => if e.kind.writes &&
        ((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h e k)) then
        some (capOfHandle h, e) else none
    | _ => none

theorem filterMap_filter_comm {α β : Type} (l : List α) (f : α → Option β) (p : β → Bool) :
    (l.filterMap f).filter p = l.filterMap (fun w => (f w).filter p) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hf : f x with
    | none =>
      simp only [List.filterMap_cons, hf, Option.filter_none, ih]
    | some b =>
      by_cases hb : p b <;>
        simp only [List.filterMap_cons, hf, List.filter_cons, Option.filter_some, hb, ih, ite_true,
          ite_false, reduceCtorEq]


theorem filterMap_congr_of_mem {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ w ∈ l, f w = g w) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      ih (fun w hw => h w (List.mem_cons_of_mem x hw))]

theorem all_range_succ' {n : Nat} {f : Nat → Bool} :
    ((List.range (n + 1)).all f) = ((List.range n).all f && f n) := by
  rw [List.range_succ, List.all_append]
  simp only [List.all_cons, List.all_nil, Bool.and_true]

theorem range_succ_reverse (n : Nat) :
    (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
  rw [List.range_succ, List.reverse_append]
  rfl

theorem map_filter_eq_filter_map {α β : Type} (l : List α) (f : α → Bool) (g : α → β)
    (p : β → Bool) (h : ∀ a, f a = p (g a)) :
    (l.filter f).map g = (l.map g).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : p (g x) = true <;>
      simp only [List.filter_cons, List.map_cons, h x, hx, ih, ite_true, ite_false, reduceCtorEq]

theorem queueOf_snoc_devWrite {evs : List Ev} {h : Handle} {ee : Event}
    (hwr : ee.kind.writes = true) :
    queueOf (evs ++ [.devWrite h ee]) = (capOfHandle h, ee) :: queueOf evs := by
  have hce : ∀ (h' : Handle) (e' : Event) (k : Nat), k < evs.length →
      consumesEntryAt (evs ++ [.devWrite h ee]) h' e' k = consumesEntryAt evs h' e' k := by
    intro h' e' k hk
    unfold consumesEntryAt
    rw [get_snoc_lt hk]
  have hterm : ∀ (h' : Handle) (e' : Event) (w : Nat), w < evs.length →
      !(decide (w < evs.length) && consumesEntryAt (evs ++ [.devWrite h ee]) h' e' evs.length) = true := by
    intro h' e' w hw
    have hc0 : consumesEntryAt (evs ++ [.devWrite h ee]) h' e' evs.length = false := by
      unfold consumesEntryAt
      rw [get_snoc_eq]
    rw [decide_eq_true hw, Bool.true_and, hc0]
    rfl
  have hall0 : ((List.range (evs.length + 1)).all fun k =>
      !(decide (evs.length < k) && consumesEntryAt (evs ++ [.devWrite h ee]) h ee k)) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    simp only [decide_eq_false (by omega : ¬ evs.length < k), Bool.false_and, Bool.not_false]
  unfold queueOf
  rw [length_snoc, range_succ_reverse, List.filterMap_cons, get_snoc_eq]
  simp only [hwr, hall0, Bool.true_and, eq_self_iff_true, ite_true]
  congr 1
  apply filterMap_congr_of_mem
  intro w hw
  rw [List.mem_reverse, List.mem_range] at hw
  rw [get_snoc_lt hw]
  cases hev : evs[w]? with
  | none => rfl
  | some y =>
    cases y with
    | devWrite h' e' =>
      have hall : ((List.range (evs.length + 1)).all fun k =>
          !(decide (w < k) && consumesEntryAt (evs ++ [.devWrite h ee]) h' e' k)) =
          ((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h' e' k)) := by
        rw [all_range_succ']
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro htrue
          rw [Bool.and_eq_true] at htrue
          apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          have hk2 := List.all_eq_true.mp htrue.1 k (List.mem_range.mpr hk)
          rwa [hce h' e' k hk] at hk2
        · intro htrue
          rw [Bool.and_eq_true]
          refine ⟨?_, hterm h' e' w hw⟩
          apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
          rwa [← hce h' e' k hk] at hk2
      dsimp only
      rw [hall]
    | _ => rfl

theorem queueOf_snoc_drainDev {evs : List Ev} {l' : Loc} :
    queueOf (evs ++ [.drainDev l']) =
      (queueOf evs).filter (fun q => !(decide (l' = q.2.loc))) := by
  have hce : ∀ (h' : Handle) (e' : Event) (k : Nat), k < evs.length →
      consumesEntryAt (evs ++ [.drainDev l']) h' e' k = consumesEntryAt evs h' e' k := by
    intro h' e' k hk
    unfold consumesEntryAt
    rw [get_snoc_lt hk]
  unfold queueOf
  rw [length_snoc, range_succ_reverse, List.filterMap_cons, get_snoc_eq]
  simp only [filterMap_filter_comm, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
  apply filterMap_congr_of_mem
  intro w hw
  rw [List.mem_reverse, List.mem_range] at hw
  rw [get_snoc_lt hw]
  cases hev : evs[w]? with
  | none => rfl
  | some y =>
    cases y with
    | devWrite h' e' =>
      have hterm : consumesEntryAt (evs ++ [.drainDev l']) h' e' evs.length =
          decide (l' = e'.loc) := by
        unfold consumesEntryAt
        rw [get_snoc_eq]
      have hall : ((List.range (evs.length + 1)).all fun k =>
          !(decide (w < k) && consumesEntryAt (evs ++ [.drainDev l']) h' e' k)) =
          (((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h' e' k)) &&
            !(decide (l' = e'.loc))) := by
        rw [all_range_succ', hterm, decide_eq_true hw, Bool.true_and]
        congr 1
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro htrue
          apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
          rwa [hce h' e' k hk] at hk2
        · intro htrue
          apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
          rwa [← hce h' e' k hk] at hk2
      dsimp only
      rw [hall]
      by_cases hc : (e'.kind.writes &&
          ((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h' e' k))) = true
      · have hcs := hc
        rw [Bool.and_eq_true] at hcs
        by_cases hl2 : l' = e'.loc
        · simp only [hcs.1, hcs.2, hl2, decide_eq_true hl2, Bool.not_true, Bool.and_false,
            Bool.false_and, ite_false, Option.filter_some, Option.filter_none, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
        · simp only [hcs.1, hcs.2, decide_eq_false hl2, Bool.not_false, Bool.and_true, ite_true,
            Option.filter_some, decide_eq_false hl2, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
      · by_cases hc1 : e'.kind.writes = true
        · have hall0 : ((List.range evs.length).all fun k =>
              !(decide (w < k) && consumesEntryAt evs h' e' k)) = false := by
            cases hall2 : ((List.range evs.length).all fun k =>
                !(decide (w < k) && consumesEntryAt evs h' e' k)) with
            | false => rfl
            | true =>
              have htrue : (e'.kind.writes &&
                  ((List.range evs.length).all fun k =>
                    !(decide (w < k) && consumesEntryAt evs h' e' k))) = true := by
                simp only [hc1, hall2, Bool.true_and, eq_self_iff_true, ite_true, decide_true, reduceCtorEq]
              exact absurd htrue hc
          simp only [hall, hall0, Bool.false_and, Bool.and_false, ite_false, Option.filter_none, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
        · simp only [hc1, Bool.false_and, ite_false, Option.filter_none, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
    | _ => rfl

theorem queueOf_snoc_drainDevTo {evs : List Ev} {hh : Handle} {ee : Event} {vv : Nat} :
    queueOf (evs ++ [.drainDevTo hh ee vv]) =
      (queueOf evs).filter (fun q => !(decide (hh = toHandle q.1) && ee.same q.2)) := by
  have hce : ∀ (h' : Handle) (e' : Event) (k : Nat), k < evs.length →
      consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' k = consumesEntryAt evs h' e' k := by
    intro h' e' k hk
    unfold consumesEntryAt
    rw [get_snoc_lt hk]
  unfold queueOf
  rw [length_snoc, range_succ_reverse, List.filterMap_cons, get_snoc_eq]
  simp only [filterMap_filter_comm, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
  apply filterMap_congr_of_mem
  intro w hw
  rw [List.mem_reverse, List.mem_range] at hw
  rw [get_snoc_lt hw]
  cases hev : evs[w]? with
  | none => rfl
  | some y =>
    cases y with
    | devWrite h' e' =>
      have hterm : consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' evs.length =
          (decide (hh = h') && ee.same e') := by
        unfold consumesEntryAt
        rw [get_snoc_eq]
      have hall : ((List.range (evs.length + 1)).all fun k =>
          !(decide (w < k) && consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' k)) =
          (((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h' e' k)) &&
            !(decide (hh = h') && ee.same e')) := by
        rw [all_range_succ', hterm, decide_eq_true hw, Bool.true_and]
        congr 1
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro htrue
          apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
          rwa [hce h' e' k hk] at hk2
        · intro htrue
          apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
          rwa [← hce h' e' k hk] at hk2
      dsimp only
      rw [hall]
      by_cases hc : (e'.kind.writes &&
          ((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h' e' k))) = true
      · have hcs := hc
        rw [Bool.and_eq_true] at hcs
        by_cases hl2 : hh = h' ∧ ee.same e' = true
        · have hdec : (decide (hh = h') && ee.same e') = true := by
            simp only [decide_eq_true hl2.1, hl2.2, Bool.true_and, eq_self_iff_true, ite_true, decide_true, reduceCtorEq]
          simp only [hcs.1, hcs.2, hdec, Bool.not_true, Bool.and_false, Bool.false_and, ite_false,
            Option.filter_some, toHandle_capOfHandle, decide_eq_true hl2.1, hl2.2, Bool.true_and,
            Bool.not_true, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
        · simp only [hcs.1, hcs.2, Bool.and_true, ite_true, Option.filter_some, toHandle_capOfHandle, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
      · by_cases hc1 : e'.kind.writes = true
        · have hall0 : ((List.range evs.length).all fun k =>
              !(decide (w < k) && consumesEntryAt evs h' e' k)) = false := by
            cases hall2 : ((List.range evs.length).all fun k =>
                !(decide (w < k) && consumesEntryAt evs h' e' k)) with
            | false => rfl
            | true =>
              have htrue : (e'.kind.writes &&
                  ((List.range evs.length).all fun k =>
                    !(decide (w < k) && consumesEntryAt evs h' e' k))) = true := by
                simp only [hc1, hall2, Bool.true_and, eq_self_iff_true, ite_true, decide_true, reduceCtorEq]
              exact absurd htrue hc
          simp only [hall0, Bool.false_and, Bool.and_false, ite_false, Option.filter_none, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
        · simp only [hc1, Bool.false_and, ite_false, Option.filter_none, eq_self_iff_true, ite_true, decide_true, reduceCtorEq, Bool.true_and]
    | _ => rfl

theorem queueOf_snoc_crashlike {evs : List Ev} {e : Ev}
    (hc : e = .crash ∨ ∃ d, e = .resetDev d) :
    queueOf (evs ++ [e]) = [] := by
  have hce : ∀ (h' : Handle) (e' : Event) (k : Nat), k < evs.length →
      consumesEntryAt (evs ++ [e]) h' e' k = consumesEntryAt evs h' e' k := by
    intro h' e' k hk
    unfold consumesEntryAt
    rw [get_snoc_lt hk]
  unfold queueOf
  rw [length_snoc]
  apply List.filterMap_eq_nil_iff.mpr
  intro w hw
  rw [List.mem_reverse, List.mem_range] at hw
  by_cases hwl : w = evs.length
  · subst hwl
    rw [get_snoc_eq]
    cases e with
    | crash => rfl
    | resetDev d => rfl
    | _ => rcases hc with h | ⟨d, h⟩ <;> cases h
  · have hwlt : w < evs.length := by omega
    rw [get_snoc_lt hwlt]
    cases hev : evs[w]? with
    | none => rfl
    | some y =>
      cases y with
      | devWrite h' e' =>
        have hterm : consumesEntryAt (evs ++ [e]) h' e' evs.length = true := by
          unfold consumesEntryAt
          rw [get_snoc_eq]
          rcases hc with rfl | ⟨d, rfl⟩
          · rfl
          · rfl
        have hall : ((List.range (evs.length + 1)).all fun k =>
            !(decide (w < k) && consumesEntryAt (evs ++ [e]) h' e' k)) = false := by
          rw [all_range_succ', hterm]
          simp only [decide_eq_true hwlt, Bool.true_and, Bool.not_true, Bool.and_false]
        simp only [hall, Bool.and_false, Bool.false_and, ite_false, reduceCtorEq]
      | _ => rfl

theorem queueOf_snoc_other {evs : List Ev} {e : Ev}
    (hdev : ∀ h ee, e ≠ .devWrite h ee)
    (hcons : ∀ h' e', consumesEntryAt (evs ++ [e]) h' e' evs.length = false) :
    queueOf (evs ++ [e]) = queueOf evs := by
  have hce : ∀ (h' : Handle) (e' : Event) (k : Nat), k < evs.length →
      consumesEntryAt (evs ++ [e]) h' e' k = consumesEntryAt evs h' e' k := by
    intro h' e' k hk
    unfold consumesEntryAt
    rw [get_snoc_lt hk]
  unfold queueOf
  rw [length_snoc, range_succ_reverse, List.filterMap_cons, get_snoc_eq]
  split
  · apply filterMap_congr_of_mem
    intro w hw
    rw [List.mem_reverse, List.mem_range] at hw
    rw [get_snoc_lt hw]
    cases hev : evs[w]? with
    | none => rfl
    | some y =>
      cases y with
      | devWrite h' e' =>
        have hall : ((List.range (evs.length + 1)).all fun k =>
            !(decide (w < k) && consumesEntryAt (evs ++ [e]) h' e' k)) =
            ((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h' e' k)) := by
          rw [all_range_succ', hcons h' e', decide_eq_true hw, Bool.true_and, Bool.not_false,
            Bool.and_true]
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro htrue
            apply List.all_eq_true.mpr
            intro k hk
            rw [List.mem_range] at hk
            have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
            rwa [hce h' e' k hk] at hk2
          · intro htrue
            apply List.all_eq_true.mpr
            intro k hk
            rw [List.mem_range] at hk
            have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
            rwa [← hce h' e' k hk] at hk2
        dsimp only
        rw [hall]
      | _ => rfl

  · rename_i b heq
    cases e with
    | devWrite h ee => exact absurd rfl (hdev h ee)
    | _ =>
      dsimp only at heq
      cases heq
end Gabbro.Core.AB
