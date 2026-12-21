module

public import Core.Trusted.Proofs.AB.Inv.Queue.QueueOf

/-
  The segment of the first queued write at a word in a reading: its device write is the last
  unconsumed writing device write at that word.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The segment of the first queued write at `l` in a reading: its device write is the last
    unconsumed writing device write at `l`, and every later writing device write at `l` is
    consumed before the end of the reading. -/
theorem segment_find_aux {evs : List Ev} {l : Loc} {via : Cap} {e : Event} :
    ∀ n, n ≤ evs.length →
      ((List.range n).reverse.filterMap (fun w => match evs[w]? with
        | some (Ev.devWrite h e') => if e'.kind.writes &&
            ((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h e' w k)) then
            some (capOfHandle h, e') else none
        | _ => none)).find? (fun q => q.2.loc = l) = some (via, e) →
      ∃ w, w < n ∧ evs[w]? = some (.devWrite (toHandle via) e) ∧ e.kind.writes = true ∧
        (∀ k, w < k → k < evs.length → consumesEntryAt evs (toHandle via) e w k = false) ∧
        (∀ w' h' e', w < w' → w' < n → evs[w']? = some (.devWrite h' e') →
          e'.kind.writes = true → e'.loc = l →
          ∃ k, w' < k ∧ k < evs.length ∧ consumesEntryAt evs h' e' w' k = true) := by
  intro n
  induction n with
  | zero =>
    intro _ hf
    simp only [List.range_zero, List.reverse_nil, List.filterMap_nil, List.find?_nil] at hf
    cases hf
  | succ n ih =>
    intro hn hf
    have hrr : (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
      rw [List.range_succ, List.reverse_append]
      rfl
    rw [hrr, List.filterMap_cons] at hf
    cases hev : evs[n]? with
    | none =>
      simp only [hev, List.find?_cons] at hf
      obtain ⟨w, hwlt, hw, hwr, hnc, hcl⟩ := ih (by omega) hf
      refine ⟨w, by omega, hw, hwr, hnc, ?_⟩
      intro w' h' e' hw1 hw2 hev' hw3 hl'
      by_cases hwn : w' = n
      · subst hwn
        rw [hev] at hev'
        cases hev'
      · exact hcl w' h' e' hw1 (by omega) hev' hw3 hl'
    | some x =>
      cases x with
      | devWrite h e' =>
        by_cases hc : (e'.kind.writes &&
            ((List.range evs.length).all fun k => !(decide (n < k) && consumesEntryAt evs h e' n k))) = true
        · rw [hev] at hf
          simp only [hc, eq_self_iff_true, ite_true] at hf
          by_cases hl2 : e'.loc = l
          · simp only [List.find?_cons, decide_eq_true hl2] at hf
            have hpair := Option.some.inj hf
            injection hpair with hvia hee
            subst hvia
            subst hee
            have hcs := hc
            rw [Bool.and_eq_true] at hcs
            refine ⟨n, by omega, ?_, hcs.1, ?_, ?_⟩
            · rw [hev, toHandle_capOfHandle]
            · intro k hk1 hk2
              have hall := hcs.2
              have hmem := List.all_eq_true.mp hall k (List.mem_range.mpr hk2)
              simp only [Bool.not_eq_true', decide_eq_true hk1, Bool.true_and] at hmem
              exact hmem
            · intro w' h' e'1 hw1 hw2 _ _ _
              omega
          · simp only [List.find?_cons, decide_eq_false hl2] at hf
            obtain ⟨w, hwlt, hw, hwr, hnc, hcl⟩ := ih (by omega) hf
            refine ⟨w, by omega, hw, hwr, hnc, ?_⟩
            intro w' h' e'1 hw1 hw2 hev' hw3 hl'
            by_cases hwn : w' = n
            · subst hwn
              rw [hev] at hev'
              have hpair : (Ev.devWrite h e' : Ev) = .devWrite h' e'1 := Option.some.inj hev'
              injection hpair with hh1 hh2
              subst hh1
              subst hh2
              exact absurd hl' hl2
            · exact hcl w' h' e'1 hw1 (by omega) hev' hw3 hl'
        · rw [hev] at hf
          simp only [hc, reduceCtorEq, ite_false] at hf
          obtain ⟨w, hwlt, hw, hwr, hnc, hcl⟩ := ih (by omega) hf
          refine ⟨w, by omega, hw, hwr, hnc, ?_⟩
          intro w' h' e'1 hw1 hw2 hev' hw3 hl'
          by_cases hwn : w' = n
          · rw [hwn] at hev'
            rw [hev] at hev'
            have hpair : (Ev.devWrite h e' : Ev) = .devWrite h' e'1 := Option.some.inj hev'
            injection hpair with hh1 hh2
            have hall : ((List.range evs.length).all fun k =>
                !(decide (n < k) && consumesEntryAt evs h e' n k)) = false := by
              cases hall2 : ((List.range evs.length).all fun k =>
                  !(decide (n < k) && consumesEntryAt evs h e' n k)) with
              | false => rfl
              | true =>
                rw [← hh2] at hw3
                have htrue : (e'.kind.writes &&
                    ((List.range evs.length).all fun k =>
                      !(decide (n < k) && consumesEntryAt evs h e' n k))) = true := by
                  simp only [hw3, hall2, Bool.true_and]
                exact absurd htrue hc
            have hex : ∃ k ∈ List.range evs.length,
                (!(decide (n < k) && consumesEntryAt evs h e' n k)) = false := by
              by_contra hcon
              have hall3 : ((List.range evs.length).all fun k =>
                  !(decide (n < k) && consumesEntryAt evs h e' n k)) = true := by
                apply List.all_eq_true.mpr
                intro k hk
                by_contra hkc
                exact hcon ⟨k, hk, by
                  cases hkc2 : (!(decide (n < k) && consumesEntryAt evs h e' n k)) with
                  | false => rfl
                  | true => exact absurd hkc2 hkc⟩
              rw [hall3] at hall
              cases hall
            obtain ⟨k, hk, hkt⟩ := hex
            rw [List.mem_range] at hk
            have hk2 : n < k := by
              by_contra hcon2
              simp only [decide_eq_false hcon2, Bool.false_and, Bool.not_false, reduceCtorEq] at hkt
            have hk3 : consumesEntryAt evs h e' n k = true := by
              have htrue : (decide (n < k) && consumesEntryAt evs h e' n k) = true := by
                cases hc2 : consumesEntryAt evs h e' n k with
                | false => simp only [hc2, Bool.and_false, Bool.not_false, reduceCtorEq] at hkt
                | true => simp only [decide_eq_true hk2, hc2, Bool.true_and]
              have htrue2 := htrue
              rw [Bool.and_eq_true] at htrue2
              exact htrue2.2
            exact ⟨k, by omega, hk, by rw [← hh1, ← hh2, hwn]; exact hk3⟩
          · exact hcl w' h' e'1 hw1 (by omega) hev' hw3 hl'
      | _ =>
        rw [hev] at hf
        simp only [] at hf
        obtain ⟨w, hwlt, hw, hwr, hnc, hcl⟩ := ih (by omega) hf
        refine ⟨w, by omega, hw, hwr, hnc, ?_⟩
        intro w' h' e'1 hw1 hw2 hev' hw3 hl'
        by_cases hwn : w' = n
        · subst hwn
          rw [hev] at hev'
          cases hev'
        · exact hcl w' h' e'1 hw1 (by omega) hev' hw3 hl'

/-- The segment of the first queued write at `l` in a reading, from its queue characterisation. -/
theorem segment_find_of_queueOf {evs : List Ev} {l : Loc} {via : Cap} {e : Event}
    (hf : (queueOf evs).find? (fun q => q.2.loc = l) = some (via, e)) :
    ∃ w, evs[w]? = some (.devWrite (toHandle via) e) ∧ e.kind.writes = true ∧
      (∀ k, w < k → k < evs.length → consumesEntryAt evs (toHandle via) e w k = false) ∧
      (∀ w' h' e', w < w' → w' < evs.length → evs[w']? = some (.devWrite h' e') →
        e'.kind.writes = true → e'.loc = l →
        ∃ k, w' < k ∧ k < evs.length ∧ consumesEntryAt evs h' e' w' k = true) := by
  obtain ⟨w, -, hw, hwr, hnc, hcl⟩ := segment_find_aux evs.length (Nat.le_refl _) hf
  exact ⟨w, hw, hwr, hnc, hcl⟩

/-- The first queued write at `l` in a reading is the segment's write, from its queue
    characterisation: splitting the reversed range at its index, every earlier queued
    entry comes from a later device write at `l`, which the max clause says was consumed. -/
theorem segment_find_of_queueOf_rev {evs : List Ev} {l : Loc} {via : Cap} {e : Event} {w : Nat}
    (hw : evs[w]? = some (.devWrite (toHandle via) e)) (hwr : e.kind.writes = true) (hloc : e.loc = l)
    (hnc : ∀ k, w < k → k < evs.length → consumesEntryAt evs (toHandle via) e w k = false)
    (hmax : ∀ w' h' e', w < w' → w' < evs.length → evs[w']? = some (.devWrite h' e') →
      e'.kind.writes = true → e'.loc = l →
      ∃ k, w' < k ∧ k < evs.length ∧ consumesEntryAt evs h' e' w' k = true) :
    (queueOf evs).find? (fun q => q.2.loc = l) = some (via, e) := by
  have hwlen : w < evs.length := (List.getElem?_eq_some_iff.mp hw).1
  have hsplit : ∀ n w, w < n → (List.range n).reverse =
      ((List.range n).filter (fun k => w < k)).reverse ++ w ::
        ((List.range n).filter (fun k => k < w)).reverse := by
    intro n
    induction n with
    | zero => intro w hw; omega
    | succ n ih =>
      intro w hw
      rw [range_succ_reverse]
      by_cases hwn : w = n
      · subst hwn
        have h1 : (List.range (w + 1)).filter (fun k => w < k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hdec
          rw [List.mem_range] at hx
          simp only [decide_eq_true_eq] at hdec
          omega
        have h2 : (List.range (w + 1)).filter (fun k => k < w) = List.range w := by
          rw [List.range_succ, List.filter_append,
            List.filter_eq_self.mpr (fun x hx => decide_eq_true (List.mem_range.mp hx))]
          simp only [List.filter_cons, decide_eq_false (lt_irrefl w), Bool.false_eq_true, if_false,
            List.filter_nil, List.append_nil]
        rw [h1, h2]
        simp only [List.reverse_nil, List.nil_append]
      · have hlt : w < n := by omega
        have ih' := ih w hlt
        have h1 : (List.range (n + 1)).filter (fun k => w < k) =
            (List.range n).filter (fun k => w < k) ++ [n] := by
          rw [List.range_succ, List.filter_append]
          simp only [List.filter_cons, decide_eq_true hlt, eq_self_iff_true, if_true, List.filter_nil]
        have h2 : (List.range (n + 1)).filter (fun k => k < w) =
            (List.range n).filter (fun k => k < w) := by
          rw [List.range_succ, List.filter_append]
          simp only [List.filter_cons, decide_eq_false (show ¬n < w by omega), Bool.false_eq_true, if_false,
            List.filter_nil, List.append_nil]
        rw [h1, h2]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.cons_append,
          List.nil_append]
        rw [ih']
  have hmem : ∀ q ∈ ((List.range evs.length).filter (fun k => w < k)).reverse.filterMap
      (fun w' => match evs[w']? with
        | some (Ev.devWrite h e) => if e.kind.writes &&
            ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
            some (capOfHandle h, e) else none
        | _ => none), q.2.loc ≠ l := by
    intro q hq
    obtain ⟨w', hw', hqw⟩ := List.mem_filterMap.mp hq
    obtain ⟨-, hwgt⟩ := List.mem_filter.mp (List.mem_reverse.mp hw')
    cases hev' : evs[w']? with
    | none => rw [hev'] at hqw; try dsimp only at hqw; cases hqw
    | some y =>
      cases y with
      | devWrite h' e' =>
        rw [hev'] at hqw; try dsimp only at hqw
        by_cases hcond : (e'.kind.writes &&
            ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h' e' w' k))) = true
        · rw [if_pos hcond] at hqw
          injection hqw with hqeq
          subst hqeq
          by_contra hl'
          have hwlen' : w' < evs.length := (List.getElem?_eq_some_iff.mp hev').1
          have hwgt' : w < w' := decide_eq_true_iff.mp hwgt
          obtain ⟨k, hk1, hk2, hkc⟩ := hmax w' h' e' hwgt' hwlen' hev'
            (Bool.and_eq_true_iff.mp hcond).1 hl'
          have hall := (Bool.and_eq_true_iff.mp hcond).2
          have hterm := List.all_eq_true.mp hall k (List.mem_range.mpr hk2)
          rw [hkc] at hterm
          simp only [decide_eq_true hk1, Bool.and_true, Bool.not_true, reduceCtorEq] at hterm
        · rw [if_neg hcond] at hqw; cases hqw
      | _ => rw [hev'] at hqw; try dsimp only at hqw; cases hqw
  have hfw : (fun w' => match evs[w']? with
      | some (Ev.devWrite h e) => if e.kind.writes &&
          ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
          some (capOfHandle h, e) else none
      | _ => none) w = some (via, e) := by
    show (match evs[w]? with
      | some (Ev.devWrite h e) => if e.kind.writes &&
          ((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h e w k)) then
          some (capOfHandle h, e) else none
      | _ => none) = some (via, e)
    rw [hw]
    try dsimp only
    have hall : ((List.range evs.length).all fun k => !(decide (w < k) &&
        consumesEntryAt evs (toHandle via) e w k)) = true := by
      apply List.all_eq_true.mpr
      intro k hk
      rw [List.mem_range] at hk
      by_cases hwk : w < k
      · rw [hnc k hwk hk]
        simp only [Bool.and_false, Bool.not_false]
      · simp only [decide_eq_false hwk, Bool.false_and, Bool.not_false]
    rw [if_pos (Bool.and_eq_true_iff.mpr ⟨hwr, hall⟩)]
    simp only [capOfHandle_toHandle]
  have hfw2 : (match evs[w]? with
      | some (Ev.devWrite h e) => if e.kind.writes &&
          ((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h e w k)) then
          some (capOfHandle h, e) else none
      | _ => none) = some (via, e) := hfw
  have hcons : List.filterMap (fun w' => match evs[w']? with
      | some (Ev.devWrite h e) => if e.kind.writes &&
          ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
          some (capOfHandle h, e) else none
      | _ => none) (w :: ((List.range evs.length).filter (fun k => k < w)).reverse) =
      (via, e) :: ((List.range evs.length).filter (fun k => k < w)).reverse.filterMap
        (fun w' => match evs[w']? with
          | some (Ev.devWrite h e) => if e.kind.writes &&
              ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
              some (capOfHandle h, e) else none
          | _ => none) := by
    rw [List.filterMap_cons, hfw2]
    try rfl
  unfold queueOf
  refine List.find?_eq_some_iff_append.mpr ⟨?_,
    ((List.range evs.length).filter (fun k => w < k)).reverse.filterMap
      (fun w' => match evs[w']? with
        | some (Ev.devWrite h e) => if e.kind.writes &&
            ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
            some (capOfHandle h, e) else none
        | _ => none),
    ((List.range evs.length).filter (fun k => k < w)).reverse.filterMap
      (fun w' => match evs[w']? with
        | some (Ev.devWrite h e) => if e.kind.writes &&
            ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
            some (capOfHandle h, e) else none
        | _ => none), ?_, ?_⟩
  · exact decide_eq_true hloc
  · rw [hsplit evs.length w hwlen, List.filterMap_append]
    show List.filterMap (fun w' => match evs[w']? with
        | some (Ev.devWrite h e) => if e.kind.writes &&
            ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
            some (capOfHandle h, e) else none
        | _ => none) ((List.range evs.length).filter (fun k => w < k)).reverse ++
      List.filterMap (fun w' => match evs[w']? with
        | some (Ev.devWrite h e) => if e.kind.writes &&
            ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
            some (capOfHandle h, e) else none
        | _ => none) (w :: ((List.range evs.length).filter (fun k => k < w)).reverse) =
    ((List.range evs.length).filter (fun k => w < k)).reverse.filterMap
        (fun w' => match evs[w']? with
          | some (Ev.devWrite h e) => if e.kind.writes &&
              ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
              some (capOfHandle h, e) else none
          | _ => none) ++ (via, e) ::
      ((List.range evs.length).filter (fun k => k < w)).reverse.filterMap
        (fun w' => match evs[w']? with
          | some (Ev.devWrite h e) => if e.kind.writes &&
              ((List.range evs.length).all fun k => !(decide (w' < k) && consumesEntryAt evs h e w' k)) then
              some (capOfHandle h, e) else none
          | _ => none)
    rw [hcons]
  · intro x hx
    have hb2 : decide (x.2.loc = l) = false := decide_eq_false (hmem x hx)
    simp only [hb2, Bool.and_false, Bool.not_false]
end Gabbro.Core.AB
