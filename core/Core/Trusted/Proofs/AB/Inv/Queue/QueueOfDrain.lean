module
public import Core.Trusted.Proofs.AB.Inv.Queue.QueueOf
public import Core.Trusted.Proofs.AB.Inv.Queue.IdentAliveCount
/-
  A landed drain naming one queued device write removes exactly one occurrence of it: the
  oldest identical entry present. On the `queueOf` list (newest first) that is the first
  matching entry of the reversed list, matching A's device-pending queue.
-/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
theorem event_same_eq {a b : Event} (h : a.same b = true) : a = b := by
  cases a
  cases b
  simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  subst h1
  subst h2
  subst h3
  subst h4
  subst h5
  subst h6
  subst h7
  subst h8
  subst h9
  rfl
theorem event_same_self (a : Event) : a.same a = true := by
  cases a <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self]
theorem find?_range_apply (f : Nat → Bool) :
    ∀ (len : Nat),
      ((List.range len).find? f = none ∧ ∀ y, y < len → f y = false) ∨
      ∃ x0, x0 < len ∧ f x0 = true ∧ (∀ y, y < x0 → f y = false) ∧
        (List.range len).find? f = some x0 := by
  intro len
  induction len with
  | zero => exact Or.inl ⟨rfl, fun y hy => (Nat.not_lt_zero y hy).elim⟩
  | succ len ih =>
    obtain (⟨h1, h2⟩ | ⟨x0, hx0, hx0f, hx0min, hx0eq⟩) := ih
    · cases hf : f len with
      | false =>
        refine Or.inl ⟨?_, fun y hy => ?_⟩
        · rw [List.range_succ, List.find?_append, h1]
          simp only [List.find?_cons, hf, List.find?_nil, Option.none_or]
        · by_cases hy2 : y < len
          · exact h2 y hy2
          · have hyl : y = len := by omega
            subst hyl
            exact hf
      | true =>
        refine Or.inr ⟨len, by omega, hf, fun y hy => h2 y hy, ?_⟩
        rw [List.range_succ, List.find?_append, h1]
        simp only [List.find?_cons, hf, Option.none_or]
    · refine Or.inr ⟨x0, by omega, hx0f, hx0min, ?_⟩
      rw [List.range_succ, List.find?_append, hx0eq]
      rfl
theorem filterMap_eraseP_first {α β : Type} [DecidableEq α] (p : β → Bool) (g : α → Option β) :
    ∀ (R : List α), R.Nodup →
      R.filterMap (fun w => if R.find? (fun x => (g x).any p) = some w then none else g w) =
        (R.filterMap g).eraseP p := by
  intro R
  induction R with
  | nil => intro _; rfl
  | cons a R ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    by_cases ha : (g a).any p = true
    · have hw0 : (a :: R).find? (fun x => (g x).any p) = some a := by
        simp only [List.find?_cons, ha]
      obtain ⟨b, hga, hb⟩ : ∃ b, g a = some b ∧ p b = true := by
        cases hga : g a with
        | none =>
          simp only [hga, Option.any_none] at ha
          cases ha
        | some b =>
          refine ⟨b, rfl, ?_⟩
          simp only [hga, Option.any_some] at ha
          exact ha
      have htail :
          R.filterMap (fun w => if (a :: R).find? (fun x => (g x).any p) = some w then none else g w) =
            R.filterMap g := by
        apply filterMap_congr_of_mem
        intro w hw
        have hne : ¬(a :: R).find? (fun x => (g x).any p) = some w := by
          rw [hw0]
          intro hcontra
          have haw : a = w := Option.some.inj hcontra
          subst haw
          exact hnd.1 hw
        rw [if_neg hne]
      have hfa : (fun w => if (a :: R).find? (fun x => (g x).any p) = some w then none else g w) a =
          none := by
        simp only [hw0, eq_self_iff_true, ite_true]
      calc (a :: R).filterMap
            (fun w => if (a :: R).find? (fun x => (g x).any p) = some w then none else g w)
          = R.filterMap g := by
            rw [List.filterMap_cons]
            simp only [hfa, htail]
        _ = ((a :: R).filterMap g).eraseP p := by
            rw [List.filterMap_cons, hga, List.eraseP_cons]
            simp only [hb, eq_self_iff_true, ite_true]
    · have hnf : (g a).any p = false := by
        rw [← Bool.not_eq_true]; exact ha
      have hw0eq : (a :: R).find? (fun x => (g x).any p) =
          R.find? (fun x => (g x).any p) := by
        simp only [List.find?_cons, hnf, Bool.false_eq_true, ite_false]
      have hne : (a :: R).find? (fun x => (g x).any p) ≠ some a := by
        intro hc
        have h1 := List.find?_some hc
        have h1' : (g a).any p = true := h1
        rw [hnf] at h1'
        cases h1'
      have hfa : (fun w => if (a :: R).find? (fun x => (g x).any p) = some w then none else g w) a =
          g a := by
        simp only [if_neg hne]
      have hne2 : R.find? (fun x => (g x).any p) ≠ some a := by
        rw [← hw0eq]; exact hne
      cases hga : g a with
      | none =>
        calc (a :: R).filterMap
              (fun w => if (a :: R).find? (fun x => (g x).any p) = some w then none else g w)
            = R.filterMap (fun w => if R.find? (fun x => (g x).any p) = some w then none else g w) := by
              rw [List.filterMap_cons]
              simp only [hfa, hga, hw0eq, hne2, ite_false]
          _ = ((a :: R).filterMap g).eraseP p := by
              rw [ih hnd.2, List.filterMap_cons, hga]
      | some b =>
        have hb : p b = false := by
          have h1 : (g a).any p = false := hnf
          rw [hga] at h1
          exact h1
        calc (a :: R).filterMap
              (fun w => if (a :: R).find? (fun x => (g x).any p) = some w then none else g w)
            = b :: R.filterMap (fun w => if R.find? (fun x => (g x).any p) = some w then none else g w) := by
              rw [List.filterMap_cons]
              simp only [hfa, hga, hw0eq, hne2, ite_false]
          _ = ((a :: R).filterMap g).eraseP p := by
              rw [ih hnd.2, List.filterMap_cons, hga, List.eraseP_cons]
              simp only [hb, Bool.false_eq_true, ite_false]
theorem queueOf_snoc_drainDevTo {evs : List Ev} {hh : Handle} {ee : Event} {vv : Nat} :
    queueOf (evs ++ [.drainDevTo hh ee vv]) =
      ((queueOf evs).reverse.eraseP (fun q : Cap × Event => decide (hh = toHandle q.1) && ee.same q.2)).reverse := by
  have hce : ∀ (h' : Handle) (e' : Event) (w k : Nat), w < evs.length → k < evs.length →
      consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w k = consumesEntryAt evs h' e' w k := by
    intro h' e' w k hw hk
    unfold consumesEntryAt identAlive
    rw [identState_congr (fun j hj => get_snoc_lt (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk))]
  have halive_iff : ∀ (h' : Handle) (e' : Event) (w : Nat), w < evs.length →
      evs[w]? = some (.devWrite h' e') →
      (identAlive (fun j => evs[j]?) e'.loc h' e' w evs.length = true ↔
        ((List.range evs.length).all fun k => !(decide (w < k) && consumesEntryAt evs h' e' w k)) =
          true) := by
    intro h' e' w hw hev
    constructor
    · intro hal
      apply List.all_eq_true.mpr
      intro k hk
      rw [List.mem_range] at hk
      by_cases hwk : w < k
      · have h1 : identAlive (fun j => evs[j]?) e'.loc h' e' w (k + 1) = true :=
          identAlive_antitone (by omega) (by omega) hal
        simp only [consumesEntryAt, h1, Bool.not_true, Bool.and_false, Bool.not_false]
      · simp only [decide_eq_false hwk, Bool.false_and, Bool.not_false]
    · intro hall
      apply identAlive_of_all hev hw
      intro k hk1 hk2
      have hk3 := List.all_eq_true.mp hall k (List.mem_range.mpr hk2)
      simp only [decide_eq_true hk1, Bool.true_and] at hk3
      have hcc : consumesEntryAt evs h' e' w k = false := by
        cases hc1 : consumesEntryAt evs h' e' w k with
        | false => rfl
        | true => rw [hc1] at hk3; cases hk3
      unfold consumesEntryAt at hcc
      cases hb : identAlive (fun j => evs[j]?) e'.loc h' e' w (k + 1) with
      | false => rw [hb] at hcc; cases hcc
      | true => rfl
  have hrev : (queueOf (evs ++ [.drainDevTo hh ee vv])).reverse =
      (queueOf evs).reverse.eraseP (fun q : Cap × Event => decide (hh = toHandle q.1) && ee.same q.2) := by
    unfold queueOf
    rw [length_snoc, List.filterMap_reverse, List.filterMap_reverse, List.reverse_reverse,
      List.reverse_reverse, List.range_succ, List.filterMap_append]
    simp only [List.filterMap_cons, get_snoc_eq, List.filterMap_nil, List.append_nil]
    rw [← filterMap_eraseP_first _ _ _ List.nodup_range]
    apply filterMap_congr_of_mem
    intro w hw
    rw [List.mem_range] at hw
    rw [← List.range_succ]
    have hfindcases := find?_range_apply (fun x => ((match evs[x]? with
      | some (Ev.devWrite h' e') =>
          if e'.kind.writes &&
              ((List.range evs.length).all fun k =>
                !(decide (x < k) && consumesEntryAt evs h' e' x k)) then
            some (capOfHandle h', e') else none
      | _ => none).any (fun q : Cap × Event => decide (hh = toHandle q.1) && ee.same q.2))) evs.length
    rw [get_snoc_lt hw]
    cases hev : evs[w]? with
    | none =>
      dsimp only
      split <;> rfl
    | some y =>
      cases y with
      | devWrite h' e' =>
        have hall : ((List.range (evs.length + 1)).all fun k =>
              !(decide (w < k) && consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w k)) =
            (((List.range evs.length).all fun k =>
              !(decide (w < k) && consumesEntryAt evs h' e' w k)) &&
              !(decide (w < evs.length) &&
                consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w evs.length)) := by
          rw [all_range_succ']
          congr 1
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro htrue
            apply List.all_eq_true.mpr
            intro k hk
            rw [List.mem_range] at hk
            have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
            rwa [hce h' e' w k hw hk] at hk2
          · intro htrue
            apply List.all_eq_true.mpr
            intro k hk
            rw [List.mem_range] at hk
            have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
            rwa [← hce h' e' w k hw hk] at hk2
        have hid2 := identAlive_snoc_drainDevTo (hh := hh) (ee := ee) (v := vv) (l := e'.loc)
          (h' := h') (e' := e') (w := w) hw
        by_cases hpall : (e'.kind.writes &&
            ((List.range evs.length).all fun k =>
              !(decide (w < k) && consumesEntryAt evs h' e' w k))) = true
        · rw [Bool.and_eq_true] at hpall
          have hal : identAlive (fun j => evs[j]?) e'.loc h' e' w evs.length = true :=
            (halive_iff h' e' w hw hev).mpr hpall.2
          by_cases hnm : (decide (hh = h') && ee.same e') = true
          · have hnmC := hnm
            rw [Bool.and_eq_true] at hnmC
            obtain (⟨hfindnone, hfindnonef⟩ | ⟨x0, hx0len, hx0f, hx0min, hx0eq⟩) := hfindcases
            · have hfw := hfindnonef w hw
              simp only [hev] at hfw
              simp only [hpall.1, hpall.2, Bool.and_true, eq_self_iff_true, ite_true,
                Option.any_some, toHandle_capOfHandle, hnm, reduceCtorEq] at hfw
            · by_cases hwx0 : w = x0
              · subst hwx0
                have hold0 : (identState (fun j => evs[j]?) e'.loc h' e' w evs.length).1 = 0 := by
                  rw [identState_fst_eq]
                  have hnil : (List.range evs.length).filter
                      (presentOlder (fun j => evs[j]?) e'.loc h' e' w evs.length) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro y hy hpy
                    rw [List.mem_range] at hy
                    unfold presentOlder at hpy
                    rw [Bool.and_eq_true, Bool.and_eq_true] at hpy
                    have hyw : y < w := by
                      by_contra hc
                      rw [decide_eq_false hc] at hpy
                      cases hpy.1.1
                    cases hyEv : evs[y]? with
                    | none =>
                      simp only [hyEv] at hpy
                      simp only [false_and, and_false, reduceCtorEq] at hpy
                    | some yv =>
                      cases yv with
                      | devWrite h'' e'' =>
                        simp only [hyEv] at hpy
                        have hid : (decide (h'' = h') && e''.same e') = true := hpy.1.2
                        have hheq : h'' = h' := by
                          rw [Bool.and_eq_true] at hid
                          by_contra hc
                          rw [decide_eq_false hc] at hid
                          cases hid.1
                        have heeq : e'' = e' := by
                          rw [Bool.and_eq_true] at hid
                          exact event_same_eq hid.2
                        have hheq2 : h' = h'' := hheq.symm
                        subst hheq2
                        have heeq2 : e' = e'' := heeq.symm
                        subst heeq2
                        have hallY : ((List.range evs.length).all fun k =>
                              !(decide (y < k) && consumesEntryAt evs h' e' y k)) = true :=
                          (halive_iff h' e' y hy hyEv).mp hpy.2
                        have hfw := hx0min y hyw
                        simp only [hyEv] at hfw
                        simp only [hpall.1, hallY, Bool.and_true, eq_self_iff_true, ite_true,
                          Option.any_some, toHandle_capOfHandle, hnm, reduceCtorEq] at hfw
                      | _ =>
                        simp only [hyEv] at hpy
                        simp only [false_and, and_false, reduceCtorEq] at hpy
                  rw [hnil]; rfl
                have hidsnoc : identAlive (fun j => (evs ++ [.drainDevTo hh ee vv])[j]?)
                    e'.loc h' e' w (evs.length + 1) = false := by
                  rw [hid2]
                  simp only [hnm, hold0, ite_true, if_neg (show ¬0 < 0 by omega)]
                have hconsF : consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w
                    evs.length = true := by
                  unfold consumesEntryAt
                  rw [hidsnoc]
                  rfl
                have hsallF : ((List.range (evs.length + 1)).all fun k =>
                      !(decide (w < k) &&
                        consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w k)) = false := by
                  rw [hall, hconsF]
                  simp only [decide_eq_true hw, Bool.true_and, Bool.not_true, Bool.and_false]
                simp only [hev, hpall.1, hpall.2, hsallF, Bool.true_and, Bool.and_true,
                  ↓reduceIte]
                split
                · rename_i hcond
                  simp only [hpall.1, hsallF, Bool.true_and, Bool.false_eq_true,
                    reduceCtorEq] at hcond
                · split
                  · rfl
                  · rename_i hcond
                    exact absurd hx0eq hcond
              · have holdpos : 0 < (identState (fun j => evs[j]?) e'.loc h' e' w evs.length).1 := by
                  rw [identState_fst_eq]
                  have hmem : x0 ∈ (List.range evs.length).filter
                      (presentOlder (fun j => evs[j]?) e'.loc h' e' w evs.length) := by
                    rw [List.mem_filter]
                    refine ⟨List.mem_range.mpr hx0len, ?_⟩
                    have hx0w : x0 < w := by
                      rcases Nat.lt_trichotomy x0 w with hlt | heq | hgt
                      · exact hlt
                      · exact absurd heq.symm hwx0
                      · have hfw := hx0min w hgt
                        simp only [hev] at hfw
                        simp only [hpall.1, hpall.2, Bool.and_true, eq_self_iff_true, ite_true,
                          Option.any_some, toHandle_capOfHandle, hnm, reduceCtorEq] at hfw
                    cases hevx0 : evs[x0]? with
                    | none =>
                      simp only [hevx0] at hx0f
                      simp only [Option.any_none, reduceCtorEq] at hx0f
                    | some yv =>
                      cases yv with
                      | devWrite h'' e'' =>
                        have hge : (e''.kind.writes &&
                              ((List.range evs.length).all fun k =>
                                !(decide (x0 < k) && consumesEntryAt evs h'' e'' x0 k))) = true ∧
                            (decide (hh = h'') && ee.same e'') = true := by
                          by_cases hc : (e''.kind.writes &&
                                ((List.range evs.length).all fun k =>
                                  !(decide (x0 < k) && consumesEntryAt evs h'' e'' x0 k))) = true
                          · simp only [hevx0] at hx0f
                            simp only [hc, ite_true, Option.any_some,
                              toHandle_capOfHandle] at hx0f
                            exact ⟨hc, hx0f⟩
                          · have hcf : (e''.kind.writes &&
                                  ((List.range evs.length).all fun k =>
                                    !(decide (x0 < k) &&
                                      consumesEntryAt evs h'' e'' x0 k))) = false := by
                              rw [← Bool.not_eq_true]; exact hc
                            simp only [hevx0] at hx0f
                            simp only [hcf, Bool.false_eq_true, ite_false,
                              Option.any_none, reduceCtorEq] at hx0f
                        obtain ⟨hcw, hcp⟩ := hge
                        rw [Bool.and_eq_true] at hcw
                        rw [Bool.and_eq_true] at hcp
                        have hheq : h'' = h' := by
                          have h1 : hh = h'' := by
                            by_contra hc
                            rw [decide_eq_false hc] at hcp
                            cases hcp.1
                          have h2 : hh = h' := by
                            by_contra hc
                            rw [decide_eq_false hc] at hnmC
                            cases hnmC.1
                          exact h1.symm.trans h2
                        have heeq : e'' = e' := by
                          have h1 : ee = e'' := event_same_eq hcp.2
                          have h2 : ee = e' := event_same_eq hnmC.2
                          exact h1.symm.trans h2
                        have hheq2 : h' = h'' := hheq.symm
                        subst hheq2
                        have heeq2 : e' = e'' := heeq.symm
                        subst heeq2
                        have hdec : decide (h' = h') = true := decide_eq_true rfl
                        unfold presentOlder
                        rw [Bool.and_eq_true, Bool.and_eq_true]
                        refine ⟨⟨decide_eq_true hx0w, ?_⟩, ?_⟩
                        · have hdecTrue : decide True = true := rfl
                          simp only [hevx0, hdec, hdecTrue, event_same_self, Bool.true_and]
                        · exact (halive_iff h' e' x0 hx0len hevx0).mpr hcw.2
                      | _ =>
                        simp only [hevx0] at hx0f
                        simp only [Option.any_none, reduceCtorEq] at hx0f
                  have hposlen := List.length_pos_of_mem hmem
                  omega
                have hidsnoc : identAlive (fun j => (evs ++ [.drainDevTo hh ee vv])[j]?)
                    e'.loc h' e' w (evs.length + 1) = true := by
                  rw [hid2, hal]
                  simp only [hnm, ite_true, if_pos holdpos]
                have hconsF : consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w
                    evs.length = false := by
                  unfold consumesEntryAt
                  rw [hidsnoc]
                  rfl
                have hsallT : ((List.range (evs.length + 1)).all fun k =>
                      !(decide (w < k) &&
                        consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w k)) = true := by
                  rw [hall, hconsF]
                  simp only [hpall.2, decide_eq_true hw, Bool.true_and, Bool.not_false,
                    Bool.and_true]
                have hne2 : ¬(some x0 = some w) :=
                  fun h => hwx0 (Option.some.inj h).symm
                simp only [hev, hpall.1, hpall.2, hsallT, Bool.and_true, ↓reduceIte]
                split
                · rename_i hcond
                  have hcond2 : (List.range evs.length).find? (fun x => ((match evs[x]? with
      | some (Ev.devWrite h' e') =>
          if e'.kind.writes &&
              ((List.range evs.length).all fun k =>
                !(decide (x < k) && consumesEntryAt evs h' e' x k)) then
            some (capOfHandle h', e') else none
      | _ => none).any (fun q : Cap × Event => decide (hh = toHandle q.1) && ee.same q.2))) = some w :=
                    hcond
                  exact absurd (Option.some.inj (hcond2.symm.trans hx0eq)) hwx0
                · rfl
          · have hnf : (decide (hh = h') && ee.same e') = false := by
              rw [← Bool.not_eq_true]; exact hnm
            have hidsnoc : identAlive (fun j => (evs ++ [.drainDevTo hh ee vv])[j]?)
                e'.loc h' e' w (evs.length + 1) = true := by
              rw [hid2, hal]
              simp only [hnf, Bool.false_eq_true, ite_false]
            have hconsF : consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w
                evs.length = false := by
              unfold consumesEntryAt
              rw [hidsnoc]
              rfl
            have hsallT : ((List.range (evs.length + 1)).all fun k =>
                  !(decide (w < k) &&
                    consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w k)) = true := by
              rw [hall, hconsF]
              simp only [hpall.2, decide_eq_true hw, Bool.true_and, Bool.not_false, Bool.and_true]
            have hfindne : ¬(List.range evs.length).find? (fun x => ((match evs[x]? with
      | some (Ev.devWrite h' e') =>
          if e'.kind.writes &&
              ((List.range evs.length).all fun k =>
                !(decide (x < k) && consumesEntryAt evs h' e' x k)) then
            some (capOfHandle h', e') else none
      | _ => none).any (fun q : Cap × Event => decide (hh = toHandle q.1) && ee.same q.2))) = some w := by
              intro hc
              have h1 := List.find?_some hc
              simp only [hev] at h1
              simp only [hpall.1, hpall.2, Bool.and_true, eq_self_iff_true, ite_true,
                Option.any_some, toHandle_capOfHandle, hnf, reduceCtorEq] at h1
            simp only [hev, hpall.1, hpall.2, hsallT, Bool.and_true, ↓reduceIte]
            split
            · rename_i hcond
              exact absurd (show (List.range evs.length).find? (fun x => ((match evs[x]? with
      | some (Ev.devWrite h' e') =>
          if e'.kind.writes &&
              ((List.range evs.length).all fun k =>
                !(decide (x < k) && consumesEntryAt evs h' e' x k)) then
            some (capOfHandle h', e') else none
      | _ => none).any (fun q : Cap × Event => decide (hh = toHandle q.1) && ee.same q.2))) = some w from hcond)
                hfindne
            · rfl
        · have hge : (e'.kind.writes &&
              ((List.range evs.length).all fun k =>
                !(decide (w < k) && consumesEntryAt evs h' e' w k))) = false := by
            rw [← Bool.not_eq_true]; exact hpall
          have hgscond : (e'.kind.writes &&
              ((List.range (evs.length + 1)).all fun k =>
                !(decide (w < k) &&
                  consumesEntryAt (evs ++ [.drainDevTo hh ee vv]) h' e' w k))) = false := by
            rw [hall]
            simp only [← Bool.and_assoc, hge, Bool.false_and]
          have hfindne : ¬(List.range evs.length).find? (fun x => ((match evs[x]? with
      | some (Ev.devWrite h' e') =>
          if e'.kind.writes &&
              ((List.range evs.length).all fun k =>
                !(decide (x < k) && consumesEntryAt evs h' e' x k)) then
            some (capOfHandle h', e') else none
      | _ => none).any (fun q : Cap × Event => decide (hh = toHandle q.1) && ee.same q.2))) = some w := by
            intro hc
            have h1 := List.find?_some hc
            simp only [hev] at h1
            simp only [hge, Bool.false_eq_true, ite_false, Option.any_none,
              reduceCtorEq] at h1
          simp only [hev, hge, hgscond, Bool.and_false, ↓reduceIte]
          split
          · rename_i hcond
            simp only [hgscond, Bool.false_eq_true, reduceCtorEq] at hcond
          · split
            · rename_i hcond
              exact absurd (show (List.range evs.length).find? (fun x => ((match evs[x]? with
      | some (Ev.devWrite h' e') =>
          if e'.kind.writes &&
              ((List.range evs.length).all fun k =>
                !(decide (x < k) && consumesEntryAt evs h' e' x k)) then
            some (capOfHandle h', e') else none
      | _ => none).any (fun q : Cap × Event => decide (hh = toHandle q.1) && ee.same q.2))) = some w from hcond)
                hfindne
            · rfl
      | _ =>
        dsimp only
        split <;> rfl
  have hcone := congrArg List.reverse hrev
  rw [List.reverse_reverse] at hcone
  exact hcone
end Gabbro.Core.AB
