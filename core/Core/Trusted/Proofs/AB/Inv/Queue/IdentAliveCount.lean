module

public import Core.Trusted.Proofs.AB.Inv.Snoc
public import Core.Trusted.Proofs.AB.Inv.Queue.Snoc2

/-
  The first component of the identical-entry simulation state for the posting at `w` is the
  number of identical postings before `w` still present: a landed drain naming the entry
  removes the oldest present one, so present postings before `w` are exactly those the
  simulation keeps alive for their own indices.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Whether `x` is an identical posting before `w` that is still present after the events
    below `u`. -/
def presentOlder (event : Nat → Option Ev) (l : Nat) (h : Handle) (e : Event) (w u x : Nat) :
    Bool :=
  decide (x < w) && (match event x with
    | some (.devWrite h' e') => decide (h' = h) && e'.same e
    | _ => false) && identAlive event l h e x u

theorem exists_min_true {P : Nat → Bool} : ∀ {u : Nat}, (∃ x, x < u ∧ P x = true) →
    ∃ x0, x0 < u ∧ P x0 = true ∧ ∀ y, y < x0 → P y = false := by
  intro u
  induction u with
  | zero => rintro ⟨x, hx, -⟩; omega
  | succ u ih =>
    intro hex
    by_cases hlt : ∃ x, x < u ∧ P x = true
    · obtain ⟨x0, hx0, hP, hmin⟩ := ih hlt
      exact ⟨x0, by omega, hP, hmin⟩
    · obtain ⟨x, hx, hPx⟩ := hex
      have hxu : x = u := by
        by_contra hne
        exact hlt ⟨x, by omega, hPx⟩
      subst hxu
      refine ⟨x, by omega, hPx, ?_⟩
      intro y hy
      cases hPy : P y with
      | false => rfl
      | true => exact absurd ⟨y, hy, hPy⟩ hlt

theorem identState_fst_eq {event : Nat → Option Ev} {l : Nat} {h : Handle} {e : Event} :
    ∀ (u w : Nat), (identState event l h e w u).1 =
      ((List.range u).filter (presentOlder event l h e w u)).length := by
  intro u
  induction u with
  | zero => intro w; rfl
  | succ u ih =>
    intro w
    have hnext : ∀ x : Nat, identAlive event l h e x (u + 1) =
        (identStep event l h e x (identState event l h e x u) u).2 := by
      intro x
      unfold identAlive
      rw [identState_succ]
    rw [identState_succ, List.range_succ, List.filter_append, List.length_append]
    cases hev : event u with
    | none =>
      have hid : ∀ (x : Nat) (st : Nat × Bool), identStep event l h e x st u = st := by
        intro x st
        simp only [identStep, hev]
      rw [hid w (identState event l h e w u), ih w]
      have haliveeq : ∀ x : Nat, identAlive event l h e x (u + 1) =
          identAlive event l h e x u := by
        intro x
        rw [hnext x, hid x (identState event l h e x u)]
        rfl
      have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) =
          (List.range u).filter (presentOlder event l h e w u) := by
        apply List.filter_congr
        intro x _
        unfold presentOlder
        rw [haliveeq x]
      have hpu : presentOlder event l h e w (u + 1) u = false := by
        unfold presentOlder
        simp only [hev, Bool.and_false, Bool.false_and]
      have hT : ([u].filter (presentOlder event l h e w (u + 1))).length = 0 := by
        simp only [List.filter_cons, hpu, reduceCtorEq, ite_false, List.filter_nil,
          List.length_nil]
      rw [hF, hT, Nat.add_zero]
    | some y =>
      cases y with
      | devWrite h' e' =>
        by_cases hnm : (decide (h' = h) && e'.same e) = true
        · have hstepw : (identStep event l h e w (identState event l h e w u) u).1 =
              (identState event l h e w u).1 + (if u < w then 1 else 0) := by
            simp only [identStep, hev, hnm, eq_self_iff_true, ite_true]
          have haliveeq : ∀ x : Nat, x < u → identAlive event l h e x (u + 1) =
              identAlive event l h e x u := by
            intro x hx
            rw [hnext x]
            simp only [identStep, hev, hnm, eq_self_iff_true, ite_true,
              decide_eq_false (show ¬u = x by omega), Bool.or_false, identAlive]
          have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) =
              (List.range u).filter (presentOlder event l h e w u) := by
            apply List.filter_congr
            intro x hx
            rw [List.mem_range] at hx
            unfold presentOlder
            rw [haliveeq x hx]
          have hau : identAlive event l h e u (u + 1) = true := by
            have hdecTrue : decide True = true := rfl
            rw [hnext u]
            simp only [identStep, hev, hnm, eq_self_iff_true, ite_true, hdecTrue, Bool.or_true]
          have hpu : presentOlder event l h e w (u + 1) u = decide (u < w) := by
            unfold presentOlder
            simp only [hev, hnm, hau, Bool.and_true]
          have hT : ([u].filter (presentOlder event l h e w (u + 1))).length =
              (if u < w then 1 else 0) := by
            by_cases huw : u < w
            · simp only [List.filter_cons, hpu, decide_eq_true huw, eq_self_iff_true, ite_true,
                List.filter_nil, List.length_singleton, if_pos huw]
            · simp only [List.filter_cons, hpu, decide_eq_false huw, reduceCtorEq, ite_false,
                List.filter_nil, List.length_nil, if_neg huw]
          rw [hstepw, ih w, hF, hT]
        · have hnf : (decide (h' = h) && e'.same e) = false := by
            rw [← Bool.not_eq_true]; exact hnm
          have hid : ∀ (x : Nat) (st : Nat × Bool), identStep event l h e x st u = st := by
            intro x st
            simp only [identStep, hev, hnf, Bool.false_eq_true, ite_false]
          rw [hid w (identState event l h e w u), ih w]
          have haliveeq : ∀ x : Nat, identAlive event l h e x (u + 1) =
              identAlive event l h e x u := by
            intro x
            rw [hnext x, hid x (identState event l h e x u)]
            rfl
          have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) =
              (List.range u).filter (presentOlder event l h e w u) := by
            apply List.filter_congr
            intro x _
            unfold presentOlder
            rw [haliveeq x]
          have hpu : presentOlder event l h e w (u + 1) u = false := by
            unfold presentOlder
            simp only [hev, hnf, Bool.and_false, Bool.false_and]
          have hT : ([u].filter (presentOlder event l h e w (u + 1))).length = 0 := by
            simp only [List.filter_cons, hpu, reduceCtorEq, ite_false, List.filter_nil,
              List.length_nil]
          rw [hF, hT, Nat.add_zero]
      | drainDevTo h' e' v =>
        by_cases hnm : (decide (h' = h) && e'.same e) = true
        · have hnext' : ∀ x : Nat, identAlive event l h e x (u + 1) =
              if 0 < (identState event l h e x u).1 then identAlive event l h e x u else false := by
            intro x
            rw [hnext x]
            by_cases hc : 0 < (identState event l h e x u).1
            · simp only [identStep, hev, hnm, eq_self_iff_true, ite_true, if_pos hc, identAlive]
            · simp only [identStep, hev, hnm, eq_self_iff_true, ite_true, if_neg hc, identAlive]
          have hstepw : (identStep event l h e w (identState event l h e w u) u).1 =
              (if 0 < (identState event l h e w u).1 then
                (identState event l h e w u).1 - 1 else 0) := by
            by_cases hc : 0 < (identState event l h e w u).1
            · simp only [identStep, hev, hnm, eq_self_iff_true, ite_true, if_pos hc]
            · simp only [identStep, hev, hnm, eq_self_iff_true, ite_true, if_neg hc]
          have hpu : presentOlder event l h e w (u + 1) u = false := by
            unfold presentOlder
            simp only [hev, Bool.and_false, Bool.false_and]
          have hT : ([u].filter (presentOlder event l h e w (u + 1))).length = 0 := by
            simp only [List.filter_cons, hpu, reduceCtorEq, ite_false, List.filter_nil,
              List.length_nil]
          by_cases hN : ((List.range u).filter (presentOlder event l h e w u)).length = 0
          · have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx hpx
              unfold presentOlder at hpx
              rw [List.mem_range] at hx
              rw [Bool.and_eq_true] at hpx
              have hcomp := hpx
              have hal : identAlive event l h e x u = true := by
                have h1 := hnext' x
                rw [hcomp.2] at h1
                by_cases hc : 0 < (identState event l h e x u).1
                · rw [if_pos hc] at h1; exact h1.symm
                · rw [if_neg hc] at h1; cases h1
              have hmem : x ∈ (List.range u).filter (presentOlder event l h e w u) := by
                rw [List.mem_filter]
                refine ⟨List.mem_range.mpr hx, ?_⟩
                unfold presentOlder
                rw [Bool.and_eq_true]
                exact ⟨hcomp.1, hal⟩
              have hpos := List.length_pos_of_mem hmem
              omega
            have hFlen : ((List.range u).filter (presentOlder event l h e w (u + 1))).length =
                0 := by
              rw [hF]; rfl
            simp only [hstepw, ih w, hN, hFlen, hT, if_neg (show ¬0 < 0 by omega),
              Nat.add_zero]
          · have hpos : 0 < ((List.range u).filter (presentOlder event l h e w u)).length := by
              omega
            obtain ⟨x1, hx1mem⟩ := List.length_pos_iff_exists_mem.mp hpos
            rw [List.mem_filter] at hx1mem
            obtain ⟨x0, hx0u, hx0P, hx0min⟩ := exists_min_true
              ⟨x1, List.mem_range.mp hx1mem.1, hx1mem.2⟩
            unfold presentOlder at hx0P
            rw [Bool.and_eq_true, Bool.and_eq_true] at hx0P
            have hx0comp := hx0P
            have hx0dm := hx0comp.1
            have hx0w : x0 < w := by
              by_contra hc
              rw [decide_eq_false hc] at hx0dm
              cases hx0dm.1
            have hx0memF : x0 ∈ (List.range u).filter (presentOlder event l h e w u) := by
              rw [List.mem_filter]
              refine ⟨List.mem_range.mpr hx0u, ?_⟩
              unfold presentOlder
              rw [Bool.and_eq_true, Bool.and_eq_true]
              exact hx0P
            have hc_x0 : (identState event l h e x0 u).1 = 0 := by
              rw [ih x0]
              have hnil : (List.range u).filter (presentOlder event l h e x0 u) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy hpy
                unfold presentOlder at hpy
                rw [List.mem_range] at hy
                rw [Bool.and_eq_true, Bool.and_eq_true] at hpy
                have hcomp := hpy
                have hdm := hcomp.1
                have hyx0 : y < x0 := by
                  by_contra hc
                  rw [decide_eq_false hc] at hdm
                  cases hdm.1
                have hPw : presentOlder event l h e w u y = true := by
                  unfold presentOlder
                  rw [Bool.and_eq_true, Bool.and_eq_true]
                  exact ⟨⟨decide_eq_true (by omega), hdm.2⟩, hcomp.2⟩
                have hfalse := hx0min y hyx0
                rw [hfalse] at hPw
                cases hPw
              rw [hnil]; rfl
            have hbne : ∀ y : Nat, (y != x0) = true ↔ y ≠ x0 :=
              fun y => bne_iff_ne
            have hFchar : ∀ y ∈ List.range u,
                presentOlder event l h e w (u + 1) y =
                  ((y != x0) && presentOlder event l h e w u y) := by
              intro y hy
              rw [List.mem_range] at hy
              apply Bool.eq_iff_iff.mpr
              constructor
              · intro h'
                unfold presentOlder at h'
                rw [Bool.and_eq_true] at h'
                have hcomp := h'
                have halu : identAlive event l h e y u = true := by
                  have h1 := hnext' y
                  rw [hcomp.2] at h1
                  by_cases hc : 0 < (identState event l h e y u).1
                  · rw [if_pos hc] at h1; exact h1.symm
                  · rw [if_neg hc] at h1; cases h1
                have hyne : y ≠ x0 := by
                  intro hyx0
                  subst hyx0
                  have h1 := hnext' y
                  rw [hc_x0, if_neg (show ¬0 < 0 by omega)] at h1
                  rw [hcomp.2] at h1
                  cases h1
                rw [Bool.and_eq_true]
                refine ⟨(hbne y).mpr hyne, ?_⟩
                unfold presentOlder
                rw [Bool.and_eq_true]
                exact ⟨hcomp.1, halu⟩
              · intro h'
                rw [Bool.and_eq_true] at h'
                have hcomp := h'
                have hpred : presentOlder event l h e w u y = true := hcomp.2
                unfold presentOlder at hpred
                rw [Bool.and_eq_true, Bool.and_eq_true] at hpred
                have hcompu := hpred
                have hyne : y ≠ x0 := (hbne y).mp hcomp.1
                have hcpos : 0 < (identState event l h e y u).1 := by
                  by_contra hc
                  have hcy : (identState event l h e y u).1 = 0 := by omega
                  rcases Nat.lt_trichotomy y x0 with hlt | heq | hgt
                  · have hfalse := hx0min y hlt
                    have htrue2 : presentOlder event l h e w u y = true := by
                      unfold presentOlder
                      rw [Bool.and_eq_true, Bool.and_eq_true]
                      exact hcompu
                    rw [hfalse] at htrue2
                    cases htrue2
                  · exact hyne heq
                  · have hmem : x0 ∈ (List.range u).filter (presentOlder event l h e y u) := by
                      rw [List.mem_filter]
                      refine ⟨List.mem_range.mpr hx0u, ?_⟩
                      unfold presentOlder
                      rw [Bool.and_eq_true, Bool.and_eq_true]
                      exact ⟨⟨decide_eq_true hgt, hx0dm.2⟩, hx0comp.2⟩
                    have hpos' := List.length_pos_of_mem hmem
                    rw [ih y] at hcy
                    omega
                unfold presentOlder
                rw [hnext' y, if_pos hcpos, Bool.and_eq_true, Bool.and_eq_true]
                exact hcompu
            have hFlen : ((List.range u).filter (presentOlder event l h e w (u + 1))).length =
                ((List.range u).filter (presentOlder event l h e w u)).length - 1 := by
              rw [List.filter_congr hFchar,
                List.filter_congr (fun y _ => Bool.and_comm _ _), ← List.filter_filter,
                ← List.Nodup.erase_eq_filter List.nodup_range x0, ← List.erase_filter,
                List.length_erase_of_mem hx0memF]
            simp only [hstepw, ih w, hFlen, hT, if_pos hpos, Nat.add_zero]
        · have hnf : (decide (h' = h) && e'.same e) = false := by
            rw [← Bool.not_eq_true]; exact hnm
          have hid : ∀ (x : Nat) (st : Nat × Bool), identStep event l h e x st u = st := by
            intro x st
            simp only [identStep, hev, hnf, Bool.false_eq_true, ite_false]
          rw [hid w (identState event l h e w u), ih w]
          have haliveeq : ∀ x : Nat, identAlive event l h e x (u + 1) =
              identAlive event l h e x u := by
            intro x
            rw [hnext x, hid x (identState event l h e x u)]
            rfl
          have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) =
              (List.range u).filter (presentOlder event l h e w u) := by
            apply List.filter_congr
            intro x _
            unfold presentOlder
            rw [haliveeq x]
          have hpu : presentOlder event l h e w (u + 1) u = false := by
            unfold presentOlder
            simp only [hev, Bool.and_false, Bool.false_and]
          have hT : ([u].filter (presentOlder event l h e w (u + 1))).length = 0 := by
            simp only [List.filter_cons, hpu, reduceCtorEq, ite_false, List.filter_nil,
              List.length_nil]
          rw [hF, hT, Nat.add_zero]
      | drainDev l' =>
        by_cases hl : l' = l
        · have hstep0 : ∀ (x : Nat) (st : Nat × Bool),
              identStep event l h e x st u = (0, false) := by
            intro x st
            simp only [identStep, hev, hl, eq_self_iff_true, if_true]
          rw [hstep0 w (identState event l h e w u)]
          have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx hpx
            unfold presentOlder at hpx
            rw [Bool.and_eq_true] at hpx
            have hcomp := hpx
            have hal : identAlive event l h e x (u + 1) = false := by
              rw [hnext x, hstep0 x (identState event l h e x u)]
            rw [hal] at hcomp
            cases hcomp.2
          have hpu : presentOlder event l h e w (u + 1) u = false := by
            unfold presentOlder
            simp only [hev, Bool.and_false, Bool.false_and]
          have hT : ([u].filter (presentOlder event l h e w (u + 1))).length = 0 := by
            simp only [List.filter_cons, hpu, reduceCtorEq, ite_false, List.filter_nil,
              List.length_nil]
          rw [hF, hT]
          rfl
        · have hid : ∀ (x : Nat) (st : Nat × Bool), identStep event l h e x st u = st := by
            intro x st
            simp only [identStep, hev, if_neg hl]
          rw [hid w (identState event l h e w u), ih w]
          have haliveeq : ∀ x : Nat, identAlive event l h e x (u + 1) =
              identAlive event l h e x u := by
            intro x
            rw [hnext x, hid x (identState event l h e x u)]
            rfl
          have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) =
              (List.range u).filter (presentOlder event l h e w u) := by
            apply List.filter_congr
            intro x _
            unfold presentOlder
            rw [haliveeq x]
          have hpu : presentOlder event l h e w (u + 1) u = false := by
            unfold presentOlder
            simp only [hev, Bool.and_false, Bool.false_and]
          have hT : ([u].filter (presentOlder event l h e w (u + 1))).length = 0 := by
            simp only [List.filter_cons, hpu, reduceCtorEq, ite_false, List.filter_nil,
              List.length_nil]
          rw [hF, hT, Nat.add_zero]
      | crash =>
        have hstep0 : ∀ (x : Nat) (st : Nat × Bool),
            identStep event l h e x st u = (0, false) := by
          intro x st
          simp only [identStep, hev]
        rw [hstep0 w (identState event l h e w u)]
        have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hpx
          unfold presentOlder at hpx
          rw [Bool.and_eq_true] at hpx
          have hcomp := hpx
          have hal : identAlive event l h e x (u + 1) = false := by
            rw [hnext x, hstep0 x (identState event l h e x u)]
          rw [hal] at hcomp
          cases hcomp.2
        have hpu : presentOlder event l h e w (u + 1) u = false := by
          unfold presentOlder
          simp only [hev, Bool.and_false, Bool.false_and]
        have hT : ([u].filter (presentOlder event l h e w (u + 1))).length = 0 := by
          simp only [List.filter_cons, hpu, reduceCtorEq, ite_false, List.filter_nil,
            List.length_nil]
        rw [hF, hT]
        rfl
      | resetDev d =>
        have hstep0 : ∀ (x : Nat) (st : Nat × Bool),
            identStep event l h e x st u = (0, false) := by
          intro x st
          simp only [identStep, hev]
        rw [hstep0 w (identState event l h e w u)]
        have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hpx
          unfold presentOlder at hpx
          rw [Bool.and_eq_true] at hpx
          have hcomp := hpx
          have hal : identAlive event l h e x (u + 1) = false := by
            rw [hnext x, hstep0 x (identState event l h e x u)]
          rw [hal] at hcomp
          cases hcomp.2
        have hpu : presentOlder event l h e w (u + 1) u = false := by
          unfold presentOlder
          simp only [hev, Bool.and_false, Bool.false_and]
        have hT : ([u].filter (presentOlder event l h e w (u + 1))).length = 0 := by
          simp only [List.filter_cons, hpu, reduceCtorEq, ite_false, List.filter_nil,
            List.length_nil]
        rw [hF, hT]
        rfl
      | _ =>
        have hid : ∀ (x : Nat) (st : Nat × Bool), identStep event l h e x st u = st := by
          intro x st
          simp only [identStep, hev]
        rw [hid w (identState event l h e w u), ih w]
        have haliveeq : ∀ x : Nat, identAlive event l h e x (u + 1) =
            identAlive event l h e x u := by
          intro x
          rw [hnext x, hid x (identState event l h e x u)]
          rfl
        have hF : (List.range u).filter (presentOlder event l h e w (u + 1)) =
            (List.range u).filter (presentOlder event l h e w u) := by
          apply List.filter_congr
          intro x _
          unfold presentOlder
          rw [haliveeq x]
        have hpu : presentOlder event l h e w (u + 1) u = false := by
          unfold presentOlder
          simp only [hev, Bool.and_false, Bool.false_and]
        have hT : ([u].filter (presentOlder event l h e w (u + 1))).length = 0 := by
          simp only [List.filter_cons, hpu, reduceCtorEq, ite_false, List.filter_nil,
            List.length_nil]
        rw [hF, hT, Nat.add_zero]
theorem identAlive_iff_all {evs : List Ev} {h' : Handle} {e' : Event} {w : Nat}
    (hw : w < evs.length) (hev : evs[w]? = some (.devWrite h' e')) :
    identAlive (fun j => evs[j]?) e'.loc h' e' w evs.length = true ↔
      ((List.range evs.length).all fun k =>
        !(decide (w < k) && consumesEntryAt evs h' e' w k)) = true := by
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

end Gabbro.Core.AB
