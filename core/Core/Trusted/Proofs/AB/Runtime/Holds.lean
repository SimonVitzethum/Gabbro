module

public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Runtime.Fifo
public import Core.Trusted.Proofs.AB.Runtime.Waits

/-
  The runtime of B holds for the reading of a code run that keeps A's guarantees, crashes included: second
  part of the proof that A's runs are B's executions.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The happens-before order of the reading of a code run that keeps A's guarantees goes forward. -/
theorem reading_hb_forward {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) (hg : RunGuarantees decl (State.empty dom dR) run hw)
    (hcoh : hw.dmaCoherent = true) :
    ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j → i < j :=
  fun _ _ hb => hb_forward_of (ofList_po_forward _ dom)
    (reading_sw_forward (dR := dR) dom horig rfl hg.confinement hg.outsideCleared (hg.faithful hcoh)) hb

/-- The waits for one lock in the reading are ordered by their hand-over. -/
theorem reading_waitsOrdered (dom : Ctx → Domain) (run : Run) :
    ∀ i j c c' l, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event i = some (.lockWait c l) →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event j = some (.lockWait c' l) → i ≠ j →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j ∨
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) j i := by
  intro i j c c' l hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl (Hb.sw (Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, c', l, hi, hj⟩)))))))⟩)))
  · exact Or.inr (Hb.sw (Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c', c, l, hj, hi⟩)))))))⟩)))

/-- In the reading, no later waiter takes a lock first. -/
theorem reading_lockFifo {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) (hld : LockDiscipline (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j → i < j) :
    ∀ w₁ w₂ a₂ c₁ c₂ l r₂,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event w₁ = some (.lockWait c₁ l) →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event w₂ = some (.lockWait c₂ l) → c₁ ≠ c₂ →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) w₁ w₂ →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event a₂ = some (.lockAcquire c₂ l r₂) →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) w₂ a₂ →
      ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).CrashBetween w₁ a₂ →
      ∃ a₁ r₁, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event a₁ = some (.lockAcquire c₁ l r₁) ∧
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) w₁ a₁ ∧
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) a₁ a₂ := by
  intro w₁ w₂ a₂ c₁ c₂ l r₂ hw₁ hw₂ _ h12 ha₂ h2a hcb
  have i12 := hfwd _ _ h12
  have i2a := hfwd _ _ h2a
  obtain ⟨hk1, he1⟩ := reading_at (hw₁ : (readRun (State.empty dom dR) [] run)[w₁]? = _)
  obtain ⟨hk2, he2⟩ := reading_at (hw₂ : (readRun (State.empty dom dR) [] run)[w₂]? = _)
  obtain ⟨hka, hea⟩ := reading_at (ha₂ : (readRun (State.empty dom dR) [] run)[a₂]? = _)
  have rw₁ : run[w₁]? = some (.lockWait c₁ l) := by
    rw [List.getElem?_eq_getElem hk1, readStep_lockWait_inv he1.symm]
  have rw₂ : run[w₂]? = some (.lockWait c₂ l) := by
    rw [List.getElem?_eq_getElem hk2, readStep_lockWait_inv he2.symm]
  have ra₂ : run[a₂]? = some (.lockAcquire c₂ l r₂) := by
    rw [List.getElem?_eq_getElem hka, readStep_lockAcquire_inv hea.symm]
  have hnc : ∀ k, w₁ < k → k < a₂ → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm := by
    intro k h1 h2
    constructor
    · intro hk
      apply hcb
      have hX : (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
        rw [reading_at_step hk]
        rfl
      have hw₁' : (readRun (State.empty dom dR) [] run)[w₁]? = some (.lockWait c₁ l) := hw₁
      have ha₂' : (readRun (State.empty dom dR) [] run)[a₂]? = some (.lockAcquire c₂ l r₂) := ha₂
      exact ⟨k, Or.inl hX, hb_to_crash h1 (by rw [hw₁']; rfl) hX, hb_from_crash h2 hX (by rw [ha₂']; rfl)⟩
    · intro hk
      apply hcb
      have hX : (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
        rw [reading_at_step hk]
        rfl
      have hw₁' : (readRun (State.empty dom dR) [] run)[w₁]? = some (.lockWait c₁ l) := hw₁
      have ha₂' : (readRun (State.empty dom dR) [] run)[a₂]? = some (.lockAcquire c₂ l r₂) := ha₂
      exact ⟨k, Or.inr hX, hb_to_crashWarm h1 (by rw [hw₁']; rfl) hX,
        hb_from_crashWarm h2 hX (by rw [ha₂']; rfl)⟩
  obtain ⟨a₁, r₁, h1, h2, ha₁⟩ := fifo_run horig hres rw₁ rw₂ i12 ra₂ i2a hnc
  have hXa₁ : (readRun (State.empty dom dR) [] run)[a₁]? = some (.lockAcquire c₁ l r₁) := by
    rw [reading_at_step ha₁]
    rfl
  refine ⟨a₁, r₁, hXa₁, Hb.po ⟨h1, _, _, hw₁, hXa₁, rfl, rfl, rfl⟩, ?_⟩
  have hl1 : a₁ < run.length := by omega
  have hheld : (stAt dom dR run (a₁ + 1)).locks l = some (c₁, r₁) := by
    rw [stAt_succ hl1, get_of_some ha₁ hl1]
    exact apply_acquire_locks _ _ _ _
  have hfree : (stAt dom dR run a₂).locks l = none := by
    have hd := allSteps_at hld hka
    rw [get_of_some ra₂ hka] at hd
    exact hd.2.1
  have hex : ∃ k, a₁ < k ∧ k ≤ a₂ - 1 ∧ ∃ r, run[k]? = some r ∧ isLockOp l r = true := by
    apply Classical.byContradiction
    intro hno
    have hst := locks_stable (State.empty dom dR) run l (a₁ + 1) hres (a₂ - (a₁ + 1)) (by omega) (fun k hk h1' h2' => by
      cases hop : isLockOp l run[k]
      · rfl
      · exact absurd ⟨k, by omega, by omega, run[k], List.getElem?_eq_getElem hk, hop⟩ hno)
    rw [show a₁ + 1 + (a₂ - (a₁ + 1)) = a₂ by omega] at hst
    have h1' : (stAt dom dR run a₂).locks l = some (c₁, r₁) := hst.trans hheld
    rw [hfree] at h1'
    cases h1'
  obtain ⟨t, ht1, ht2, ⟨r, hr, hop⟩, hfirst⟩ := exists_first _ a₁ (a₂ - 1) hex
  have htl : t < run.length := by omega
  have hlocks : (stAt dom dR run t).locks l = some (c₁, r₁) := by
    have hst := locks_stable (State.empty dom dR) run l (a₁ + 1) hres (t - (a₁ + 1)) (by omega) (fun k hk h1' h2' => by
      cases hop' : isLockOp l run[k]
      · rfl
      · exact absurd ⟨run[k], List.getElem?_eq_getElem hk, hop'⟩ (hfirst k (by omega) (by omega)))
    rw [show a₁ + 1 + (t - (a₁ + 1)) = t by omega] at hst
    exact hst.trans hheld
  have hdt := allSteps_at hld htl
  rw [get_of_some hr htl] at hdt
  rcases isLockOp_true hop with ⟨c, rank, hra⟩ | ⟨c, hrr⟩ | hrc | hcrw
  · rw [hra] at hdt
    have hd2 : (stAt dom dR run t).locks l = none := hdt.2.1
    rw [hlocks] at hd2
    cases hd2
  · rw [hrr] at hdt hr
    obtain ⟨rr, hrr'⟩ := hdt
    have hrr2 : (stAt dom dR run t).locks l = some (c, rr) := hrr'
    rw [hlocks] at hrr2
    have hcc : c₁ = c := (Prod.mk.inj (Option.some.inj hrr2)).1
    subst hcc
    have hXt : (readRun (State.empty dom dR) [] run)[t]? = some (.lockRelease c₁ l) := by
      rw [reading_at_step hr]
      rfl
    exact Hb.trans (Hb.po ⟨ht1, _, _, hXa₁, hXt, rfl, rfl, rfl⟩)
      (release_before_acquire hld hres l dom (a₂ + 1) a₂ (Nat.lt_succ_self _) t c₁ c₂ r₂ (by omega) hr ra₂)
  · rw [hrc] at hr
    exact absurd hr (hnc t (by omega) (by omega)).1
  · rw [hcrw] at hr
    have hXt : (readRun (State.empty dom dR) [] run)[t]? = some (.crashWarm) := by
      rw [reading_at_step hr]
      rfl
    exact Hb.trans (hb_to_crashWarm ht1 (by simp only [hXa₁, Option.isSome_some]) hXt)
      (hb_from_crashWarm (by omega) hXt (by simp only [reading_at_step ra₂, Option.isSome_some]))

/-- In the reading, the order of the events orders the sequentially consistent accesses, and a sequentially
    consistent read names the latest surviving update of its word, which is no earlier than the latest
    sequentially consistent write that no crash lies after. -/
theorem reading_scOrder {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j → i < j) :
    ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧ (∀ i j k, S i j → S j k → S i k) ∧
      (∀ i j, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).IsSc i →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).IsSc j → i ≠ j → S i j ∨ S j i) ∧
      (∀ i j, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).IsSc i →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).IsSc j →
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j → S i j) ∧
      ∀ j h e a d w v, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event j = some (.access h e a d) →
        e.order = .sc → e.kind ≠ .write → e.rf = some w →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).LatestScWrite S e.loc j v →
        w = v ∨ ¬ Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) w v := by
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j _ _ hne => Nat.lt_or_gt_of_ne hne, fun i j _ _ hb => hfwd i j hb, ?_⟩
  intro j h e a d w v hj _ hk hrf hv
  obtain ⟨_, hwr, hvj, hnc, _⟩ := hv
  obtain ⟨hjl, hrf'⟩ := access_rf (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  rw [if_neg hk, hrf] at hrf'
  by_cases hwv : w = v
  · exact Or.inl hwv
  · right
    intro hb
    have hlt := hfwd w v hb
    have hvis := hrf'.symm
    rw [visibleUpdate_eq] at hvis
    obtain ⟨_, _, hmax⟩ := lastWhere_some hvis
    have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hjl)
    have hvj' : v < j := hvj
    have hvl : v < (readRun (State.empty dom dR) [] (run.take j)).length := by rw [hlen]; exact hvj'
    have hP := hmax v hlt hvl
    have hpre := prefix_get (dR := dR) (dom' := dom) hjl
    rcases hwr with ⟨h', e', a', d', hv', hw', hl'⟩ | ⟨l', w, hh, ee, hv', hl'eq, hew, hww, hlw,
      hltw, hlatest, hnodrain, hnocrash⟩ | ⟨hh, ee, vv, w, hv', hl'eq, hew, hww, hlwt, hltw, hseg⟩ |
      ⟨l', vv, hv', hl'eq⟩
    · have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.access h' e' a' d') := by rw [← hpre v hvl]; exact hv'
      have hU : updatesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        simp only [updatesIn, hvpre]
        show (e'.kind.writes && decide (e'.loc = e.loc)) = true
        rw [hw', decide_eq_true hl']
        rfl
      have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        apply survivesIn_iff.mpr
        right
        intro k hk' hvk hck
        exfalso
        apply hnc
        have hkj : k < j := by rw [hlen] at hk'; exact hk'
        have hkc : (readRun (State.empty dom dR) [] run)[k]? = some .crash ∨
            (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
          rw [hpre k hk']
          cases hx : (readRun (State.empty dom dR) [] (run.take j))[k]? with
          | none => rw [hx] at hck; cases hck
          | some x =>
            rw [hx] at hck
            cases x with
            | crash => exact Or.inl rfl
            | crashWarm => exact Or.inr rfl
            | _ => cases hck
        have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.access h' e' a' d') := hv'
        have hj' : (readRun (State.empty dom dR) [] run)[j]? = some (.access h e a d) := hj
        refine ⟨k, hkc, ?_, ?_⟩
        · rcases hkc with hkc | hkc
          · exact hb_to_crash hvk (by rw [hv'']; rfl) hkc
          · exact hb_to_crashWarm hvk (by rw [hv'']; rfl) hkc
        · rcases hkc with hkc | hkc
          · exact hb_from_crash hkj hkc (by rw [hj']; rfl)
          · exact hb_from_crashWarm hkj hkc (by rw [hj']; rfl)
      have hE : effIn ((State.empty dom dR).after (run.take j)).durRegion
          (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        unfold effIn
        rw [hU, keepsIn_none_of (by rw [hvpre]; rfl)]
        rfl
      rw [hE, hS] at hP
      cases hP
    · have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.drainDev l') := by
        rw [← hpre v hvl]
        exact hv'
      have hD : drainedAt (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        unfold drainedAt
        rw [hvpre]
        show (decide (l' = e.loc) && (List.range v).any (fun w => match (readRun (State.empty dom dR) [] (run.take j))[w]? with
          | some (.devWrite h eo) =>
            eo.kind.writes && decide (eo.loc = e.loc) &&
              ((List.range v).all fun w' =>
                match (readRun (State.empty dom dR) [] (run.take j))[w']? with
                | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = e.loc))
                | _ => true) &&
              ((List.range v).all fun k =>
                !(decide (w < k) && consumesAt (readRun (State.empty dom dR) [] (run.take j)) e.loc k))
          | _ => false)) = true
        rw [hl'eq, decide_eq_true rfl, Bool.true_and]
        apply List.any_eq_true.mpr
        refine ⟨w, List.mem_range.mpr hltw, ?_⟩
        have hwev : (readRun (State.empty dom dR) [] (run.take j))[w]? = some (.devWrite hh ee) := by
          rw [← hpre w (hltw.trans hvl)]
          exact hew
        rw [hwev]
        show (ee.kind.writes && decide (ee.loc = e.loc) &&
          ((List.range v).all fun w' =>
            match (readRun (State.empty dom dR) [] (run.take j))[w']? with
            | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = e.loc))
            | _ => true) &&
          ((List.range v).all fun k =>
            !(decide (w < k) && consumesAt (readRun (State.empty dom dR) [] (run.take j)) e.loc k))) = true
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨hww, decide_eq_true hlw⟩, ?_⟩, ?_⟩
        · apply List.all_eq_true.mpr
          intro w' hw'
          rw [List.mem_range] at hw'
          cases hev' : (readRun (State.empty dom dR) [] (run.take j))[w']? with
          | none => rfl
          | some x =>
            cases x with
            | devWrite hh' ee' =>
              dsimp only
              by_cases hlt2 : w < w'
              · rw [decide_eq_true hlt2]
                by_cases hw'w : ee'.kind.writes = true
                · have hlne : ee'.loc ≠ e.loc := fun hloc =>
                    hlatest w' hh' ee' hlt2 hw'
                      ((hpre w' (hw'.trans hvl)).trans hev') hw'w hloc
                  rw [hw'w, decide_eq_false hlne]
                  rfl
                · cases hkw : ee'.kind.writes with
                  | false => rfl
                  | true => exact absurd hkw hw'w
              · simp only [decide_eq_false hlt2, Bool.false_and, Bool.not_false]
            | _ => rfl
        · apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          by_cases hkw : w < k
          · simp only [decide_eq_true hkw, Bool.true_and]
            unfold consumesAt
            cases hev' : (readRun (State.empty dom dR) [] (run.take j))[k]? with
            | none => rfl
            | some x =>
              cases x with
              | drainDev l'' =>
                dsimp only
                by_cases hl'' : l'' = e.loc
                · have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                      some (Ev.drainDev l'') := (hpre k (hk.trans hvl)).trans hev'
                  subst hl''
                  exact absurd heq2 (hnodrain k hkw hk)
                · simp only [decide_eq_false hl'', Bool.not_false]
              | crash =>
                have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                    some Ev.crash := (hpre k (hk.trans hvl)).trans hev'
                exact absurd heq2 (hnocrash.1 k hkw hk)
              | resetDev d'' =>
                have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                    some (Ev.resetDev d'') := (hpre k (hk.trans hvl)).trans hev'
                exact absurd heq2 (hnocrash.2.1 k hkw hk d'')
              | drainDevTo h' e' v' =>
                have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                    some (Ev.drainDevTo h' e' v') := (hpre k (hk.trans hvl)).trans hev'
                rcases hnocrash.2.2 k hkw hk h' e' v' with hh1 | hh1
                · exact absurd heq2 hh1
                · simp only [decide_eq_false hh1, Bool.not_false]
              | _ => rfl
          · simp only [decide_eq_false hkw, Bool.false_and, Bool.not_false]
      have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        apply survivesIn_iff.mpr
        right
        intro k hk' hvk hck
        exfalso
        apply hnc
        have hkj : k < j := by rw [hlen] at hk'; exact hk'
        have hkc : (readRun (State.empty dom dR) [] run)[k]? = some .crash ∨
            (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
          rw [hpre k hk']
          cases hx : (readRun (State.empty dom dR) [] (run.take j))[k]? with
          | none => rw [hx] at hck; cases hck
          | some x =>
            rw [hx] at hck
            cases x with
            | crash => exact Or.inl rfl
            | crashWarm => exact Or.inr rfl
            | _ => cases hck
        have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.drainDev l') := hv'
        have hj' : (readRun (State.empty dom dR) [] run)[j]? = some (.access h e a d) := hj
        refine ⟨k, hkc, ?_, ?_⟩
        · rcases hkc with hkc | hkc
          · exact hb_to_crash hvk (by rw [hv'']; rfl) hkc
          · exact hb_to_crashWarm hvk (by rw [hv'']; rfl) hkc
        · rcases hkc with hkc | hkc
          · exact hb_from_crash hkj hkc (by rw [hj']; rfl)
          · exact hb_from_crashWarm hkj hkc (by rw [hj']; rfl)
      have hE : effIn ((State.empty dom dR).after (run.take j)).durRegion
          (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        unfold effIn
        rw [Bool.and_eq_true]
        refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [hvpre]; rfl)⟩
        rw [Bool.or_eq_true]
        exact Or.inr hD
      rw [hE, hS] at hP
      cases hP
    · have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.drainDevTo hh ee vv) := by
        rw [← hpre v hvl]
        exact hv'
      have hD : drainedAt (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        unfold drainedAt
        rw [hvpre]
        show (ee.kind.writes && decide (ee.loc = e.loc) && (List.range v).any (fun w =>
          match (readRun (State.empty dom dR) [] (run.take j))[w]? with
          | some (.devWrite h' e') => decide (h' = hh) && e'.same ee && e'.kind.writes &&
              decide (e'.loc = e.loc) &&
              ((List.range v).all fun k =>
                !(decide (w < k) && consumesAt (readRun (State.empty dom dR) [] (run.take j)) e.loc k))
          | _ => false)) = true
        rw [hww, decide_eq_true hl'eq]
        simp only [Bool.and_true]
        apply List.any_eq_true.mpr
        refine ⟨w, List.mem_range.mpr hltw, ?_⟩
        have hwev : (readRun (State.empty dom dR) [] (run.take j))[w]? = some (.devWrite hh ee) := by
          rw [← hpre w (hltw.trans hvl)]
          exact hew
        rw [hwev]
        show (decide (hh = hh) && ee.same ee && ee.kind.writes && decide (ee.loc = e.loc) &&
          ((List.range v).all fun k =>
            !(decide (w < k) && consumesAt (readRun (State.empty dom dR) [] (run.take j)) e.loc k))) = true
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨⟨(by rfl), (by cases ee <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self])⟩, hww⟩, decide_eq_true hl'eq⟩, ?_⟩
        · apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          by_cases hkw : w < k
          · simp only [decide_eq_true hkw, Bool.true_and]
            unfold consumesAt
            cases hev' : (readRun (State.empty dom dR) [] (run.take j))[k]? with
            | none => rfl
            | some x =>
              cases x with
              | drainDev l'' =>
                dsimp only
                by_cases hl'' : l'' = e.loc
                · have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                      some (Ev.drainDev l'') := (hpre k (hk.trans hvl)).trans hev'
                  subst hl''
                  rw [← hl'eq] at heq2
                  exact absurd heq2 ((hseg k hkw hk).1)
                · simp only [decide_eq_false hl'', Bool.not_false]
              | crash =>
                have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                    some Ev.crash := (hpre k (hk.trans hvl)).trans hev'
                exact absurd heq2 ((hseg k hkw hk).2.1)
              | resetDev d'' =>
                have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                    some (Ev.resetDev d'') := (hpre k (hk.trans hvl)).trans hev'
                exact absurd heq2 ((hseg k hkw hk).2.2.1 d'')
              | drainDevTo h' e' v' =>
                have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                    some (Ev.drainDevTo h' e' v') := (hpre k (hk.trans hvl)).trans hev'
                have hloc2 : e'.loc ≠ ee.loc := (hseg k hkw hk).2.2.2 h' e' v' heq2
                simp only [decide_eq_false (show e'.loc ≠ e.loc from fun hh => hloc2 (hh.trans hl'eq.symm)), Bool.not_false]
              | _ => rfl
          · simp only [decide_eq_false hkw, Bool.false_and, Bool.not_false]
      have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        apply survivesIn_iff.mpr
        right
        intro k hk' hvk hck
        exfalso
        apply hnc
        have hkj : k < j := by rw [hlen] at hk'; exact hk'
        have hkc : (readRun (State.empty dom dR) [] run)[k]? = some .crash ∨
            (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
          rw [hpre k hk']
          cases hx : (readRun (State.empty dom dR) [] (run.take j))[k]? with
          | none => rw [hx] at hck; cases hck
          | some x =>
            rw [hx] at hck
            cases x with
            | crash => exact Or.inl rfl
            | crashWarm => exact Or.inr rfl
            | _ => cases hck
        have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.drainDevTo hh ee vv) := hv'
        have hj' : (readRun (State.empty dom dR) [] run)[j]? = some (.access h e a d) := hj
        refine ⟨k, hkc, ?_, ?_⟩
        · rcases hkc with hkc | hkc
          · exact hb_to_crash hvk (by rw [hv'']; rfl) hkc
          · exact hb_to_crashWarm hvk (by rw [hv'']; rfl) hkc
        · rcases hkc with hkc | hkc
          · exact hb_from_crash hkj hkc (by rw [hj']; rfl)
          · exact hb_from_crashWarm hkj hkc (by rw [hj']; rfl)
      have hE : effIn ((State.empty dom dR).after (run.take j)).durRegion
          (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        unfold effIn
        rw [Bool.and_eq_true]
        refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [hvpre]; rfl)⟩
        rw [Bool.or_eq_true]
        exact Or.inr hD
      rw [hE, hS] at hP
      cases hP
    · have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.undWrite l' vv) := by
        rw [← hpre v hvl]
        exact hv'
      have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        apply survivesIn_iff.mpr
        right
        intro k hk' hvk hck
        exfalso
        apply hnc
        have hkj : k < j := by rw [hlen] at hk'; exact hk'
        have hkc : (readRun (State.empty dom dR) [] run)[k]? = some .crash ∨
            (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
          rw [hpre k hk']
          cases hx : (readRun (State.empty dom dR) [] (run.take j))[k]? with
          | none => rw [hx] at hck; cases hck
          | some x =>
            rw [hx] at hck
            cases x with
            | crash => exact Or.inl rfl
            | crashWarm => exact Or.inr rfl
            | _ => cases hck
        have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.undWrite l' vv) := hv'
        have hj' : (readRun (State.empty dom dR) [] run)[j]? = some (.access h e a d) := hj
        refine ⟨k, hkc, ?_, ?_⟩
        · rcases hkc with hkc | hkc
          · exact hb_to_crash hvk (by rw [hv'']; rfl) hkc
          · exact hb_to_crashWarm hvk (by rw [hv'']; rfl) hkc
        · rcases hkc with hkc | hkc
          · exact hb_from_crash hkj hkc (by rw [hj']; rfl)
          · exact hb_from_crashWarm hkj hkc (by rw [hj']; rfl)
      have hE : effIn ((State.empty dom dR).after (run.take j)).durRegion
          (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        unfold effIn
        rw [Bool.and_eq_true]
        refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [hvpre]; rfl)⟩
        rw [Bool.or_eq_true]
        left
        unfold updatesIn
        rw [hvpre]
        show decide (l' = e.loc) = true
        exact decide_eq_true hl'eq
      rw [hE, hS] at hP
      cases hP
/-- The reading of a code run that keeps A's guarantees satisfies every runtime axiom of B. -/
theorem reading_runtime {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw))
    (hg : RunGuarantees decl (State.empty dom dR) run hw) (hcoh : hw.dmaCoherent = true) :
    Runtime (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) :=
  ⟨reading_disjoint dom hg.memorySafe (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic),
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ hne ha hb =>
      reading_freshGenG (dR := dR) (State.empty dom dR) run dom (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)
        a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ (fun _ => 0) (fun _ => 0) hne (Or.inl ha) (Or.inl hb),
    reading_readsFrom horig hg.memorySafe (reading_hb_forward horig hg hcoh)
      (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe)
      hcoh,
    reading_coherent hg.memorySafe (reading_hb_forward horig hg hcoh)
      (reading_freshGen (State.empty dom dR) run dom (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic))
      (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    reading_lockExclusive hg.lockDiscipline (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) dom,
    reading_fresh hg.memorySafe (reading_hb_forward horig hg hcoh)
      (reading_freshGen (State.empty dom dR) run dom (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    fun k i hk hi hne => by
      rcases hk with hk | hk
      · exact reading_crashTotal (readRun (State.empty dom dR) [] run) dom k i hk hi hne
      · rcases Nat.lt_or_gt_of_ne hne with hik | hik
        · exact Or.inl (hb_to_crashWarm hik (by exact isSome_of_lt hi) hk)
        · exact Or.inr (hb_from_crashWarm hik hk (by exact isSome_of_lt hi)),
    reading_waitsOrdered dom run,
    reading_lockFifo horig hg.lockDiscipline (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)
      (reading_hb_forward horig hg hcoh),
    reading_scOrder (decl := decl) (hw := hw) (reading_hb_forward horig hg hcoh),
    reading_joinEnded horig (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic),
    reading_waitBeforeAcquire horig (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)
      (reading_hb_forward horig hg hcoh),
    reading_waitOnce horig (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)
      (reading_hb_forward horig hg hcoh)⟩

end Gabbro.Core.AB
