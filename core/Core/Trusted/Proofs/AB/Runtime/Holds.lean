module

public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Runtime.Fifo
public import Core.Trusted.Proofs.AB.Runtime.Waits
public import Core.Trusted.Proofs.AB.Runtime.HoldsBase
public import Core.Trusted.Proofs.AB.Runtime.Seen.SeenB2

/-
  The runtime of B holds for the reading of a code run that keeps A's guarantees, crashes included: second
  part of the proof that A's runs are B's executions.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}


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
                | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = e.loc) &&
                    !((List.range v).any fun k => decide (w' < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) h e' w' k))
                | _ => true) &&
              ((List.range v).all fun k =>
                !(decide (w < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) h eo w k))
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
            | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = e.loc) &&
                !((List.range v).any fun k => decide (w' < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) h e' w' k))
            | _ => true) &&
          ((List.range v).all fun k =>
            !(decide (w < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh ee w k))) = true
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
                · rcases hlatest w' hh' ee' hlt2 hw'
                      ((hpre w' (hw'.trans hvl)).trans hev') hw'w with hlne | ⟨k, hk1, hk2, hkEv⟩
                  · rw [hw'w, decide_eq_false hlne]
                    rfl
                  · by_cases hlocEq : ee'.loc = e.loc
                    · have hany : ((List.range v).any fun k => decide (w' < k) &&
                          consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh' ee' w' k) = true := by
                        apply List.any_eq_true.mpr
                        refine ⟨k, List.mem_range.mpr hk2, ?_⟩
                        rw [Bool.and_eq_true]
                        refine ⟨decide_eq_true hk1, ?_⟩
                        rcases hkEv with hkEv | hkEv | ⟨d, hkEv⟩ | ⟨v', hkEv, hkEvId⟩
                        · have hevK : (readRun (State.empty dom dR) [] (run.take j))[k]? =
                              some (Ev.drainDev e.loc) := ((hpre k (hk2.trans hvl)).symm.trans hkEv)
                          unfold consumesEntryAt identAlive
                          rw [identState_succ]
                          simp only [identStep, hevK, ← hlocEq, eq_self_iff_true, ite_true,
                            Bool.not_false]
                        · have hevK : (readRun (State.empty dom dR) [] (run.take j))[k]? =
                              some Ev.crash := ((hpre k (hk2.trans hvl)).symm.trans hkEv)
                          unfold consumesEntryAt identAlive
                          rw [identState_succ]
                          simp only [identStep, hevK, Bool.not_false]
                        · have hevK : (readRun (State.empty dom dR) [] (run.take j))[k]? =
                              some (Ev.resetDev d) := ((hpre k (hk2.trans hvl)).symm.trans hkEv)
                          unfold consumesEntryAt identAlive
                          rw [identState_succ]
                          simp only [identStep, hevK, Bool.not_false]
                        · have hfalse : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
                              ee'.loc hh' ee' w' (k + 1) = false := by
                            have h1 := hkEvId
                            rw [← hlocEq] at h1
                            unfold identAlive at h1 ⊢
                            rw [identState_congr (f := (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event)
                              (g := fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
                              (fun j hj => hpre j (by omega))] at h1
                            exact h1
                          unfold consumesEntryAt
                          simp only [hfalse, Bool.not_false]
                      rw [hw'w, hany]
                      simp only [Bool.not_true, Bool.and_false, Bool.not_false]
                    · rw [hw'w, decide_eq_false hlocEq]
                      rfl
                · cases hkw : ee'.kind.writes with
                  | false => rfl
                  | true => exact absurd hkw hw'w
              · simp only [decide_eq_false hlt2, Bool.false_and, Bool.not_false]
            | _ => rfl
        · have haliveU : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
              ee.loc hh ee w v = true := by
            have h1 := hnocrash.2.2
            rw [← hlw] at h1
            unfold identAlive at h1 ⊢
            rw [identState_congr (f := (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event)
              (g := fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
              (fun j hj => hpre j (by omega))] at h1
            exact h1
          apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          by_cases hkw : w < k
          · have h1 : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
                ee.loc hh ee w (k + 1) = true :=
              identAlive_antitone (by omega) (by omega) haliveU
            simp only [decide_eq_true hkw, Bool.true_and]
            unfold consumesEntryAt
            rw [h1]
            rfl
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
                !(decide (w < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh ee w k))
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
            !(decide (w < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh ee w k))) = true
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨⟨(by rfl), (by cases ee <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self])⟩, hww⟩, decide_eq_true hl'eq⟩, ?_⟩
        · have haliveU : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
              ee.loc hh ee w v = true := by
            have h1 := hseg.2
            unfold identAlive at h1 ⊢
            rw [identState_congr (f := (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event)
              (g := fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
              (fun j hj => hpre j (by omega))] at h1
            exact h1
          apply List.all_eq_true.mpr
          intro k hk
          rw [List.mem_range] at hk
          by_cases hkw : w < k
          · have h1 : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
                ee.loc hh ee w (k + 1) = true :=
              identAlive_antitone (by omega) (by omega) haliveU
            simp only [decide_eq_true hkw, Bool.true_and]
            unfold consumesEntryAt
            rw [h1]
            rfl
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
