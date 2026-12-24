module
public import Core.Trusted.Proofs.AB.Runtime.Seen.SeenB2
public import Core.Trusted.Proofs.AB.Runtime.HoldsBase

/-
  What a read of the reading of a run of A names: an update of its word no earlier than any write before it that no
  crash lies after. From it follow B's order of the sequentially consistent accesses and the atomicity of
  read-modify-writes (here) and multi-copy atomicity (`Mca`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- In the reading, the bytes `p` of a word show at an access an update no earlier than any write of the word that
    touches them, lies before the access and has no crash after it. -/
theorem shown_newest {dom : Ctx → Domain} {run : Run} {j v l : Nat} {p : Bytes} {h : Handle} {e : Event}
    {a : Option Nat} {d : Nat}
    (hj : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.access h e a d))
    (hwr : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).WritesAt v l)
    (hm : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Meets v p) (hvj : v < j)
    (hnc : ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween v j) :
    ∃ w, visibleUpdate ((State.empty dom dR).after (run.take j)).durRegion
      (readRun (State.empty dom dR) [] (run.take j)) l p = some w ∧ v ≤ w := by
  obtain ⟨hjl, -⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  refine Classical.byContradiction fun hno => ?_
  have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hjl)
  have hvl : v < (readRun (State.empty dom dR) [] (run.take j)).length := by rw [hlen]; exact hvj
  have hpre := prefix_get (dR := dR) (dom' := dom) hjl
  have hP : (effIn ((State.empty dom dR).after (run.take j)).durRegion
      (readRun (State.empty dom dR) [] (run.take j)) l v &&
        survivesIn (readRun (State.empty dom dR) [] (run.take j)) l v) = false := by
    refine Eq.trans (Eq.symm ((congrArg (_ && ·) (hm.inEvents (hpre v hvl))).trans (Bool.and_true _))) ?_
    cases hrf : visibleUpdate ((State.empty dom dR).after (run.take j)).durRegion
        (readRun (State.empty dom dR) [] (run.take j)) l p with
    | none => exact lastWhere_none hrf v hvl
    | some w => exact (lastWhere_some hrf).2.2 v (Nat.lt_of_not_le fun hle => hno ⟨w, hrf, hle⟩) hvl
  rcases hwr with ⟨h', e', a', d', hv', hw', hl'⟩ | ⟨l', w, hh, ee, hv', hl'eq, hew, hww, hlw,
    hltw, hlatest, hnodrain, hnocrash⟩ | ⟨hh, ee, vv, w, hv', hl'eq, hew, hww, hlwt, hltw, hseg⟩ |
    ⟨l', vv, hv', hl'eq⟩
  · have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.access h' e' a' d') := by
      rw [← hpre v hvl]; exact hv'
    have hU : updatesIn (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
      simp only [updatesIn, hvpre]
      show (e'.kind.writes && decide (e'.loc = l)) = true
      rw [hw', decide_eq_true hl']
      rfl
    have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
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
        (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
      unfold effIn
      rw [hU, keepsIn_none_of (by rw [hvpre]; rfl)]
      rfl
    rw [hE, hS] at hP
    cases hP
  · have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.drainDev l') := by
      rw [← hpre v hvl]
      exact hv'
    have hD : drainedAt (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
      unfold drainedAt
      rw [hvpre]
      show (decide (l' = l) && (List.range v).any (fun w => match (readRun (State.empty dom dR) [] (run.take j))[w]?
          with
        | some (.devWrite h eo) =>
          eo.kind.writes && decide (eo.loc = l) &&
            ((List.range v).all fun w' =>
              match (readRun (State.empty dom dR) [] (run.take j))[w']? with
              | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = l) &&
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
      show (ee.kind.writes && decide (ee.loc = l) &&
        ((List.range v).all fun w' =>
          match (readRun (State.empty dom dR) [] (run.take j))[w']? with
          | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = l) &&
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
                · by_cases hlocEq : ee'.loc = l
                  · have hany : ((List.range v).any fun k => decide (w' < k) &&
                        consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh' ee' w' k) = true := by
                      apply List.any_eq_true.mpr
                      refine ⟨k, List.mem_range.mpr hk2, ?_⟩
                      rw [Bool.and_eq_true]
                      refine ⟨decide_eq_true hk1, ?_⟩
                      rcases hkEv with hkEv | hkEv | ⟨d, hkEv⟩ | ⟨v', hkEv, hkEvId⟩
                      · have hevK : (readRun (State.empty dom dR) [] (run.take j))[k]? =
                            some (Ev.drainDev l) := ((hpre k (hk2.trans hvl)).symm.trans hkEv)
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
                          rw [identState_congr (f := (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event)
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
          rw [identState_congr (f := (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event)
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
    have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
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
        (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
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
    have hD : drainedAt (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
      unfold drainedAt
      rw [hvpre]
      show (ee.kind.writes && decide (ee.loc = l) && (List.range v).any (fun w =>
        match (readRun (State.empty dom dR) [] (run.take j))[w]? with
        | some (.devWrite h' e') => decide (h' = hh) && e'.same ee && e'.kind.writes &&
            decide (e'.loc = l) &&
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
      show (decide (hh = hh) && ee.same ee && ee.kind.writes && decide (ee.loc = l) &&
        ((List.range v).all fun k =>
          !(decide (w < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh ee w k))) = true
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨⟨(by rfl), (by cases ee <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self])⟩, hww⟩, decide_eq_true hl'eq⟩, ?_⟩
      · have haliveU : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
            ee.loc hh ee w v = true := by
          have h1 := hseg.2
          unfold identAlive at h1 ⊢
          rw [identState_congr (f := (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event)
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
    have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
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
        (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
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
    have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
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
        (readRun (State.empty dom dR) [] (run.take j)) l v = true := by
      unfold effIn
      rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [hvpre]; rfl)⟩
      rw [Bool.or_eq_true]
      left
      unfold updatesIn
      rw [hvpre]
      show decide (l' = l) = true
      exact decide_eq_true hl'eq
    rw [hE, hS] at hP
    cases hP

/-- In the reading, a read or read-modify-write names an update of its word no earlier than any write of the word
    before it that no crash lies after. -/
theorem reading_newest {dom : Ctx → Domain} {run : Run} {j v : Nat} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hj : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.access
        h e a d))
    (hk : e.kind ≠ .write)
    (hwr : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).WritesAt v e.loc)
    (hm : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Meets v e.part) (hvj : v < j)
    (hnc : ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween v j) :
    ∃ w, e.rf = some w ∧ v ≤ w := by
  obtain ⟨_, hrf⟩ := access_rf (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  rw [hrf, if_neg hk]
  exact shown_newest hj hwr hm hvj hnc

/-- In the reading, an update a read names comes before the read, and an access it names writes the word. -/
theorem reading_rf_source {dom : Ctx → Domain} {run : Run} {j w : Nat} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hj : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.access h e a d))
    (hrf : e.rf = some w) :
    w < j ∧ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Meets w e.part ∧
      ∀ h' e' a' d', (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event w =
      some (.access h' e' a' d') →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).WritesAt w e.loc := by
  obtain ⟨hjl, hrf'⟩ := access_rf (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  rw [hrf] at hrf'
  split at hrf'
  · cases hrf'
  · rw [visibleUpdate_eq] at hrf'
    obtain ⟨hlt, hP, _⟩ := lastWhere_some hrf'.symm
    have hwj : w < j := by
      rw [readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hjl)] at hlt
      exact hlt
    refine ⟨hwj, fun h' e' a' d' hw => ?_, fun h' e' a' d' hw => Or.inl ⟨h', e', a', d', hw, ?_⟩⟩
    · have hm := (Bool.and_eq_true_iff.mp hP).2
      rw [← prefix_get (dR := dR) (dom' := dom) hjl w hlt,
        show (readRun (State.empty dom dR) [] run)[w]? = some (.access h' e' a' d') from hw] at hm
      exact hm
    have hwpre : (readRun (State.empty dom dR) [] (run.take j))[w]? = some (.access h' e' a' d') := by
      rw [← prefix_get (dR := dR) (dom' := dom) hjl w hlt]
      exact hw
    unfold effIn updatesIn drainedAt at hP
    rw [hwpre] at hP
    simp only [Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact hP.1.1.1

/-- In the reading, a read names the last write among the accesses `P` before it that no crash lies after, or a
    write outside `P` that does not happen before that one. -/
theorem reading_latest {dom : Ctx → Domain} {run : Run}
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j)
    {P : Nat → Prop}
    (hacc : ∀ i, P i → ∃ h e a d, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event i =
      some (.access h e a d))
    {j w v : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hj : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.access h e a d))
    (hk : e.kind ≠ .write) (hrf : e.rf = some w)
    (hv : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).LatestWriteIn P (fun i j => i <
        j) e.loc j v e.part) :
    w = v ∨ (¬ P w ∧ ¬ Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w v) := by
  obtain ⟨hPv, hwr, hmt, hvj, hnc, hmax⟩ := hv
  obtain ⟨w', hw', hle⟩ := reading_newest hj hk hwr hmt hvj hnc
  rw [hrf] at hw'
  cases hw'
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · exact Or.inl heq.symm
  · refine Or.inr ⟨fun hP => ?_, fun hb => absurd (hfwd w v hb) (Nat.lt_asymm hlt)⟩
    obtain ⟨hwj, hmw, hsrc⟩ := reading_rf_source hj hrf
    obtain ⟨h', e', a', d', hwev⟩ := hacc w hP
    obtain ⟨k, hkc, hk1, hk2⟩ := hmax w hP (hsrc h' e' a' d' hwev) hmw hlt hwj
    have hvs : ((readRun (State.empty dom dR) [] run)[v]?).isSome = true := by
      obtain ⟨_, _, _, _, hvev⟩ := hacc v hPv
      exact Option.isSome_of_eq_some hvev
    refine hnc ⟨k, hkc, ?_, hk2⟩
    rcases hkc with hkc | hkc
    · exact hb_to_crash (Nat.lt_trans hlt (hfwd w k hk1)) hvs hkc
    · exact hb_to_crashWarm (Nat.lt_trans hlt (hfwd w k hk1)) hvs hkc

/-- In the reading, the order of the events orders the sequentially consistent accesses. -/
theorem reading_scOrder {dom : Ctx → Domain} {run : Run}
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j) :
    ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧ (∀ i j k, S i j → S j k → S i k) ∧
      (∀ i j, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).IsSc i →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).IsSc j → i ≠ j → S i j ∨ S j i) ∧
      (∀ i j, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).IsSc i →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).IsSc j →
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → S i j) ∧
      (∀ j h e a d w v, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.access h e a d) →
        e.order = .sc → e.kind ≠ .write → e.rf = some w →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).LatestScWrite S e.loc j v e.part →
        w = v ∨ (¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).IsSc w ∧
          ¬ Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w v)) ∧
      ∀ j h e a d v, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.access h e a d) →
        e.order = .sc → e.kind ≠ .write → e.rf = none →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).IsSc v →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).WritesAt v e.loc →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Meets v e.part → S v j →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween v j := by
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j _ _ hne => Nat.lt_or_gt_of_ne hne, fun i j _ _ hb => hfwd i j hb, ?_, ?_⟩
  · intro j h e a d w v hj _ hk hrf hv
    exact reading_latest hfwd (fun i ⟨h, e, a, d, hi, _⟩ => ⟨h, e, a, d, hi⟩) hj hk hrf hv
  · intro j h e a d v hj _ hk hrf _ hwr hmt hvj
    refine Classical.byContradiction fun hnc => ?_
    obtain ⟨w, hw, _⟩ := reading_newest hj hk hwr hmt hvj hnc
    rw [hrf] at hw
    cases hw

/-- In the reading, read-modify-writes are atomic: the later of two of one location reads no update older than the
    earlier one, unless a crash lies between them. -/
theorem reading_rmwAtomic {dom : Ctx → Domain} {run : Run} :
    ∀ i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event i = some (.access h₁ e₁ a₁ d₁) →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.access h₂ e₂ a₂ d₂) →
      e₁.kind = .rmw → e₂.kind = .rmw → e₁.loc = e₂.loc → e₁.part.meets e₂.part = true →
        e₁.rf = e₂.rf → i = j ∨
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween i j ∨
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween j i := by
  have key : ∀ i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event i = some (.access h₁ e₁ a₁ d₁) →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.access h₂ e₂ a₂ d₂) →
      e₁.kind = .rmw → e₂.kind = .rmw → e₁.loc = e₂.loc → e₁.part.meets e₂.part = true →
        e₁.rf = e₂.rf → i < j →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween i j := by
    intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi hj hk₁ hk₂ hl hmt hrf hij
    refine Classical.byContradiction fun hnc => ?_
    obtain ⟨w, hw, hle⟩ := reading_newest hj (by rw [hk₂]; exact AccessKind.noConfusion)
      (Or.inl ⟨h₁, e₁, a₁, d₁, hi, by rw [hk₁]; rfl, hl⟩)
      (fun h e a d he => by cases hi.symm.trans he; exact hmt) hij hnc
    exact absurd (reading_rf_source hi (hrf.trans hw)).1 (Nat.not_lt_of_le hle)
  intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi hj hk₁ hk₂ hl hmt hrf
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact Or.inr (Or.inl (key i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi hj hk₁ hk₂ hl hmt hrf hij))
  · exact Or.inl hij
  · exact Or.inr (Or.inr (key j i h₂ e₂ a₂ d₂ h₁ e₁ a₁ d₁ hj hi hk₂ hk₁ hl.symm
      ((Bytes.meets_comm _ _).trans hmt) hrf.symm hij))

end Gabbro.Core.AB
