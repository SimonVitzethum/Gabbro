module

public import Core.Trusted.Proofs.AB.Runtime.Holds
public import Core.Trusted.Proofs.AB.Runtime.McaBase

/-
  The reading of a run of A is multi-copy atomic: A is sequential, so the order of the reading orders every
  write, and a read returns the last surviving write before it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

theorem reading_mca {dom : Ctx → Domain} {run : Run} (outside : Ctx → Bool)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j → i < j) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).MultiCopyAtomic outside := by
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j _ _ hne => Nat.lt_or_gt_of_ne hne, fun i j _ _ hb => hfwd i j hb, ?_, ?_⟩
  rotate_left
  · intro j h e a d v hj _ hk hrf hvP hvW hvj
    obtain ⟨hjl, hrf'⟩ := access_rf (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    rw [if_neg hk, hrf] at hrf'
    have hnone := hrf'.symm
    rw [visibleUpdate_eq] at hnone
    have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hjl)
    have hvl : v < (readRun (State.empty dom dR) [] (run.take j)).length := by rw [hlen]; exact hvj
    have hP := lastWhere_none hnone v hvl
    have hpre := prefix_get (dR := dR) (dom' := dom) hjl
    rcases hvW with ⟨h', e', a', d', hv', hw', hl'⟩ | ⟨l', w, hh, ee, hv', hl'eq, hew, hww, hlw, hltw, hnewest, hnodrain, hnocrash⟩ |
      ⟨hh, ee, vv, w, hv', hl'eq, hew, hww, hlwt, hltw, hseg⟩ | ⟨l', vv, hv', hl'eq⟩
    · have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.access h' e' a' d') := by
        rw [← hpre v hvl]
        exact hv'
      have hU : updatesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        simp only [updatesIn, hvpre]
        show (e'.kind.writes && decide (e'.loc = e.loc)) = true
        rw [hw', decide_eq_true hl']
        rfl
      refine Classical.byContradiction fun hnc => ?_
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
      have haliveV : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?) ee.loc hh ee w v = true := by
        rw [hlw]
        unfold identAlive at hnocrash ⊢
        rw [identState_congr (f := fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
          (g := (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event) (fun j hj => (hpre j (by omega)).symm)]
        exact hnocrash.2.2
      have haliveKey : ∀ u, w < u → u ≤ v →
        identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?) ee.loc hh ee w u = true :=
        fun u hu1 hu2 => identAlive_antitone hu1 hu2 haliveV
      have hD : drainedAt (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        exact drainedAt_of_newest hvpre hl'eq (by rw [← hpre w (hltw.trans hvl)]; exact hew) hww hlw hltw
          (fun w' h' e' hlt hw'v hev hw2 => by
            rcases hnewest w' h' e' hlt hw'v
                (by
                  show (readRun (State.empty dom dR) [] run)[w']? = some (.devWrite h' e')
                  rw [hpre w' (hw'v.trans hvl)]
                  exact hev) hw2 with hlne | ⟨k, hk1, hk2, hkEv⟩
            · exact Or.inl hlne
            · refine Or.inr ⟨k, hk1, hk2, ?_⟩
              rcases hkEv with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
              · exact Or.inl ((hpre k (hk2.trans hvl)).symm.trans hd)
              · exact Or.inr (Or.inl ((hpre k (hk2.trans hvl)).symm.trans hc))
              · exact Or.inr (Or.inr (Or.inl ⟨d, (hpre k (hk2.trans hvl)).symm.trans hd⟩))
              · refine Or.inr (Or.inr (Or.inr ⟨v', (hpre k (hk2.trans hvl)).symm.trans hd.1, ?_⟩))
                unfold identAlive at hd ⊢
                rw [identState_congr (f := (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?))
                  (g := (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event) (fun j hj => (hpre j (by omega)).symm)]
                exact hd.2)
          (fun k hlt hkv hkev => hnodrain k hlt hkv
            (by
              show (readRun (State.empty dom dR) [] run)[k]? = some (.drainDev e.loc)
              rw [hpre k (hkv.trans hvl)]
              exact hkev))
          (fun k hlt hkv hkev => hnocrash.1 k hlt hkv
            (by
              show (readRun (State.empty dom dR) [] run)[k]? = some Ev.crash
              rw [hpre k (hkv.trans hvl)]
              exact hkev))
          (fun k hlt hkv => haliveKey (k + 1) (by omega) (by omega))
      refine Classical.byContradiction fun hnc => ?_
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
        have haliveTake : ∀ u, w < u → u ≤ v →
          identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?) ee.loc hh ee w u = true := by
          have haliveV : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?) ee.loc hh ee w v = true := by
            unfold identAlive at hseg ⊢
            rw [identState_congr (f := (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?))
              (g := (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event) (fun j hj => (hpre j (by omega)).symm)]
            exact hseg.2
          exact fun u hu1 hu2 => identAlive_antitone hu1 hu2 haliveV
        rw [hwev]
        show (decide (hh = hh) && ee.same ee && ee.kind.writes && decide (ee.loc = e.loc) &&
          ((List.range v).all fun k =>
            !(decide (w < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh ee w k))) = true
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨⟨(by rfl), (by cases ee <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self])⟩, hww⟩, decide_eq_true hl'eq⟩, ?_⟩
        apply List.all_eq_true.mpr
        intro k hk
        have hkv : k < v := List.mem_range.mp hk
        by_cases hkw : w < k
        · simp only [decide_eq_true hkw, Bool.true_and]
          have hconsf : consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh ee w k = false := by
            unfold consumesEntryAt
            simp only [haliveTake (k + 1) (by omega) (by omega), Bool.not_true]
          simp only [hconsf, Bool.not_false]
        · simp only [decide_eq_false hkw, Bool.false_and, Bool.not_false]
      refine Classical.byContradiction fun hnc => ?_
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
      have hU : updatesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        unfold updatesIn
        rw [hvpre]
        show decide (l' = e.loc) = true
        exact decide_eq_true hl'eq
      refine Classical.byContradiction fun hnc => ?_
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
        rw [hU, keepsIn_none_of (by rw [hvpre]; rfl)]
        rfl
      rw [hE, hS] at hP
      cases hP
  exact reading_mca_latest outside hfwd

end Gabbro.Core.AB