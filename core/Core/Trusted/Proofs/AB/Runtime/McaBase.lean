module

public import Core.Trusted.Proofs.AB.Runtime.Holds

/-
  The reading of a run of A is multi-copy atomic: A is sequential, so the order of the reading orders every
  write, and a read returns the last surviving write before it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}


theorem drainedAt_of_newest {evs : List Ev} {l l' w u : Nat} {h : Handle} {e : Event}
    (hu : evs[u]? = some (.drainDev l')) (hl : l' = l)
    (hew : evs[w]? = some (.devWrite h e)) (hww : e.kind.writes = true) (hloc : e.loc = l)
    (hltw : w < u)
    (hnewest : ∀ w' h' e', w < w' → w' < u → evs[w']? = some (.devWrite h' e') →
      e'.kind.writes = true → e'.loc ≠ l ∨
        ∃ k, w' < k ∧ k < u ∧ (evs[k]? = some (.drainDev l) ∨ evs[k]? = some .crash ∨
          (∃ d, evs[k]? = some (.resetDev d)) ∨
          (∃ v, evs[k]? = some (.drainDevTo h' e' v))))
    (hnodrain : ∀ k, w < k → k < u → evs[k]? ≠ some (.drainDev l))
    (hnocrash : ∀ k, w < k → k < u → evs[k]? ≠ some .crash)
    (hnoreset : ∀ k, w < k → k < u → ∀ d, evs[k]? ≠ some (.resetDev d))
    (hnodrainTo : ∀ k, w < k → k < u → ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨
      ¬(h' = h ∧ e' = e)) :
    drainedAt evs l u = true := by
  unfold drainedAt
  simp only [hu, hl, decide_eq_true rfl, Bool.true_and]
  apply List.any_eq_true.mpr
  refine ⟨w, List.mem_range.mpr hltw, ?_⟩
  rw [hew]
  show (e.kind.writes && decide (e.loc = l) &&
      ((List.range u).all (fun w' => match evs[w']? with
        | some (.devWrite h2 e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = l) &&
            !((List.range u).any fun k => decide (w' < k) && consumesEntryAt evs h2 e' k))
        | _ => true)) &&
      ((List.range u).all (fun k => !(decide (w < k) && consumesEntryAt evs h e k)))) = true
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hww, decide_eq_true hloc⟩, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro w' hw'
    have hw'v : w' < u := List.mem_range.mp hw'
    cases hcase : evs[w']? with
    | none => rfl
    | some x' =>
      cases x' with
      | devWrite h' e' =>
        show (!(decide (w < w') && e'.kind.writes && decide (e'.loc = l) &&
            !((List.range u).any fun k => decide (w' < k) && consumesEntryAt evs h' e' k)) = true)
        by_cases hlt : w < w'
        · by_cases hw2 : e'.kind.writes = true
          · by_cases hl2 : e'.loc = l
            · rcases hnewest w' h' e' hlt hw'v hcase hw2 with hlne | ⟨k, hk1, hk2, hkEv⟩
              · exact absurd hl2 hlne
              · have hany : ((List.range u).any fun k => decide (w' < k) &&
                    consumesEntryAt evs h' e' k) = true := by
                  apply List.any_eq_true.mpr
                  refine ⟨k, List.mem_range.mpr hk2, ?_⟩
                  rw [Bool.and_eq_true]
                  refine ⟨decide_eq_true hk1, ?_⟩
                  rcases hkEv with hkEv | hkEv | ⟨d, hkEv⟩ | ⟨v', hkEv⟩
                  · unfold consumesEntryAt
                    rw [hkEv]
                    exact decide_eq_true hl2.symm
                  · unfold consumesEntryAt
                    rw [hkEv]
                  · unfold consumesEntryAt
                    rw [hkEv]
                  · unfold consumesEntryAt
                    rw [hkEv]
                    rw [Bool.and_eq_true]
                    exact ⟨decide_eq_true rfl, Event.same_self _⟩
                rw [decide_eq_true hlt, hw2, decide_eq_true hl2, hany, Bool.not_true,
                  Bool.and_false]
                rfl
            · rw [decide_eq_false hl2, Bool.and_false, Bool.false_and]
              rfl
          · have hf : e'.kind.writes = false := by
              cases hkw : e'.kind.writes with
              | false => rfl
              | true => exact absurd hkw hw2
            rw [hf, Bool.and_false, Bool.false_and]
            rfl
        · rw [decide_eq_false hlt, Bool.false_and, Bool.false_and]
          rfl
      | _ => rfl
  · apply List.all_eq_true.mpr
    intro k hk
    have hkv : k < u := List.mem_range.mp hk
    by_cases hlt : w < k
    · cases hcase : evs[k]? with
      | none => simp only [consumesEntryAt, hcase, Bool.and_false, Bool.not_false]
      | some x' =>
        cases x' with
        | drainDev l'' =>
          by_cases hl2 : l'' = e.loc
          · subst hl2
            rw [hloc] at hcase
            exact absurd hcase (hnodrain k hlt hkv)
          · simp only [consumesEntryAt, hcase, decide_eq_false hl2, Bool.and_false, Bool.not_false]
        | crash => exact absurd hcase (hnocrash k hlt hkv)
        | resetDev d'' => exact absurd hcase (hnoreset k hlt hkv d'')
        | drainDevTo h' e' v' =>
          rcases hnodrainTo k hlt hkv h' e' v' with hh1 | hh1
          · exact absurd hcase hh1
          · by_cases h1eq : h' = h
            · by_cases h2eq : e' = e
              · exact (hh1 ⟨h1eq, h2eq⟩).elim
              · have hs : e'.same e = false := by
                  cases hs : e'.same e with
                  | false => rfl
                  | true => exact absurd (Event.same_eq hs) h2eq
                simp only [consumesEntryAt, hcase, decide_eq_true h1eq, hs, Bool.true_and, Bool.and_false, Bool.not_false]
            · simp only [consumesEntryAt, hcase, decide_eq_false h1eq, Bool.false_and, Bool.and_false, Bool.not_false]
        | _ => simp only [consumesEntryAt, hcase, Bool.and_false, Bool.not_false]
    · simp only [decide_eq_false hlt, Bool.false_and, Bool.not_false]

theorem reading_mca_latest {dom : Ctx → Domain} {run : Run} (outside : Ctx → Bool)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j → i < j) :
    ∀ j h e a d w v, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event j =
        some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = some w →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).IsScOrOutside outside w →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).LatestWriteIn
        ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).IsScOrOutside outside)
        (fun i j => i < j) e.loc j v → w = v := by
  intro j h e a d w v hj _ hk hrf hwP hv
  obtain ⟨_, hwr, hvj, hnc, hmaxv⟩ := hv
  obtain ⟨hjl, hrf'⟩ := access_rf (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  rw [if_neg hk, hrf] at hrf'
  by_cases hwv : w = v
  · exact hwv
  · exfalso
    have hvis0 := hrf'.symm
    rw [visibleUpdate_eq] at hvis0
    obtain ⟨hwlt, hwupd, _⟩ := lastWhere_some hvis0
    have hlen0 := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hjl)
    have hwj : w < j := by rw [hlen0] at hwlt; exact hwlt
    rcases Nat.lt_or_gt_of_ne hwv with hlt | hvw
    · have hvis := hrf'.symm
      rw [visibleUpdate_eq] at hvis
      obtain ⟨_, _, hmax⟩ := lastWhere_some hvis
      have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hjl)
      have hvj' : v < j := hvj
      have hvl : v < (readRun (State.empty dom dR) [] (run.take j)).length := by rw [hlen]; exact hvj'
      have hP := hmax v hlt hvl
      have hpre := prefix_get (dR := dR) (dom' := dom) hjl
      rcases hwr with ⟨h', e', a', d', hv', hw', hl'⟩ | ⟨l', w, hh, ee, hv', hl'eq, hew, hww, hlw, hltw, hnewest, hnodrain, hnocrash⟩ |
        ⟨hh, ee, vv, w, hv', hl'eq, hew, hww, hlwt, hltw, hseg⟩ | ⟨l', vv, hv', hl'eq⟩
      · have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.access h' e' a' d') := by
          rw [← hpre v hvl]
          exact hv'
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
          exact drainedAt_of_newest hvpre hl'eq (by rw [← hpre w (hltw.trans hvl)]; exact hew) hww hlw hltw
            (fun w' h' e' hlt hw'v hev hw2 => by
              rcases hnewest w' h' e' hlt hw'v
                  (by
                    show (readRun (State.empty dom dR) [] run)[w']? = some (.devWrite h' e')
                    rw [hpre w' (hw'v.trans hvl)]
                    exact hev) hw2 with hlne | ⟨k, hk1, hk2, hkEv⟩
              · exact Or.inl hlne
              · refine Or.inr ⟨k, hk1, hk2, ?_⟩
                rcases hkEv with hkEv | hkEv | ⟨d, hkEv⟩ | ⟨v', hkEv⟩
                · exact Or.inl ((hpre k (hk2.trans hvl)).symm.trans hkEv)
                · exact Or.inr (Or.inl ((hpre k (hk2.trans hvl)).symm.trans hkEv))
                · exact Or.inr (Or.inr (Or.inl ⟨d, (hpre k (hk2.trans hvl)).symm.trans hkEv⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨v', (hpre k (hk2.trans hvl)).symm.trans hkEv⟩)))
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
            (fun k hlt hkv d hkev => hnocrash.2.1 k hlt hkv d
            (by
              show (readRun (State.empty dom dR) [] run)[k]? = some (.resetDev d)
              rw [hpre k (hkv.trans hvl)]
              exact hkev))
            (fun k hlt hkv h' e' v' => by
              rcases hnocrash.2.2 k hlt hkv h' e' v' with hh | hh
              · exact Or.inl (fun hev => hh ((hpre k (hkv.trans hvl)).trans hev))
              · exact Or.inr hh)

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
                  !(decide (w < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh ee k))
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
              !(decide (w < k) && consumesEntryAt (readRun (State.empty dom dR) [] (run.take j)) hh ee k))) = true
          simp only [Bool.and_eq_true]
          refine ⟨⟨⟨⟨(by rfl), (by cases ee <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self])⟩, hww⟩, decide_eq_true hl'eq⟩, ?_⟩
          apply List.all_eq_true.mpr
          intro k hk
          have hkv : k < v := List.mem_range.mp hk
          by_cases hkw : w < k
          · simp only [decide_eq_true hkw, Bool.true_and]
            unfold consumesEntryAt
            cases hev' : (readRun (State.empty dom dR) [] (run.take j))[k]? with
            | none => rfl
            | some x =>
              cases x with
              | drainDev l'' =>
                dsimp only
                by_cases hl'' : l'' = ee.loc
                · subst hl''
                  have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                      some (Ev.drainDev ee.loc) := (hpre k (hkv.trans hvl)).trans hev'
                  exact absurd heq2 ((hseg k hkw hkv).1)
                · simp only [decide_eq_false hl'', Bool.not_false]
              | crash =>
                have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                    some Ev.crash := (hpre k (hkv.trans hvl)).trans hev'
                exact absurd heq2 ((hseg k hkw hkv).2.1)
              | resetDev d'' =>
                have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                    some (Ev.resetDev d'') := (hpre k (hkv.trans hvl)).trans hev'
                exact absurd heq2 ((hseg k hkw hkv).2.2.1 d'')
              | drainDevTo h' e' v' =>
                have heq2 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k =
                    some (Ev.drainDevTo h' e' v') := (hpre k (hkv.trans hvl)).trans hev'
                have hh1 := (hseg k hkw hkv).2.2.2 h' e' v' heq2
                by_cases h1eq : h' = hh
                · by_cases h2eq : e' = ee
                  · exact (hh1 ⟨h1eq, h2eq⟩).elim
                  · have hs : e'.same ee = false := by
                      cases hs : e'.same ee with
                      | false => rfl
                      | true => exact absurd (Event.same_eq hs) h2eq
                    simp only [decide_eq_true h1eq, hs, Bool.true_and, Bool.not_false]
                · simp only [decide_eq_false h1eq, Bool.false_and, Bool.not_false]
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
        have hU : updatesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
          unfold updatesIn
          rw [hvpre]
          show decide (l' = e.loc) = true
          exact decide_eq_true hl'eq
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
    · have hwW : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).WritesAt w e.loc := by
        have hpre0 := prefix_get (dR := dR) (dom' := dom) hjl
        rcases hwP with ⟨h1, e1, a1, d1, he1, _⟩ | ⟨h1, e1, a1, d1, he1, hk1, _⟩
        · refine Or.inl ⟨h1, e1, a1, d1, he1, ?_⟩
          have hw' : (readRun (State.empty dom dR) [] (run.take j))[w]? = some (.access h1 e1 a1 d1) := by
            rw [← hpre0 w hwlt]
            exact he1
          unfold effIn at hwupd
          simp only [updatesIn, hw'] at hwupd
          simp only [updatesIn, Bool.and_eq_true, decide_eq_true_eq] at hwupd
          have h1 := hwupd.1
          rw [Bool.or_eq_true] at h1
          rcases h1 with hU | hD
          · have hU1 := hU
            rw [Bool.and_eq_true] at hU1
            exact ⟨hU1.1, decide_eq_true_iff.mp hU1.2⟩
          · unfold drainedAt at hD
            rw [hw'] at hD
            cases hD
        · refine Or.inl ⟨h1, e1, a1, d1, he1, ?_⟩
          have hw' : (readRun (State.empty dom dR) [] (run.take j))[w]? = some (.access h1 e1 a1 d1) := by
            rw [← hpre0 w hwlt]
            exact he1
          unfold effIn at hwupd
          simp only [updatesIn, hw'] at hwupd
          simp only [updatesIn, Bool.and_eq_true, decide_eq_true_eq] at hwupd
          have h1 := hwupd.1
          rw [Bool.or_eq_true] at h1
          rcases h1 with hU | hD
          · have hU1 := hU
            rw [Bool.and_eq_true] at hU1
            exact ⟨hU1.1, decide_eq_true_iff.mp hU1.2⟩
          · unfold drainedAt at hD
            rw [hw'] at hD
            cases hD
      obtain ⟨k, hkc, hwk, hkj⟩ := hmaxv w hwP hwW hvw hwj
      apply hnc
      have hvk : v < k := Nat.lt_trans hvw (hfwd w k hwk)
      have hvs : ((readRun (State.empty dom dR) [] run)[v]?).isSome = true := by
        rcases hwr with ⟨h', e', a', d', hv', -⟩ | ⟨l', w, hh, ee, hv', -, -, -, -, -⟩ |
          ⟨hh, ee, vv, w, hv', -⟩ | ⟨l', vv, hv', -⟩
        · have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.access h' e' a' d') := hv'
          rw [hv'']
          rfl
        · have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.drainDev l') := hv'
          rw [hv'']
          rfl
        · have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.drainDevTo hh ee vv) := hv'
          rw [hv'']
          rfl
        · have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.undWrite l' vv) := hv'
          rw [hv'']
          rfl
      refine ⟨k, hkc, ?_, hkj⟩
      rcases hkc with hkc | hkc
      · exact hb_to_crash hvk hvs hkc
      · exact hb_to_crashWarm hvk hvs hkc


end Gabbro.Core.AB
