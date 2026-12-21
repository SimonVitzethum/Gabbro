module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremCache
public import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremUnd
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremA

/- The reading facts of the remaining step kinds and forced exits (`reading_faults` on), split out of
   `AB.Run.TheoremUnd` so the three files stay below the size guard; `TheoremBounds` and `TheoremUnd`
   are imported here, so every name of the former `Theorem` stands behind this module. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A write-back of the cache in the reading comes from hardware that may crash. -/
theorem reading_writeBack {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l, (readX dom dR run).event i = some (.writeBack l) → hw.crashes = true ∨ hw.stableHw = false := by
  intro i l hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | writeBack l' =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho
    · cases hT
  | _ => rw [hr] at he; cases he

/-- A device drain in the reading comes from incoherent DMA hardware and takes the newest queued
    device write at its word, as A's queue gate requires. -/
theorem reading_drainDev {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    ∀ i l, (readX dom dR run).event i = some (.drainDev l) → hw.dmaCoherent = false ∧
      ∃ w h e, newestDevWriteAt (readX dom dR run).event l w i h e := by
  intro i l hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at hR.origin hk
  have hms := allSteps_at hR.guar.memorySafe hk
  cases hr : run[i] with
  | drainDev l' =>
    rw [hr] at ho hms he
    simp only [readStep, Option.some.injEq, Ev.drainDev.injEq] at he
    obtain ⟨c, v0, E, hmem, hlocE, _⟩ := hms
    obtain ⟨w, h, e, hev, -, hwr, hloc2, -, hlt2, hmax2, hnd2, hnc2, hnreset2⟩ :=
      pending_find_reading hR i hk.le l' c v0 E hmem hlocE
    rw [he]
    refine ⟨?_, w, h, e, hev, hwr, hloc2, hlt2,
      fun w' h' e' hw1 hw2 hev2 hww => hmax2 w' h' e' hw1 hw2 hev2 hww, hnd2, hnc2, hnreset2.1,
      hnreset2.2⟩
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho.1
    · cases hT
  | _ => rw [hr] at he; cases he

/-- A device write in the reading comes from incoherent DMA hardware. -/
theorem reading_devWrite {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i h e, (readX dom dR run).event i = some (.devWrite h e) → hw.dmaCoherent = false := by
  intro i h e hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | devWrite c via ev =>
    rw [hr] at ho he
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho.2.1
    · cases hT
  | _ => rw [hr] at he; cases he

/-- A landed device drain in the reading comes from incoherent DMA hardware and takes a pending
    queued write, as A's queue gate requires, with the landed value whole or torn between the
    word's shown value and the queued write's value. -/
theorem reading_drainDevTo {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    ∀ i h e v, (readX dom dR run).event i = some (.drainDevTo h e v) →
      hw.dmaCoherent = false ∧
        (∃ w, pendingDevWriteAt (readX dom dR run).event e.loc w i h e) ∧
        e.kind.writes = true ∧ e.value < 2 ^ 64 ∧ v < 2 ^ 64 ∧
        (hw.persistAtomic8 = true → v = e.value) ∧
        (hw.persistAtomic8 = false → Execution.TornOf
          (fun a => (∃ u, visibleUpdate (readX dom dR run).durRegion ((readX dom dR run).upTo i) e.loc = some u ∧
            (readX dom dR run).UpdateValue u a) ∨
            (visibleUpdate (readX dom dR run).durRegion ((readX dom dR run).upTo i) e.loc = none ∧ a = 0) ∨
            a = e.value) v) := by
  intro i h e v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at hR.origin hk
  have hms := allSteps_at hR.guar.memorySafe hk
  cases hr : run[i] with
  | drainDevTo c via ev val =>
    rw [hr] at ho hms he
    simp only [readStep, Option.some.injEq, Ev.drainDevTo.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · obtain ⟨hdma, hmem, hkw, hval, hvlt, hpersist, htorn⟩ := ho
      obtain ⟨hvis, -, hsegall⟩ := vis_run dom run hR.guar.memorySafe
        (fun snap => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap)
        (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) i hk.le
      obtain ⟨w, hev, hw2, hclear⟩ := hsegall (c, via, e) hmem
      have hpre : ∀ k, k < i → (readX dom dR run).event k =
          (readRun (State.empty dom dR) [] (run.take i))[k]? :=
        fun k hkn => prefix_get hk k (by
          rw [readRun_take_length _ _ hk.le]; exact hkn)
      have hwlen : w < i := by
        have h1 := (List.getElem?_eq_some_iff.mp hev).1
        rwa [readRun_take_length _ _ hk.le] at h1
      have hwlt : w < i := by
        have h1 := (List.getElem?_eq_some_iff.mp hev).1
        rwa [readRun_take_length _ _ hk.le] at h1
      refine ⟨hdma, ⟨w, ?_, hw2, rfl, hwlt, ?_⟩, by simp only [hkw, AccessKind.writes], hval, hvlt, hpersist, ?_⟩
      · rw [hpre w hwlen]
        exact hev
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3, h4⟩ := hclear k hk1 (by rw [readRun_take_length _ _ hk.le]; exact hk2)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hkEv
          exact h1 (by rw [← hpre k hk2]; exact hkEv)
        · intro hkEv
          exact h2 (by rw [← hpre k hk2]; exact hkEv)
        · intro d hkEv
          exact h3 d (by rw [← hpre k hk2]; exact hkEv)
        · intro h' e' v' hkEv
          rcases h4 h' e' v' with hne | hnamed
          · exact absurd (by rw [← hpre k hk2]; exact hkEv) hne
          · exact hnamed
      · intro hp8
        intro j
        obtain ⟨a, haQ, hbyte⟩ := htorn hp8 j
        refine ⟨a, ?_, hbyte⟩
        have hword : ((State.empty dom dR).after (run.take i)).word e.loc =
            valueIn e.loc (readRun (State.empty dom dR) [] (run.take i))
              (visibleUpdate ((State.empty dom dR).after (run.take i)).durRegion
                (readRun (State.empty dom dR) [] (run.take i)) e.loc) :=
          hvis.word e.loc
        have hvuGate : visibleUpdate (readX dom dR run).durRegion ((readX dom dR run).upTo i) e.loc =
            visibleUpdate ((State.empty dom dR).after (run.take i)).durRegion
              (readRun (State.empty dom dR) [] (run.take i)) e.loc := by
          rw [upTo_readX dom run hk.le]
          congr 2
          exact (empty_after_durRegion dom dR (run.take i)
            (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap
              (List.mem_of_mem_take hmem))).symm
        rcases haQ with rfl | rfl
        · cases hvu : visibleUpdate ((State.empty dom dR).after (run.take i)).durRegion
              (readRun (State.empty dom dR) [] (run.take i)) e.loc with
          | none =>
            refine Or.inr (Or.inl ⟨?_, ?_⟩)
            · rw [hvuGate]
              exact hvu
            · simp only [hword, hvu, valueIn]
          | some u =>
            have hult : u < i := by
              have h1 := visibleUpdate_lt hvu
              rwa [readRun_take_length _ _ hk.le] at h1
            have hlw : lastWhere (readRun (State.empty dom dR) [] (run.take i)).length
                (fun u => effIn ((State.empty dom dR).after (run.take i)).durRegion
                  (readRun (State.empty dom dR) [] (run.take i)) e.loc u &&
                  survivesIn (readRun (State.empty dom dR) [] (run.take i)) e.loc u) = some u := by
              rw [← visibleUpdate_eq]
              exact hvu
            have heff : effIn ((State.empty dom dR).after (run.take i)).durRegion
                (readRun (State.empty dom dR) [] (run.take i)) e.loc u = true :=
              (Bool.and_eq_true_iff.mp (lastWhere_some hlw).2.1).1
            have hevX : ∀ {y : Ev}, (readRun (State.empty dom dR) [] (run.take i))[u]? = some y →
                (readX dom dR run).event u = some y :=
              fun hy => (prefix_get hk u (by rw [readRun_take_length _ _ hk.le]; exact hult)).trans hy
            refine Or.inl ⟨u, by rw [hvuGate]; exact hvu, ?_⟩
            cases hevu : (readRun (State.empty dom dR) [] (run.take i))[u]? with
            | none =>
              exfalso
              have hle := List.getElem?_eq_none_iff.mp hevu
              rw [readRun_take_length _ _ hk.le] at hle
              omega
            | some y =>
              cases y with
              | access h' e' a' d' =>
                refine Or.inl ⟨h', e', a', d', hevX hevu, ?_⟩
                rw [hword, hvu]
                simp only [valueIn, hevu]
              | devWrite hh ee =>
                simp only [effIn, updatesIn, drainedAt, hevu, Bool.false_or, Bool.false_and, reduceCtorEq] at heff
              | drainDev l' =>
                have hstepu : (readRun (State.empty dom dR) [] run)[u]? = some (.drainDev l') :=
                  (prefix_get hk u (by rw [readRun_take_length _ _ hk.le]; exact hult)).trans hevu
                obtain ⟨hulen, hstep2⟩ := reading_at hstepu
                have hmsu := allSteps_at hR.guar.memorySafe hulen
                cases hru : run[u] with
                | drainDev l'' =>
                  simp only [hru] at hmsu hstep2
                  simp only [readStep] at hstep2
                  injection hstep2 with hl'
                  subst hl'
                  obtain ⟨c2, via2, ev2, hfind, hloc2, -⟩ := hmsu
                  obtain ⟨w2, hh, ee, hev2, -, hwr2, hloc3, -, hlt2, hmax2, hdrain2, hcrash2, hreset2, hnodTo2⟩ :=
                    pending_find_reading hR u (by omega) l' c2 via2 ev2 hfind hloc2
                  have hevP : (readRun (State.empty dom dR) [] (run.take i))[w2]? =
                      some (.devWrite hh ee) :=
                    (prefix_get hk w2 (by
                      rw [readRun_take_length _ _ hk.le]; omega)).symm.trans hev2
                  have hlw2 : lastWhere u (fun k => match (readRun (State.empty dom dR) [] (run.take i))[k]? with
                      | some (.devWrite hh' e') => e'.kind.writes && decide (e'.loc = l') &&
                          ((List.range u).all fun k' => !(decide (k < k') &&
                            consumesEntryAt (readRun (State.empty dom dR) [] (run.take i)) hh' e' k'))
                      | _ => false) = some w2 := by
                    apply lastWhere_of hlt2
                    · rw [hevP]
                      simp only [hwr2, decide_eq_true hloc3, Bool.and_true]
                      apply List.all_eq_true.mpr
                      intro j hj
                      rw [List.mem_range] at hj
                      by_cases hjw : w2 < j
                      · have hconsf : consumesEntryAt (readRun (State.empty dom dR) [] (run.take i)) hh ee j = false := by
                          unfold consumesEntryAt
                          cases hevkj : (readRun (State.empty dom dR) [] (run.take i))[j]? with
                          | none => rfl
                          | some x =>
                            cases x with
                            | drainDev l'' =>
                              by_cases hl'' : l'' = ee.loc
                              · subst hl''
                                rw [hloc3] at hevkj
                                exact absurd ((prefix_get hk j (by
                                  rw [readRun_take_length _ _ hk.le]; omega)).trans hevkj)
                                  (hdrain2 j hjw hj)
                              · simp only [hevkj, decide_eq_false hl'']
                            | crash =>
                              exact absurd ((prefix_get hk j (by
                                rw [readRun_take_length _ _ hk.le]; omega)).trans hevkj)
                                (hcrash2 j hjw hj)
                            | resetDev d =>
                              exact absurd ((prefix_get hk j (by
                                rw [readRun_take_length _ _ hk.le]; omega)).trans hevkj)
                                (hreset2 j hjw hj d)
                            | drainDevTo h'' e'' v'' =>
                              rcases hnodTo2 j hjw hj h'' e'' v'' with hne | hnamed
                              · exact absurd ((prefix_get hk j (by
                                  rw [readRun_take_length _ _ hk.le]; omega)).trans hevkj) hne
                              · by_cases h1 : h'' = hh
                                · by_cases h2 : e'' = ee
                                  · exact (hnamed ⟨h1, h2⟩).elim
                                  · have hs : e''.same ee = false := by
                                      cases hs : e''.same ee with
                                      | false => rfl
                                      | true => exact absurd (Event.same_eq hs) h2
                                    simp only [hevkj, decide_eq_true h1, hs, Bool.true_and]
                                · simp only [hevkj, decide_eq_false h1, Bool.false_and]
                            | _ => rfl
                        rw [hconsf]
                        simp only [Bool.and_false, Bool.not_false]
                      · simp only [decide_eq_false hjw, Bool.false_and, Bool.not_false]
                    · intro v hv1 hv2
                      cases hevv : (readRun (State.empty dom dR) [] (run.take i))[v]? with
                      | none => simp only [hevv]
                      | some y =>
                        cases y with
                        | devWrite hh' e' =>
                          by_cases hw' : e'.kind.writes = true
                          · by_cases hl' : e'.loc = l'
                            · have hevV : (readX dom dR run).event v = some (.devWrite hh' e') :=
                                (prefix_get hk v (by rw [readRun_take_length _ _ hk.le]; omega)).trans hevv
                              rcases hmax2 v hh' e' hv1 hv2 hevV hw' with hh | ⟨k, hk1, hk2, hk3⟩
                              · exact absurd hl' hh
                              · simp only [hw', decide_eq_true hl', Bool.and_true, Bool.true_and]
                                cases hall : ((List.range u).all fun j => !(decide (v < j) &&
                                    consumesEntryAt (readRun (State.empty dom dR) [] (run.take i)) hh' e' j)) with
                                | false => rfl
                                | true =>
                                  have hterm := List.all_eq_true.mp hall k (List.mem_range.mpr hk2)
                                  unfold consumesEntryAt at hterm
                                  have hdT : (readRun (State.empty dom dR) [] (run.take i))[k]? =
                                      (readX dom dR run).event k :=
                                    (prefix_get hk k (by
                                      rw [readRun_take_length _ _ hk.le]; omega)).symm
                                  rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
                                  · rw [hdT, hd] at hterm; dsimp only at hterm; simp only [decide_eq_true hk1, decide_eq_true hl'.symm, Bool.and_true, Bool.not_true, reduceCtorEq] at hterm; try cases hterm
                                  · rw [hdT, hc] at hterm; dsimp only at hterm; simp only [decide_eq_true hk1, Bool.and_true, Bool.not_true, reduceCtorEq] at hterm
                                  · rw [hdT, hd] at hterm; dsimp only at hterm; simp only [decide_eq_true hk1, Bool.and_true, Bool.not_true, reduceCtorEq] at hterm
                                  · rw [hdT, hd] at hterm; dsimp only at hterm; simp only [decide_eq_true hk1, eq_self_iff_true, decide_true, Event.same_self, Bool.and_true, Bool.not_true, reduceCtorEq] at hterm
                            · simp only [decide_eq_false hl', Bool.and_false, Bool.false_and]
                          · simp only [hw', Bool.false_and]
                        | _ => simp only [hevv]
                  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l', w2, hh, ee, hevX hevu, ?_, ?_⟩)))))
                  · rw [hword, hvu]
                    have hv2 : valueIn e.loc (readRun (State.empty dom dR) [] (run.take i)) (some u) =
                        ((lastWhere u (fun k => match (readRun (State.empty dom dR) [] (run.take i))[k]? with
                          | some (.devWrite hh' e') => e'.kind.writes && decide (e'.loc = l') &&
                              ((List.range u).all fun k' => !(decide (k < k') &&
                                consumesEntryAt (readRun (State.empty dom dR) [] (run.take i)) hh' e' k'))
                          | _ => false)).bind
                        fun k => match (readRun (State.empty dom dR) [] (run.take i))[k]? with
                          | some (.devWrite _ e) => some e.value | _ => none).getD 0 := by
                      simp only [valueIn, hevu]; try rfl
                    rw [hv2, hlw2]
                    simp only [hevP, Option.bind_some, Option.getD_some]
                  · exact ⟨hev2, hwr2, hloc3, hlt2, hmax2, hdrain2, hcrash2, hreset2, hnodTo2⟩
                | _ =>
                  all_goals
                    rw [hru] at hstep2
                    simp only [readStep, reduceCtorEq] at hstep2
              | drainDevTo hh ee vv =>
                have hmsu := allSteps_at hR.guar.memorySafe (show u < run.length by omega)
                have hstepu : (readRun (State.empty dom dR) [] run)[u]? =
                    some (.drainDevTo hh ee vv) :=
                  (prefix_get hk u (by rw [readRun_take_length _ _ hk.le]; exact hult)).trans hevu
                obtain ⟨hulen, hstep2⟩ := reading_at hstepu
                cases hru : run[u] with
                | drainDevTo c2 via2 ev2 val2 =>
                  rw [hru] at hmsu hstep2
                  simp only [readStep] at hstep2
                  injection hstep2 with hh2 he2 hv2
                  subst he2
                  subst hv2
                  subst hh2
                  obtain ⟨hmem2, -⟩ := hmsu
                  obtain ⟨-, -, hsegallu⟩ := vis_run dom run hR.guar.memorySafe
                    (fun snap => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap)
                    (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) u (by omega)
                  obtain ⟨w2, hev2, hw22, hclear2⟩ := hsegallu (c2, via2, ee) hmem2
                  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle via2, ee, vv, w2, hevX hevu, ?_, ?_⟩))))))
                  · rw [hword, hvu]
                    simp only [valueIn, hevu]
                  have hw2lt : w2 < u := by
                    have h1 := (List.getElem?_eq_some_iff.mp hev2).1
                    rwa [readRun_take_length _ _ (k := u) (by omega)] at h1
                  refine ⟨?_, hw22, rfl, hw2lt, ?_⟩
                  · exact (prefix_get ((by omega) : u < run.length) w2 (by
                      rw [readRun_take_length _ _ (k := u) (by omega)]; exact hw2lt)).trans hev2
                  · intro k hk1 hk2
                    obtain ⟨h1, h2, h3, h4⟩ := hclear2 k hk1 (by
                      rw [readRun_take_length _ _ (k := u) (by omega)]; exact hk2)
                    have hpre2 : (readX dom dR run).event k =
                        (readRun (State.empty dom dR) [] (run.take u))[k]? :=
                      prefix_get ((by omega) : u < run.length) k (by
                        rw [readRun_take_length _ _ (k := u) (by omega)]; exact hk2)
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · intro hkEv
                      exact h1 (by rw [← hpre2]; exact hkEv)
                    · intro hkEv
                      exact h2 (by rw [← hpre2]; exact hkEv)
                    · intro d hkEv
                      exact h3 d (by rw [← hpre2]; exact hkEv)
                    · intro h' e' v' hkEv
                      rcases h4 h' e' v' with hne | hnamed
                      · exact absurd (by rw [← hpre2]; exact hkEv) hne
                      · exact hnamed
                | _ =>
                  rw [hru] at hstep2
                  simp only [readStep] at hstep2
                  cases hstep2
              | alloc c2 base size gen owner label kind purpose d ly shp =>
                refine Or.inr (Or.inl ⟨Or.inl ⟨c2, base, size, gen, owner, label, kind, purpose, d, ly, shp, hevX hevu⟩, ?_⟩)
                rw [hword, hvu]
                simp only [valueIn, hevu]
              | allocFresh c2 base size gen owner label kind purpose d ly shp content =>
                have hb : (base ≤ e.loc) ∧ (e.loc < base + size) := by
                  have hup2 : updatesIn (readRun (State.empty dom dR) [] (run.take i)) e.loc u = true := by
                    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp heff).1 with hup | hdrain
                    · exact hup
                    · exfalso; simp only [drainedAt, hevu, reduceCtorEq] at hdrain
                  simp only [updatesIn, hevu, setsIn, zeroesIn, faultsIn, undWritesIn,
                    Bool.or_false, Bool.false_or] at hup2
                  exact ⟨decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp hup2).1,
                    decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp hup2).2⟩
                refine Or.inr (Or.inr (Or.inl ⟨c2, base, size, gen, owner, label, kind, purpose, d, ly, shp, content,
                  e.loc, hevX hevu, hb.1, hb.2, ?_⟩))
                rw [hword, hvu]
                simp only [valueIn, hevu]
              | erase c2 h2 =>
                refine Or.inr (Or.inl ⟨Or.inr ⟨c2, h2, hevX hevu⟩, ?_⟩)
                rw [hword, hvu]
                simp only [valueIn, hevu]
              | fault l' v' =>
                have hl' : l' = e.loc := by
                  have hup2 : updatesIn (readRun (State.empty dom dR) [] (run.take i)) e.loc u = true := by
                    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp heff).1 with hup | hdrain
                    · exact hup
                    · exfalso; simp only [drainedAt, hevu, reduceCtorEq] at hdrain
                  simp only [updatesIn, hevu, setsIn, zeroesIn, faultsIn, undWritesIn,
                    Bool.or_false, Bool.false_or] at hup2
                  exact decide_eq_true_iff.mp hup2
                subst hl'
                refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.loc, ?_⟩))))
                show (readX dom dR run).event u = some (.fault e.loc _)
                rw [hevX hevu]
                rw [hword, hvu]
                simp only [valueIn, hevu]
              | resetDev d =>
                have hrz : resetZeroes (readRun (State.empty dom dR) [] (run.take i)) d e.loc u = true := by
                  have hup2 : updatesIn (readRun (State.empty dom dR) [] (run.take i)) e.loc u = true := by
                    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp heff).1 with hup | hdrain
                    · exact hup
                    · exfalso; simp only [drainedAt, hevu, reduceCtorEq] at hdrain
                  simp only [updatesIn, hevu, setsIn, zeroesIn, faultsIn, undWritesIn,
                    Bool.or_false, Bool.false_or] at hup2
                  exact hup2
                obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp hrz
                cases hlast : lastCreationAt (readRun (State.empty dom dR) [] (run.take i)) b u with
                | none => rw [hlast] at hb; cases hb
                | some p =>
                  obtain ⟨c3, size⟩ := p
                  rw [hlast] at hb
                  obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb
                  obtain ⟨a, hau, -, hcr, hno⟩ := lastCreationAt_spec hlast
                  have hb1' : b ≤ e.loc := List.mem_range.mp hbmem |> Nat.lt_succ_iff.mp
                  have hb2' : e.loc < b + size := decide_eq_true_iff.mp hb2
                  have hcd : c3 = d := decide_eq_true_iff.mp hb1
                  rcases hcr with ⟨gen, owner, label, kind, purpose, dur, ly, shp, hea⟩ |
                    ⟨gen, owner, label, kind, purpose, dur, ly, shp, content, hea⟩
                  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e.loc, ⟨d, a, c3, b, size, gen, owner, label, kind, purpose, hevX hevu, hcd, hb1', hb2', Or.inl ⟨dur, ly, shp, (prefix_get hk a (by
                        rw [readRun_take_length _ _ hk.le]; omega)).trans hea⟩, hau, fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' ha1 ha2 => ⟨fun hev => (hno a' ha1 ha2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1 ((prefix_get hk a' (by
                          rw [readRun_take_length _ _ hk.le]; omega)).symm.trans hev), fun content' hev => (hno a' ha1 ha2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2 content' ((prefix_get hk a' (by
                          rw [readRun_take_length _ _ hk.le]; omega)).symm.trans hev)⟩⟩, by rw [hword, hvu]; simp only [valueIn, hevu]⟩)))
                  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e.loc, ⟨d, a, c3, b, size, gen, owner, label, kind, purpose, hevX hevu, hcd, hb1', hb2', Or.inr ⟨dur, ly, shp, content, (prefix_get hk a (by
                        rw [readRun_take_length _ _ hk.le]; omega)).trans hea⟩, hau, fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' ha1 ha2 => ⟨fun hev => (hno a' ha1 ha2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1 ((prefix_get hk a' (by
                          rw [readRun_take_length _ _ hk.le]; omega)).symm.trans hev), fun content' hev => (hno a' ha1 ha2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2 content' ((prefix_get hk a' (by
                          rw [readRun_take_length _ _ hk.le]; omega)).symm.trans hev)⟩⟩, by rw [hword, hvu]; simp only [valueIn, hevu]⟩)))
              | undWrite l' v' =>
                exfalso
                have hstepu : (readRun (State.empty dom dR) [] run)[u]? = some (.undWrite l' v') :=
                  (prefix_get hk u (by rw [readRun_take_length _ _ hk.le]; exact hult)).trans hevu
                obtain ⟨hulen, hstep2⟩ := reading_at hstepu
                cases hru : run[u] with
                | undWrite l'' v'' =>
                  rw [hru] at hstep2
                  simp only [readStep] at hstep2
                  injection hstep2 with hl2 hv2
                  subst hl2
                  subst hv2
                  exact (not_mem_undWrite_of_memorySafe hR.guar.memorySafe l' v')
                    (List.mem_of_getElem? (by rw [List.getElem?_eq_getElem hulen, hru]))
                | _ =>
                  all_goals
                    rw [hru] at hstep2
                    simp only [readStep, reduceCtorEq] at hstep2
              | _ =>
                all_goals simp only [effIn, updatesIn, drainedAt, setsIn, zeroesIn, faultsIn, undWritesIn,
                  hevu, Bool.false_or, Bool.false_and, Bool.or_false, reduceCtorEq] at heff
        · exact Or.inr (Or.inr rfl)
    · cases hT
  | _ => rw [hr] at he; cases he

/-- The reading of a run of A is an execution of B, given that B finds every grant and share of the reading on
    a held handle of a live cell (`Agree.Temporal` proves both). -/
theorem revoked_apply (s : State) (r : Step) {p : Loc × Nat} (h : p ∈ s.revoked)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    p ∈ (Step.apply s r).revoked := by
  cases r with
  | restore snap => exact absurd rfl (hres snap)
  | revoke c via => exact List.mem_cons_of_mem _ h
  | _ => exact h

/-- A cell revoked before step `n` stays among the revoked cells. -/
theorem revoked_kept (s₀ : State) (run : Run) (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ r c cap shp, r < n → run[r]? = some (.revoke c cap shp) →
      (cap.loc, cap.gen) ∈ (s₀.after (run.take n)).revoked := by
  intro n
  induction n with
  | zero => intro _ r c cap hr; omega
  | succ n ih =>
    intro hn r c cap shp hr hrr
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl]
    rcases Nat.lt_or_ge r n with h | h
    · exact revoked_apply _ run[n] (ih (by omega) r c cap shp h hrr)
        (fun snap heq => hres snap (List.mem_of_getElem? (by
          rw [List.getElem?_eq_getElem (show n < run.length by omega), heq])))
    · have hrn : r = n := by omega
      subst hrn
      rw [List.getElem?_eq_getElem hnl] at hrr
      rw [Option.some.inj hrr]
      exact List.mem_cons_self ..

theorem revoked_mem_of_reading {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) {p r : Nat} {c : Ctx} {cap : Cap} {shp : Label}
    (hp : p ≤ run.length) (hrp : r < p) (hr : run[r] = .revoke c cap shp) :
    (cap.loc, cap.gen) ∈ ((State.empty dom dR).after (run.take p)).revoked :=
  revoked_kept _ _ hres p hp r c cap shp hrp
    (by rw [List.getElem?_eq_getElem (by omega), hr])

/-- A context forced out stays forced out until a crash. -/
theorem forced_stays (dom : Ctx → Domain) (run : Run) (c : Ctx) {a : Nat}
    (h : c ∈ ((State.empty dom dR).after (run.take a)).forced)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ d, a + d ≤ run.length → (∀ m, a ≤ m → m < a + d → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm) →
      c ∈ ((State.empty dom dR).after (run.take (a + d))).forced := by
  intro d
  induction d with
  | zero => exact fun _ _ => h
  | succ d ih =>
    intro hd hnc
    have hk : a + d < run.length := by omega
    have hp := ih (by omega) (fun m h1 h2 => hnc m h1 (by omega))
    rw [show a + (d + 1) = a + d + 1 by omega, after_succ _ run hk]
    have hnr : run[a + d]? ≠ some .crash ∧ run[a + d]? ≠ some .crashWarm := hnc (a + d) (by omega) (by omega)
    generalize hrgen : run[a + d] = r at hnr
    cases r with
    | preempt c₀ c' => exact List.mem_cons_of_mem _ hp
    | crash => exact absurd (by rw [List.getElem?_eq_getElem hk, hrgen]) hnr.1
    | crashWarm => exact absurd (by rw [List.getElem?_eq_getElem hk, hrgen]) hnr.2
    | restore snap =>
      exact (hres snap (List.mem_of_getElem? (by
        rw [List.getElem?_eq_getElem hk, hrgen]))).elim
    | _ => exact hp


/-- After a forced exit of a context of the program, the reading has nothing of that context before the next
    crash but answers: A forces it out by ending it, and an ended context does not act, and a context forced
    out has no tick, touch or transient run either. -/
theorem reading_preempted {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} (hc : decl.outside c = false) :
    ∀ j c₀ hs shp, (readX dom dR run).event j = some (.preempt c₀ c hs shp) →
      ∀ p ∈ evsFrom (readX dom dR run) c 0, j < p.1 →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨
        (∃ k, j < k ∧ k < p.1 ∧ ((readX dom dR run).event k = some .crash ∨
          (readX dom dR run).event k = some .crashWarm)) ∨
        (∃ c' d, p.2 = .clockJump c' d) ∨ p.2 = .resetDev c := by
  intro j c₀ hs shp hj p hp hjp
  have hdom := hR.wf.domain
  obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
  rcases mine_iff.mp hpm with hpc | hpcr
  rotate_left
  · rcases hpcr with hpcr | hpcr
    · exact Or.inr (Or.inl hpcr)
    · exact Or.inr (Or.inr (Or.inl hpcr))
  by_cases hcr : ∃ k, j < k ∧ k < p.1 ∧ ((readX dom dR run).event k = some .crash ∨
      (readX dom dR run).event k = some .crashWarm)
  · exact Or.inr (Or.inr (Or.inr (Or.inl hcr)))
  obtain ⟨hjl, hjs⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hrj : run[j] = .preempt c₀ c shp := by
    revert hjs
    generalize run[j] = r
    intro hjs
    cases r <;> cases hjs
    rfl
  have hin : ((State.empty dom dR).after (run.take (j + 1))).ended c = true := by
    rw [after_succ _ run hjl, hrj]
    show (upd _ c true) c = true
    unfold upd
    rw [if_pos rfl]
  have hinF : c ∈ ((State.empty dom dR).after (run.take (j + 1))).forced := by
    rw [after_succ _ run hjl, hrj]
    exact List.mem_cons_self ..
  obtain ⟨hpl, hep⟩ := reading_at hpe
  have hctx : run[p.1].ctx = c := by rw [reading_step_ctx hR hpl hep]; exact hpc.1
  have hstay : ((State.empty dom dR).after (run.take p.1)).ended c = true := by
    cases he : ((State.empty dom dR).after (run.take p.1)).ended c with
    | true => rfl
    | false =>
      obtain ⟨k, h1, h2, h3⟩ := crash_between_of_ended (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hin (p.1 - (j + 1)) (by omega)
        (by rw [show j + 1 + (p.1 - (j + 1)) = p.1 by omega]; exact he)
      rcases h3 with h3 | h3
      · exact (hcr ⟨k, by omega, by omega, Or.inl ((crash_reading (dR := dR) (dom := dom)).mp h3)⟩).elim
      · exact (hcr ⟨k, by omega, by omega, Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp h3)⟩).elim
  have hstayF : c ∈ ((State.empty dom dR).after (run.take p.1)).forced := by
    have := forced_stays dom run c hinF (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
      (p.1 - (j + 1)) (by omega) (fun m h1 h2 => ⟨fun hm => hcr ⟨m, by omega, by omega, Or.inl ((crash_reading (dR := dR) (dom := dom)).mp hm)⟩,
        fun hm => hcr ⟨m, by omega, by omega, Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp hm)⟩⟩)
    rw [show j + 1 + (p.1 - (j + 1)) = p.1 by omega] at this
    exact this
  have ho := allSteps_at hR.origin hpl
  rcases ho with ⟨c', _, hne, _, hc', _⟩ | ho | ⟨hTk, _, hTf, _⟩
  · rw [hctx] at hc'
    rw [← hc', hstay] at hne
    cases hne
  · cases hr : run[p.1] with
    | recv c'' m =>
      rw [hr] at hctx hep
      have hcc : c'' = c := hctx
      subst hcc
      exact Or.inl ⟨toMessage m, hep⟩
    | access o cap ev a dur =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | alloc o base size label kind purpose dur layout exec shp =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | allocFresh o base size label kind purpose dur layout exec shp content =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | grant o d cap a =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | share o d cap =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | crash =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | fault l v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | writeBack l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | preempt o c' =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | devWrite o via ev =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | drainDev l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | drainDevTo o via ev v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | flushDev o loc gen =>
      rw [hr] at ho hctx
      have h1 : decl.outside o = true := ho
      rw [show o = c from hctx, hc] at h1
      cases h1
    | resetDev d =>
      rw [hr] at ho hctx
      have hd : d = c := hctx
      subst hd
      rw [hr] at hep
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hep))))
    | crashWarm =>
      exact Or.inr (Or.inr (Or.inl (by rw [hr] at hep; exact hep)))
    | clockJump c' d =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', d, by rw [hr] at hep; exact hep⟩))))
    | undRead l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | undWrite l v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | undReg c' pc' rg v cap npc =>
      rw [hr] at ho
      exact (ho : False).elim
    | copyOut l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | physObs l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | undRegRead o r' v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | aliasPage virt phys size =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | physObsCF o pc nxt =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | restore snap =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | hwFlip k v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | fork snap =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | _ =>
      rw [hr] at ho
      exact (ho : False).elim
  · cases hr : run[p.1] with
    | tick c' d =>
      exfalso
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | touch c' cl w =>
      exfalso
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | spec c' pc n cl w =>
      exfalso
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | noise cl w =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | clockJump c' d =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', d, by rw [hr] at hep; exact hep⟩))))
    | _ =>
      rw [hr] at hTk
      cases hTk

/-- An undeclared register read in the reading: hardware without the row, and the value read
below `2 ^ 64` by the step's own bound. -/
theorem reading_undRegRead {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i c r v, (readX dom dR (emitted CEv.emit es)).event i = some (.undRegRead c r v) →
      hw.noUndeclaredAccess = false ∧ v < 2 ^ 64 := by
  intro i c r v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | undRegRead c' r' v' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb c r v rfl
  | _ => rw [hr] at he; cases he

/-- A host page aliasing in the reading: hardware without the residency row, with the
mapping's extent and bounds from the step itself. -/
theorem reading_aliasPage {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i virt phys size, (readX dom dR (emitted CEv.emit es)).event i = some (.aliasPage virt phys size) →
      hw.residentPrivate = false ∧ virt ≠ phys ∧ 0 < size ∧ virt + size ≤ 2 ^ 64 ∧
        phys + size ≤ 2 ^ 64 := by
  intro i virt phys size hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | aliasPage virt' phys' size' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb virt phys size rfl
  | _ => rw [hr] at he; cases he

/-- A physical control-flow trace in the reading: hardware without the row, and the next
address below `2 ^ 64` by the step's own bound. -/
theorem reading_physObsCF {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i c pc nxt, (readX dom dR (emitted CEv.emit es)).event i = some (.physObsCF c pc nxt) →
      hw.noPhysicalObservation = false ∧ nxt < 2 ^ 64 := by
  intro i c pc nxt hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | physObsCF c' pc' nxt' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb c pc nxt rfl
  | _ => rw [hr] at he; cases he

theorem reading_fork {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i, (readX dom dR (emitted CEv.emit es)).event i = some .fork → hw.noRestore = false := by
  intro i hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.2.2.2.2
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | fork snap =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb snap rfl
  | _ => rw [hr] at he; cases he

theorem reading_hwFlip {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i k v, (readX dom dR (emitted CEv.emit es)).event i = some (.hwFlip k v) →
      hw.stableHw = false := by
  intro i k v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | hwFlip k' v' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb k v rfl
  | _ => rw [hr] at he; cases he

end Gabbro.Core.AB
