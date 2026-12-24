module
public import Core.Trusted.Proofs.AB.Runtime.Cover
public import Core.Trusted.Proofs.AB.Runtime.SeenA
/- The read axioms of B's runtime hold for the reading of a code run of A that keeps A's guarantees:
  a read names the latest update of its word that every crash since kept (`reading_readsFrom`). -/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref Gabbro.Core.Axiomatic
variable {dR : Option (Nat × Nat)} {ua : Nat → Nat} {R evs : List Ev} {dom : Ctx → Nat}
/-- Reads of the reading name an update of their word that does not happen after them and return its value. -/
theorem reading_readsFrom {decl : Decl} {hw : Hw} {dom' : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom' dR) run (Origin decl hw)) (hms : MemorySafe (State.empty dom' dR) run)
    (hft : Faithful (State.empty dom' dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)) i j → i < j)
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) (hcoh : hw.dmaCoherent = true) :
    ReadsFromReal (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)) := by
  intro j h e a d i hj hrf
  obtain ⟨hk, he⟩ := reading_at (hj : (readRun (State.empty dom' dR) [] run)[j]? = _)
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  have hpre := prefix_get (dR := dR) (dom' := dom') hk
  have hlen := readRun_take_length (State.empty dom' dR) run (Nat.le_of_lt hk)
  have hrf' : (if ev.kind = .write then none else visibleUpdate ((State.empty dom' dR).after (run.take j)).durRegion
      (readRun (State.empty dom' dR) [] (run.take j)) ev.loc ev.part) = some i := hrf
  split at hrf'
  · cases hrf'
  · next hkw =>
    rw [visibleUpdate_eq] at hrf'
    obtain ⟨hil, hP, _⟩ := lastWhere_some hrf'
    rw [Bool.and_eq_true, Bool.and_eq_true] at hP
    have hword := ((vis_run dom' run hms hft hres huw j (Nat.le_of_lt hk)).1.parts ev.loc ev.part).1
    rw [visibleUpdate_eq, hrf'] at hword
    obtain ⟨⟨hE, _⟩, hmt⟩ := hP
    rw [empty_after_durRegion _ _ _
      (fun snap h => hres snap (List.mem_of_mem_take h))] at hE
    unfold effIn at hE
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hE
    have hval : ev.kind = .read → ev.value =
        ev.part.keep (valueIn ev.loc (readRun (State.empty dom' dR) [] (run.take j)) (some i)) := by
      intro hrd
      have ho := allSteps_at horig hk
      rw [hr] at ho
      rw [read_value ho hrd hcoh, hword]
    have hnot : ¬ Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)) j i :=
      fun hb => by have := hfwd j i hb; rw [hlen] at hil; omega
    have hij : i < j := by have h := hil; rw [hlen] at h; exact h
    have hx := hpre i hil
    have hk2 := hE.2
    have h1 := hE.1
    clear hE
    rw [Bool.or_eq_true] at h1
    rcases h1 with hup2 | hdrain
    · cases hev : (readRun (State.empty dom' dR) [] (run.take j))[i]? with
      | none =>
        simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.false_eq_true] at hup2
      | some x =>
        rw [hev] at hx
        cases x with
        | access h' e' a' d' =>
          left
          simp only [updatesIn, hev] at hup2
          have hU : (e'.kind.writes && decide (e'.loc = ev.loc)) = true := hup2
          rw [Bool.and_eq_true, decide_eq_true_eq] at hU
          rw [hev] at hmt
          refine ⟨h', e', a', d', hx, hU.1, hU.2, hmt, hij, hnot, fun hrd => ?_⟩
          rw [hval hrd]
          simp only [valueIn, hev]
        | fault l' v =>
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.or_false] at hup2
          have hl : l' = ev.loc := decide_eq_true_iff.mp hup2
          subst hl
          refine Or.inr (Or.inr (Or.inl ⟨v, hx, hij, hnot, fun hrd => ?_⟩))
          rw [hval hrd]
          simp only [valueIn, hev]
        | devWrite _ _ =>
          simp only [updatesIn, hev] at hup2
          cases hup2
        | drainDev _ =>
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.false_eq_true] at hup2
        | drainDevTo _ _ _ =>
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.false_eq_true] at hup2
        | flushDev _ _ _ =>
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.false_eq_true] at hup2
        | allocFresh c b size gen o lb k p du ly shp content =>
          have h1 := hup2
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false] at h1
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, b, size, gen, o, lb, k, p, du, ly, shp, content, hx, h1.1, h1.2, hij, hnot, fun hrd => ?_⟩)))))
          rw [hval hrd]
          simp only [valueIn, hev]
        | resetDev d =>
          have hz : zeroesIn (readRun (State.empty dom' dR) [] (run.take j)) ev.loc i = true := by
            simp only [updatesIn, hev, setsIn, faultsIn, undWritesIn, Bool.or_false] at hup2
            exact hup2
          unfold zeroesIn at hz
          rw [hev] at hz
          obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp hz
          have hb1 : b ≤ ev.loc := by
            have hmem := List.mem_range.mp hbmem
            omega
          cases hlast : lastCreationAt (readRun (State.empty dom' dR) [] (run.take j)) b i with
          | none =>
            rw [hlast] at hb
            cases hb
          | some p =>
            obtain ⟨c', sz'⟩ := p
            have hb' : decide (c' = d) && decide (ev.loc < b + sz') = true := by
              rw [hlast] at hb
              exact hb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
            obtain ⟨a, hau, _, hcreation, hno⟩ := lastCreationAt_spec hlast
            rcases hcreation with ⟨g', o', l', k', p', d', y', q', hea⟩ |
              ⟨g', o', l', k', p', d', y', q', cv', hea⟩ <;>
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨d, a, c', b, sz', g', o', l', k', p', hx, hb'.1, hb1, hb'.2, ?_, hau, ?_⟩, hij, hnot, fun hrd => ?_⟩)))))
            · exact Or.inl ⟨d', y', q', (hpre a (by omega)).trans hea⟩
            · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
              exact ⟨fun hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1
                  ((hpre a' (by omega)).symm.trans hev'),
                fun content' hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2
                  content' ((hpre a' (by omega)).symm.trans hev')⟩
            · rw [hval hrd]
              simp only [valueIn, hev, Bytes.keep_zero]
            · exact Or.inr ⟨d', y', q', cv', (hpre a (by omega)).trans hea⟩
            · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
              exact ⟨fun hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1
                  ((hpre a' (by omega)).symm.trans hev'),
                fun content' hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2
                  content' ((hpre a' (by omega)).symm.trans hev')⟩
            · rw [hval hrd]
              simp only [valueIn, hev, Bytes.keep_zero]
        | undWrite l' v =>
          obtain ⟨hk, hread⟩ := reading_at hev
          have hmem : (run.take j)[i]'hk ∈ run := List.mem_of_mem_take (List.getElem_mem hk)
          cases hst : (run.take j)[i]'hk with
          | undWrite l'' v'' =>
            rw [hst] at hread hmem
            dsimp only [readStep] at hread
            injection hread with h1 h2
            subst h1
            subst h2
            exact (huw l' v hmem).elim
          | _ =>
            rw [hst] at hread
            cases hread
        | _ =>
          have h1 := hup2
          simp only [updatesIn, hev, setsIn, faultsIn, undWritesIn, Bool.or_false] at h1
          refine Or.inr (Or.inl ⟨zeroes_of_in hpre hil (fun c base size gen o lb k p du ly shp content hcon => by rw [hev] at hcon; cases hcon) (fun d hcon => by rw [hev] at hcon; cases hcon) (by exact h1) hk2, hij, hnot, fun hrd => ?_⟩)
          rw [hval hrd]
          simp only [valueIn, hev, Bytes.keep_zero]
    · cases hev : (readRun (State.empty dom' dR) [] (run.take j))[i]? with
      | none =>
        unfold drainedAt at hdrain
        rw [hev] at hdrain
        cases hdrain
      | some x =>
        rw [hev] at hx
        unfold drainedAt at hdrain
        rw [hev] at hdrain
        cases x with
        | drainDev l' =>
          change (decide (l' = ev.loc) && (List.range i).any (fun w =>
            match (readRun (State.empty dom' dR) [] (run.take j))[w]? with
            | some (.devWrite h' e') =>
              e'.kind.writes && decide (e'.loc = ev.loc) &&
                ((List.range i).all fun w' =>
                  match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                  | some (.devWrite h'' e'') => !(decide (w < w') && e''.kind.writes && decide (e''.loc = ev.loc) &&
                      !((List.range i).any fun k => decide (w' < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h'' e'' w' k))
                  | _ => true) &&
                ((List.range i).all fun k =>
                  !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h' e' w k))
            | _ => false)) = true at hdrain
          rw [Bool.and_eq_true, decide_eq_true_eq] at hdrain
          obtain ⟨rfl, hdiag⟩ := hdrain
          have hex : ∃ w, lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
              | some (.devWrite h e) =>
                e.kind.writes && decide (e.loc = ev.loc) &&
                  ((List.range i).all fun w' =>
                    match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                    | some (.devWrite h'' e'') => !(decide (k < w') && e''.kind.writes && decide (e''.loc = ev.loc) &&
                        !((List.range i).any fun k2 => decide (w' < k2) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h'' e'' w' k2))
                    | _ => true) &&
                  ((List.range i).all fun k2 =>
                    !(decide (k < k2) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h e k k2))
              | _ => false) =
              some w := by
            cases hlw : lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                | some (.devWrite h e) =>
                  e.kind.writes && decide (e.loc = ev.loc) &&
                    ((List.range i).all fun w' =>
                      match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                      | some (.devWrite h'' e'') => !(decide (k < w') && e''.kind.writes && decide (e''.loc = ev.loc) &&
                          !((List.range i).any fun k2 => decide (w' < k2) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h'' e'' w' k2))
                      | _ => true) &&
                    ((List.range i).all fun k2 =>
                      !(decide (k < k2) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h e k k2))
                | _ => false) with
            | none =>
              exfalso
              obtain ⟨w, hwmem, hpred⟩ := List.any_eq_true.mp hdiag
              have hlt : w < i := List.mem_range.mp hwmem
              have h2 := lastWhere_none hlw w hlt
              cases hw2 : (readRun (State.empty dom' dR) [] (run.take j))[w]? with
              | none => rw [hw2] at hpred; cases hpred
              | some e2 =>
                cases e2 with
                | devWrite hh ee =>
                  rw [hw2] at hpred h2
                  simp only [Bool.and_eq_true] at hpred
                  obtain ⟨⟨⟨hwrites, hlocl⟩, hall1⟩, hall2⟩ := hpred
                  simp only [hwrites, hall1, hall2, Bool.true_and, Bool.and_true] at h2
                  rw [hlocl] at h2
                  cases h2
                | _ => rw [hw2] at hpred; cases hpred
            | some w => exact ⟨w, rfl⟩
          obtain ⟨w, hlw⟩ := hex
          have hlt : w < i := (lastWhere_some hlw).1
          have hpred := (lastWhere_some hlw).2.1
          cases hw2 : (readRun (State.empty dom' dR) [] (run.take j))[w]? with
          | none => rw [hw2] at hpred; cases hpred
          | some e2 =>
            rw [hw2] at hpred
            cases e2 with
            | devWrite hh ee =>
              change (ee.kind.writes && decide (ee.loc = ev.loc) &&
                ((List.range i).all fun w' =>
                  match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                  | some (.devWrite h'' e'') => !(decide (w < w') && e''.kind.writes && decide (e''.loc = ev.loc) &&
                      !((List.range i).any fun k => decide (w' < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h'' e'' w' k))
                  | _ => true) &&
                ((List.range i).all fun k =>
                  !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee w k))) = true at hpred
              simp only [Bool.and_eq_true] at hpred
              obtain ⟨⟨⟨hwrites, hlocl⟩, hall1⟩, hall2⟩ := hpred
              rw [decide_eq_true_eq] at hlocl
              have hlw2 : lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                  | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = ev.loc) &&
                      ((List.range i).all fun k' =>
                        !(decide (k < k') && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h ee k k'))
                  | _ => false) = some w := by
                apply lastWhere_of hlt
                · rw [hw2]
                  change (ee.kind.writes && decide (ee.loc = ev.loc) &&
                      ((List.range i).all fun k =>
                        !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee w k))) = true
                  simp only [hwrites, decide_eq_true hlocl, hall2, Bool.true_and]
                · intro v hwv hvi
                  cases hv2 : (readRun (State.empty dom' dR) [] (run.take j))[v]? with
                  | none => rfl
                  | some e2 =>
                    cases e2 with
                    | devWrite hh' ee' =>
                      change (ee'.kind.writes && decide (ee'.loc = ev.loc) &&
                          ((List.range i).all fun k =>
                            !(decide (v < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' v k))) = false
                      by_cases hw2 : ee'.kind.writes = true
                      · by_cases hl2 : ee'.loc = ev.loc
                        · have h1v := List.all_eq_true.mp hall1 v (List.mem_range.mpr hvi)
                          have h1v' : !(decide (w < v) && ee'.kind.writes && decide (ee'.loc = ev.loc) &&
                              !((List.range i).any fun k => decide (v < k) &&
                                consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' v k)) = true := by
                            rw [hv2] at h1v
                            exact h1v
                          have hany : ((List.range i).any fun k => decide (v < k) &&
                              consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' v k) = true := by
                            by_contra hcon
                            have hanyf : ((List.range i).any fun k => decide (v < k) &&
                                consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' v k) = false := by
                              cases hany2 : ((List.range i).any fun k => decide (v < k) &&
                                  consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' v k) with
                              | false => rfl
                              | true => exact absurd hany2 hcon
                            rw [hanyf] at h1v'
                            simp only [decide_eq_true hwv, hw2, decide_eq_true hl2, Bool.and_true,
                              Bool.not_false, Bool.not_true, reduceCtorEq, decide_true] at h1v'
                          obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp hany
                          rw [List.mem_range] at hk
                          have hall : ((List.range i).all fun k =>
                              !(decide (v < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' v k)) = false := by
                            cases hall2 : ((List.range i).all fun k =>
                                !(decide (v < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' v k)) with
                            | false => rfl
                            | true =>
                              have hterm := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk)
                              have hk2 := hkt
                              rw [Bool.and_eq_true] at hk2
                              rw [hk2.1, Bool.true_and, hk2.2, Bool.not_true] at hterm
                              cases hterm
                          simp only [hw2, decide_eq_true hl2, Bool.true_and, hall, Bool.and_false]
                        · simp only [decide_eq_false hl2, Bool.and_false, Bool.false_and]
                      · cases hkw : ee'.kind.writes with
                        | false => simp only [hkw, Bool.false_and]
                        | true => exact absurd hkw hw2
                    | _ => rfl
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨ev.loc, w, hh, ee, hx, rfl,
                (hpre w (hlt.trans hil)).trans hw2, hwrites, hlocl, hlt, hij, hnot,
                ?_, ?_, ?_, ?_, ?_⟩)))
              · intro w' hh' ee' hlt2 hlt3 hev' hw'w
                by_cases hlocEq : ee'.loc = ev.loc
                · refine Or.inr ?_
                  have h1 := List.all_eq_true.mp hall1 w' (List.mem_range.mpr hlt3)
                  have hev2 : (readRun (State.empty dom' dR) [] (run.take j))[w']? =
                      some (Ev.devWrite hh' ee') := ((hpre w' (hlt3.trans hil)).symm.trans hev')
                  have h1' : !(decide (w < w') && ee'.kind.writes && decide (ee'.loc = ev.loc) &&
                      !((List.range i).any fun k => decide (w' < k) &&
                        consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' w' k)) = true := by
                    rw [hev2] at h1
                    exact h1
                  have hany : ((List.range i).any fun k => decide (w' < k) &&
                      consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' w' k) = true := by
                    by_contra hcon
                    have hanyf : ((List.range i).any fun k => decide (w' < k) &&
                        consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' w' k) = false := by
                      cases hany2 : ((List.range i).any fun k => decide (w' < k) &&
                          consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' w' k) with
                      | false => rfl
                      | true => exact absurd hany2 hcon
                    rw [hanyf] at h1'
                    simp only [decide_eq_true hlt2, hw'w, decide_eq_true hlocEq, Bool.and_true,
                      Bool.not_false, Bool.not_true, reduceCtorEq, decide_true] at h1'
                  obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp hany
                  rw [List.mem_range] at hk
                  have hk2 := hkt
                  rw [Bool.and_eq_true] at hk2
                  have hk3 : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' w' k = true := hk2.2
                  have hfalse : identAlive (fun j_1 => (readRun (State.empty dom' dR) [] (run.take j))[j_1]?)
                      ee'.loc hh' ee' w' (k + 1) = false := by
                    unfold consumesEntryAt at hk3
                    cases hb : identAlive (fun j_1 => (readRun (State.empty dom' dR) [] (run.take j))[j_1]?)
                        ee'.loc hh' ee' w' (k + 1) with
                    | false => rfl
                    | true =>
                      have hb2 : identAlive (fun j_1 => (readRun (State.empty dom' dR) [] (run.take j))[j_1]?)
                          ee'.loc hh' ee' w' (k + 1) = true := hb
                      simp only [hb2, Bool.not_true, reduceCtorEq] at hk3
                  have hk1 : w' < k := decide_eq_true_iff.mp hk2.1
                  obtain ⟨k0, hk01, hk02, hk0d⟩ := by
                    convert exists_killing_event (l := ee'.loc) hev2 (show w' < k + 1 by omega) hfalse using 2
                  refine ⟨k0, hk01, by omega, ?_⟩
                  rcases hk0d with hk0d | hk0d | ⟨d, hk0d⟩ | ⟨v, hk0d, hk0a⟩
                  · refine Or.inl ?_
                    rw [← hlocEq]
                    exact (hpre k0 (by omega)).trans hk0d
                  · exact Or.inr (Or.inl ((hpre k0 (by omega)).trans hk0d))
                  · exact Or.inr (Or.inr (Or.inl ⟨d, (hpre k0 (by omega)).trans hk0d⟩))
                  · refine Or.inr (Or.inr (Or.inr ⟨v, ?_, ?_⟩))
                    · exact (hpre k0 (by omega)).trans hk0d
                    · have h1 := hk0a
                      rw [← hlocEq]
                      unfold identAlive at h1 ⊢
                      rw [← identState_congr (f := getElem? (readRun (State.empty dom' dR) [] run))
                        (g := fun j_1 => (readRun (State.empty dom' dR) [] (run.take j))[j_1]?)
                        (fun j hj => (rfl : (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).event j =
                        (readRun (State.empty dom' dR) [] run)[j]?).trans (hpre j (by omega)))] at h1
                      exact h1
                · exact Or.inl hlocEq
              · intro k hk1 hk2 hkEv
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                have hev2 : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                    some (Ev.drainDev ev.loc) := ((hpre k (hk2.trans hil)).symm.trans hkEv)
                have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee w k = true := by
                  unfold consumesEntryAt identAlive
                  rw [identState_succ]
                  simp only [identStep, hev2, ← hlocl, eq_self_iff_true, ite_true, Bool.not_false]
                rw [hcons, decide_eq_true hk1, Bool.and_true, Bool.not_true] at h2
                cases h2
              · intro k hk1 hk2 hkEv
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                have hev2 : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                    some Ev.crash := ((hpre k (hk2.trans hil)).symm.trans hkEv)
                have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee w k = true := by
                  unfold consumesEntryAt identAlive
                  rw [identState_succ]
                  simp only [identStep, hev2, Bool.not_false]
                rw [hcons, decide_eq_true hk1, Bool.and_true, Bool.not_true] at h2
                cases h2
              · intro k hk1 hk2 h' e' v'
                have hall := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                by_cases hh2 : h' = hh ∧ e' = ee
                · refine Or.inr (Or.inr ?_)
                  have halivek : identAlive (getElem? (readRun (State.empty dom' dR) [] (run.take j)))
                      ee.loc hh ee w (k + 1) = true := by
                    simp only [decide_eq_true hk1, Bool.true_and, Bool.not_eq_true'] at hall
                    unfold consumesEntryAt at hall
                    cases hb : identAlive (getElem? (readRun (State.empty dom' dR) [] (run.take j)))
                        ee.loc hh ee w (k + 1) with
                    | false =>
                      change (!identAlive (getElem? (readRun (State.empty dom' dR) [] (run.take j)))
                        ee.loc hh ee w (k + 1)) = false at hall
                      simp only [hb, Bool.not_false, reduceCtorEq] at hall
                    | true => rfl
                  rw [← hlocl]
                  unfold identAlive at halivek ⊢
                  rw [← identState_congr (f := getElem? (readRun (State.empty dom' dR) [] run))
                    (g := fun j_1 => (readRun (State.empty dom' dR) [] (run.take j))[j_1]?)
                    (fun j hj => (rfl : (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).event j =
                        (readRun (State.empty dom' dR) [] run)[j]?).trans (hpre j (by omega)))] at halivek
                  exact halivek
                · exact Or.inr (Or.inl hh2)
              · intro hrd
                rw [hval hrd]
                simp only [valueIn, hev]
                refine congrArg ev.part.keep ?_
                show ((lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                    | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = ev.loc) &&
                        ((List.range i).all fun k' =>
                          !(decide (k < k') && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h ee k k'))
                    | _ => false)).bind
                  (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                    | some (.devWrite hh ee) => some ee.value | _ => none)).getD 0 = ee.value
                rw [hlw2]
                simp only [Option.bind_some, hw2]
                rfl
            | _ => cases hpred
        | drainDevTo hh ee vv =>
          change (ee.kind.writes && decide (ee.loc = ev.loc) && (List.range i).any (fun w =>
            match (readRun (State.empty dom' dR) [] (run.take j))[w]? with
            | some (.devWrite h' e') => decide (h' = hh) && e'.same ee && e'.kind.writes &&
                decide (e'.loc = ev.loc) &&
                ((List.range i).all fun k =>
                  !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee w k))
            | _ => false)) = true at hdrain
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdrain
          obtain ⟨w, hwmem, hpred⟩ := List.any_eq_true.mp hdrain.2
          have hlt : w < i := List.mem_range.mp hwmem
          have hwk : ee.kind.writes = true := hdrain.1.1
          have hloc : ee.loc = ev.loc := hdrain.1.2
          cases hw2 : (readRun (State.empty dom' dR) [] (run.take j))[w]? with
          | none => rw [hw2] at hpred; cases hpred
          | some e2 =>
            rw [hw2] at hpred
            cases e2 with
            | devWrite hh2 ee2 =>
              change (decide (hh2 = hh) && ee2.same ee && ee2.kind.writes &&
                decide (ee2.loc = ev.loc) &&
                ((List.range i).all fun k =>
                  !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee w k))) = true at hpred
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
              obtain ⟨⟨⟨hheq, hsame⟩, hwk2⟩, hloc2⟩ := hpred.1
              have hnoc := hpred.2
              have heeq : ee2 = ee := Event.same_eq hsame
              subst hh2
              subst ee2
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, w, hx, hloc,
                ⟨(hpre w (hlt.trans hil)).trans hw2, hwk, hloc, hlt, ?_⟩, hlt, hij, hnot, fun hrd => ?_⟩))))
              · refine ⟨fun k hk1 hk2 => ⟨?_, ?_, ?_⟩, ?_⟩
                · intro hkEv
                  have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                  have hevE : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                      some (.drainDev ev.loc) := (hpre k (hk2.trans hil)).symm.trans hkEv
                  have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee w k = true := by
                    unfold consumesEntryAt identAlive
                    rw [identState_succ]
                    simp only [identStep, hevE, ← hloc2, eq_self_iff_true, ite_true, Bool.not_false]
                  rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                  cases hall
                · intro hkEv
                  have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                  have hevE : (readRun (State.empty dom' dR) [] (run.take j))[k]? = some .crash := (hpre k (hk2.trans hil)).symm.trans hkEv
                  have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee w k = true := by
                    unfold consumesEntryAt identAlive
                    rw [identState_succ]
                    simp only [identStep, hevE, Bool.not_false]
                  rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                  cases hall
                · intro d hkEv
                  have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                  have hevE : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                      some (.resetDev d) := (hpre k (hk2.trans hil)).symm.trans hkEv
                  have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee w k = true := by
                    unfold consumesEntryAt identAlive
                    rw [identState_succ]
                    simp only [identStep, hevE, Bool.not_false]
                  rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                  cases hall
                · have haliveU : identAlive (getElem? (readRun (State.empty dom' dR) [] (run.take j)))
                      ee.loc hh ee w i = true := by
                    apply identAlive_of_all hw2 hlt
                    intro k hk1 hk2
                    have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                    simp only [decide_eq_true hk1, Bool.true_and, Bool.not_eq_true'] at hall
                    unfold consumesEntryAt at hall
                    cases hb : identAlive (getElem? (readRun (State.empty dom' dR) [] (run.take j)))
                        ee.loc hh ee w (k + 1) with
                    | false => simp only [hb, Bool.not_false, reduceCtorEq] at hall
                    | true => rfl
                  rw [← hloc2]
                  unfold identAlive at haliveU ⊢
                  rw [← identState_congr (f := getElem? (readRun (State.empty dom' dR) [] run))
                    (g := fun j_1 => (readRun (State.empty dom' dR) [] (run.take j))[j_1]?)
                    (fun j hj => (rfl : (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).event j =
                        (readRun (State.empty dom' dR) [] run)[j]?).trans (hpre j (by omega)))] at haliveU
                  exact haliveU
              · rw [hval hrd]
                simp only [valueIn, hev]
            | _ => cases hpred
        | _ => cases hdrain
end Gabbro.Core.AB
