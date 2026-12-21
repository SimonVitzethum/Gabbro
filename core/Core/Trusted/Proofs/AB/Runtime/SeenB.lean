module

public import Core.Trusted.Proofs.AB.Runtime.Cover
public import Core.Trusted.Proofs.AB.Runtime.SeenA

/-
  The read axioms of B's runtime hold for the reading of a code run of A that keeps A's guarantees, crashes
  included. A read names the latest update of its word that every crash since kept, and returns its value
  (`reading_readsFrom`): that update may still hold at the read, and no update that certainly holds after it
  lies between (`reading_coherent`); a read that names none sees no update that certainly holds
  (`reading_fresh`); and a crash is ordered with every event (`reading_crashTotal`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}
variable {R evs : List Ev} {dom : Ctx → Nat}

/-- Reads of the reading name an update of their word that does not happen after them and return its value. -/
theorem reading_readsFrom {decl : Decl} {hw : Hw} {dom' : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom' dR) run (Origin decl hw)) (hms : MemorySafe (State.empty dom' dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) i j → i < j)
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) (hcoh : hw.dmaCoherent = true) :
    ReadsFromReal (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) := by
  intro j h e a d i hj hrf
  obtain ⟨hk, he⟩ := reading_at (hj : (readRun (State.empty dom' dR) [] run)[j]? = _)
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  have hpre := prefix_get (dR := dR) (dom' := dom') hk
  have hlen := readRun_take_length (State.empty dom' dR) run (Nat.le_of_lt hk)
  have hrf' : (if ev.kind = .write then none else visibleUpdate ((State.empty dom' dR).after (run.take j)).durRegion (readRun (State.empty dom' dR) [] (run.take j)) ev.loc) =
      some i := hrf
  split at hrf'
  · cases hrf'
  · next hkw =>
    rw [visibleUpdate_eq] at hrf'
    obtain ⟨hil, hP, _⟩ := lastWhere_some hrf'
    rw [Bool.and_eq_true] at hP
    have hword := (vis_run dom' run hms hres huw j (Nat.le_of_lt hk)).1.word ev.loc
    rw [visibleUpdate_eq, hrf'] at hword
    obtain ⟨hE, _⟩ := hP
    rw [empty_after_durRegion _ _ _
      (fun snap h => hres snap (List.mem_of_mem_take h))] at hE
    unfold effIn at hE
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hE
    have hval : ev.kind = .read → ev.value = valueIn ev.loc (readRun (State.empty dom' dR) [] (run.take j)) (some i) := by
      intro hrd
      have ho := allSteps_at horig hk
      rw [hr] at ho
      rw [read_value ho hrd hcoh, hword]
    have hnot : ¬ Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) j i :=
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
          refine ⟨h', e', a', d', hx, hU.1, hU.2, hij, hnot, fun hrd => ?_⟩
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
              simp only [valueIn, hev]
            · exact Or.inr ⟨d', y', q', cv', (hpre a (by omega)).trans hea⟩
            · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
              exact ⟨fun hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1
                  ((hpre a' (by omega)).symm.trans hev'),
                fun content' hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2
                  content' ((hpre a' (by omega)).symm.trans hev')⟩
            · rw [hval hrd]
              simp only [valueIn, hev]
        | undWrite l' v =>
          obtain ⟨hk, hread⟩ := reading_at hev
          have hmem : (run.take j)[i]'hk ∈ run :=
            List.mem_of_mem_take (List.getElem_mem hk)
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
          simp only [valueIn, hev]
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
                      !((List.range i).any fun k => decide (w' < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h'' e'' k))
                  | _ => true) &&
                ((List.range i).all fun k =>
                  !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h' e' k))
            | _ => false)) = true at hdrain
          rw [Bool.and_eq_true, decide_eq_true_eq] at hdrain
          obtain ⟨rfl, hdiag⟩ := hdrain
          have hex : ∃ w, lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
              | some (.devWrite h e) =>
                e.kind.writes && decide (e.loc = ev.loc) &&
                  ((List.range i).all fun w' =>
                    match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                    | some (.devWrite h'' e'') => !(decide (k < w') && e''.kind.writes && decide (e''.loc = ev.loc) &&
                        !((List.range i).any fun k2 => decide (w' < k2) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h'' e'' k2))
                    | _ => true) &&
                  ((List.range i).all fun k2 =>
                    !(decide (k < k2) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h e k2))
              | _ => false) =
              some w := by
            cases hlw : lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                | some (.devWrite h e) =>
                  e.kind.writes && decide (e.loc = ev.loc) &&
                    ((List.range i).all fun w' =>
                      match (readRun (State.empty dom' dR) [] (run.take j))[w']? with
                      | some (.devWrite h'' e'') => !(decide (k < w') && e''.kind.writes && decide (e''.loc = ev.loc) &&
                          !((List.range i).any fun k2 => decide (w' < k2) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h'' e'' k2))
                      | _ => true) &&
                    ((List.range i).all fun k2 =>
                      !(decide (k < k2) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h e k2))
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
                      !((List.range i).any fun k => decide (w' < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h'' e'' k))
                  | _ => true) &&
                ((List.range i).all fun k =>
                  !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k))) = true at hpred
              simp only [Bool.and_eq_true] at hpred
              obtain ⟨⟨⟨hwrites, hlocl⟩, hall1⟩, hall2⟩ := hpred
              rw [decide_eq_true_eq] at hlocl
              have hlw2 : lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                  | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = ev.loc) &&
                      ((List.range i).all fun k' =>
                        !(decide (k < k') && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h ee k'))
                  | _ => false) = some w := by
                apply lastWhere_of hlt
                · rw [hw2]
                  change (ee.kind.writes && decide (ee.loc = ev.loc) &&
                      ((List.range i).all fun k =>
                        !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k))) = true
                  simp only [hwrites, decide_eq_true hlocl, hall2, Bool.true_and]
                · intro v hwv hvi
                  cases hv2 : (readRun (State.empty dom' dR) [] (run.take j))[v]? with
                  | none => rfl
                  | some e2 =>
                    cases e2 with
                    | devWrite hh' ee' =>
                      change (ee'.kind.writes && decide (ee'.loc = ev.loc) &&
                          ((List.range i).all fun k =>
                            !(decide (v < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k))) = false
                      by_cases hw2 : ee'.kind.writes = true
                      · by_cases hl2 : ee'.loc = ev.loc
                        · have h1v := List.all_eq_true.mp hall1 v (List.mem_range.mpr hvi)
                          have h1v' : !(decide (w < v) && ee'.kind.writes && decide (ee'.loc = ev.loc) &&
                              !((List.range i).any fun k => decide (v < k) &&
                                consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k)) = true := by
                            rw [hv2] at h1v
                            exact h1v
                          have hany : ((List.range i).any fun k => decide (v < k) &&
                              consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k) = true := by
                            by_contra hcon
                            have hanyf : ((List.range i).any fun k => decide (v < k) &&
                                consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k) = false := by
                              cases hany2 : ((List.range i).any fun k => decide (v < k) &&
                                  consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k) with
                              | false => rfl
                              | true => exact absurd hany2 hcon
                            rw [hanyf] at h1v'
                            simp only [decide_eq_true hwv, hw2, decide_eq_true hl2, Bool.and_true,
                              Bool.not_false, Bool.not_true, reduceCtorEq, decide_true] at h1v'
                          obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp hany
                          rw [List.mem_range] at hk
                          have hall : ((List.range i).all fun k =>
                              !(decide (v < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k)) = false := by
                            cases hall2 : ((List.range i).all fun k =>
                                !(decide (v < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k)) with
                            | false => rfl
                            | true =>
                              have hterm := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk)
                              have hk2 := hkt
                              rw [Bool.and_eq_true] at hk2
                              simp only [hk2.2, hk2.1, Bool.and_true, Bool.not_true] at hterm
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
                        consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k)) = true := by
                    rw [hev2] at h1
                    exact h1
                  have hany : ((List.range i).any fun k => decide (w' < k) &&
                      consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k) = true := by
                    by_contra hcon
                    have hanyf : ((List.range i).any fun k => decide (w' < k) &&
                        consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k) = false := by
                      cases hany2 : ((List.range i).any fun k => decide (w' < k) &&
                          consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh' ee' k) with
                      | false => rfl
                      | true => exact absurd hany2 hcon
                    rw [hanyf] at h1'
                    simp only [decide_eq_true hlt2, hw'w, decide_eq_true hlocEq, Bool.and_true,
                      Bool.not_false, Bool.not_true, reduceCtorEq, decide_true] at h1'
                  obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp hany
                  rw [List.mem_range] at hk
                  have hk2 := hkt
                  rw [Bool.and_eq_true] at hk2
                  refine ⟨k, decide_eq_true_iff.mp hk2.1, hk, ?_⟩
                  have hk3 := hk2.2
                  unfold consumesEntryAt at hk3
                  cases hevK : (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                  | none => rw [hevK] at hk3; exact (Bool.false_ne_true hk3).elim
                  | some e2 =>
                    cases e2 with
                    | drainDev l'' =>
                      rw [hevK] at hk3
                      have hll : l'' = ev.loc := (decide_eq_true_iff.mp hk3).trans hlocEq
                      exact Or.inl (by rw [← hll]; exact (hpre k (hk.trans hil)).trans hevK)
                    | crash => exact Or.inr (Or.inl ((hpre k (hk.trans hil)).trans hevK))
                    | resetDev d =>
                      exact Or.inr (Or.inr (Or.inl ⟨d, (hpre k (hk.trans hil)).trans hevK⟩))
                    | drainDevTo h'' e'' v =>
                      rw [hevK] at hk3
                      rw [Bool.and_eq_true] at hk3
                      have hh1 : h'' = hh' := decide_eq_true_iff.mp hk3.1
                      have hs : e'' = ee' := Event.same_eq hk3.2
                      subst hh1
                      subst hs
                      exact Or.inr (Or.inr (Or.inr ⟨v, (hpre k (hk.trans hil)).trans hevK⟩))
                    | _ => rw [hevK] at hk3; cases hk3
                · exact Or.inl hlocEq
              · intro k hk1 hk2 hkEv
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                have hev2 : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                    some (Ev.drainDev ev.loc) := ((hpre k (hk2.trans hil)).symm.trans hkEv)
                have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k = true := by
                  unfold consumesEntryAt
                  rw [hev2]
                  exact decide_eq_true hlocl.symm
                rw [hcons, decide_eq_true hk1, Bool.and_true, Bool.not_true] at h2
                cases h2
              · intro k hk1 hk2 hkEv
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                have hev2 : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                    some Ev.crash := ((hpre k (hk2.trans hil)).symm.trans hkEv)
                have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k = true := by
                  unfold consumesEntryAt
                  rw [hev2]
                rw [hcons, decide_eq_true hk1, Bool.and_true, Bool.not_true] at h2
                cases h2
              · intro k hk1 hk2 h' e' v'
                have hall := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                by_cases hh2 : h' = hh ∧ e' = ee
                · refine Or.inl (fun hkEv => ?_)
                  have hevE : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                      some (Ev.drainDevTo h' e' v') := ((hpre k (hk2.trans hil)).symm.trans hkEv)
                  have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k = true := by
                    unfold consumesEntryAt
                    rw [hevE]
                    simp only [hh2.2, decide_eq_true hh2.1, Event.same_self, Bool.true_and]
                  rw [hcons, decide_eq_true hk1, Bool.true_and, Bool.not_true] at hall
                  cases hall
                · refine Or.inr ?_
                  exact hh2
              · intro hrd
                rw [hval hrd]
                simp only [valueIn, hev]
                show ((lastWhere i (fun k => match (readRun (State.empty dom' dR) [] (run.take j))[k]? with
                    | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = ev.loc) &&
                        ((List.range i).all fun k' =>
                          !(decide (k < k') && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) h ee k'))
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
                  !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k))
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
                  !(decide (w < k) && consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k))) = true at hpred
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
              obtain ⟨⟨⟨hheq, hsame⟩, hwk2⟩, hloc2⟩ := hpred.1
              have hnoc := hpred.2
              have heeq : ee2 = ee := Event.same_eq hsame
              subst hh2
              subst ee2
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, w, hx, hloc,
                ⟨(hpre w (hlt.trans hil)).trans hw2, hwk, hloc, hlt, ?_⟩, hlt, hij, hnot, fun hrd => ?_⟩))))
              · intro k hk1 hk2
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro hkEv
                  have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                  have hevE : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                      some (.drainDev ev.loc) := (hpre k (hk2.trans hil)).symm.trans hkEv
                  have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k = true := by
                    unfold consumesEntryAt
                    rw [hevE]
                    exact decide_eq_true hloc.symm
                  rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                  cases hall
                · intro hkEv
                  have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                  have hevE : (readRun (State.empty dom' dR) [] (run.take j))[k]? = some .crash :=
                    (hpre k (hk2.trans hil)).symm.trans hkEv
                  have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k = true := by
                    unfold consumesEntryAt
                    rw [hevE]
                  rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                  cases hall
                · intro d hkEv
                  have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                  have hevE : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                      some (.resetDev d) := (hpre k (hk2.trans hil)).symm.trans hkEv
                  have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k = true := by
                    unfold consumesEntryAt
                    rw [hevE]
                  rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                  cases hall
                · intro h' e' v' heq hloc3
                  have hall := List.all_eq_true.mp hnoc k (List.mem_range.mpr hk2)
                  have hevE : (readRun (State.empty dom' dR) [] (run.take j))[k]? =
                      some (.drainDevTo h' e' v') := (hpre k (hk2.trans hil)).symm.trans heq
                  have hcons : consumesEntryAt (readRun (State.empty dom' dR) [] (run.take j)) hh ee k = true := by
                    unfold consumesEntryAt
                    rw [hevE]
                    simp only [hloc3.2, decide_eq_true hloc3.1, Event.same_self, Bool.true_and]
                  rw [hcons, decide_eq_true hk1, Bool.and_true] at hall
                  cases hall
              · rw [hval hrd]
                simp only [valueIn, hev]
            | _ => cases hpred
        | _ => cases hdrain

/-- The read a run of A makes at `j` names the latest surviving update of its word. -/
theorem access_rf {dom' : Ctx → Domain} {run : Run} {j : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hj : (readRun (State.empty dom' dR) [] run)[j]? = some (.access h e a d)) :
    j < run.length ∧ e.rf = (if e.kind = .write then none else
      visibleUpdate ((State.empty dom' dR).after (run.take j)).durRegion (readRun (State.empty dom' dR) [] (run.take j)) e.loc) := by
  obtain ⟨hk, he⟩ := reading_at hj
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  exact ⟨hk, rfl⟩

/-- No update that certainly holds lies between the update a read names and the read, and the update it names
    may still hold there. -/
theorem reading_coherent {dom' : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom' dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) i j → i < j)
    (hfresh : FreshGen (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) :
    ∀ j h e a d w, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).event j = some (.access h e a d) →
      e.rf = some w → (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).Survives w e.loc j ∧
      ∀ u, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).Updates u e.loc →
        Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) w u →
        Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) u j →
        ¬ (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).SurelySurvives u e.loc j := by
  intro j h e a d w hj hrf
  obtain ⟨hk, hrfe⟩ := access_rf hj
  have hpre := prefix_get (dR := dR) (dom' := dom') hk
  have hlen := readRun_take_length (State.empty dom' dR) run (Nat.le_of_lt hk)
  have hcov := (vis_run dom' run hms hres huw j (Nat.le_of_lt hk)).2.1
  rw [hrfe] at hrf
  split at hrf
  · cases hrf
  · rw [empty_after_durRegion _ _ _
      (fun snap h => hres snap (List.mem_of_mem_take h)), visibleUpdate_eq] at hrf
    obtain ⟨hwl, hP, hmax⟩ := lastWhere_some hrf
    rw [Bool.and_eq_true] at hP
    have hkw : keepsIn dR (readRun (State.empty dom' dR) [] (run.take j)) w = false := by
      have h1 := hP.1
      unfold effIn at h1
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    have hjR : ((readRun (State.empty dom' dR) [] run)[(readRun (State.empty dom' dR) [] (run.take j)).length]?).isSome = true := by
      have hj' : (readRun (State.empty dom' dR) [] run)[j]? = some (.access h e a d) := hj
      rw [hlen, hj']
      rfl
    refine ⟨survives_of_in hpre hfwd hlen.symm hP.2 hkw, fun u hu hwu huj hsure => ?_⟩
    have hwu' := hfwd w u hwu
    have huj' := hfwd u j huj
    have hul : u < (readRun (State.empty dom' dR) [] (run.take j)).length := by rw [hlen]; exact huj'
    rw [← hlen] at hsure
    have hsv := survivesIn_of_surely hpre hfwd hfresh hcov hul hjR hsure
    have hup := updates_to_in hpre hfresh hcov hul hu
    have := hmax u hwu' hul
    rw [hup, hsv] at this
    cases this

/-- A read that names no update sees none that certainly holds. -/
theorem reading_fresh {dom' : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom' dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) i j → i < j)
    (hfresh : FreshGen (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) :
    ∀ j h e a d, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).event j = some (.access h e a d) →
      e.kind ≠ .write → e.rf = none →
      ∀ u, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).Updates u e.loc →
        Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR) u j →
        ¬ (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR).SurelySurvives u e.loc j := by
  intro j h e a d hj hkw hrf u hu huj hsure
  obtain ⟨hk, hrfe⟩ := access_rf hj
  have hpre := prefix_get (dR := dR) (dom' := dom') hk
  have hlen := readRun_take_length (State.empty dom' dR) run (Nat.le_of_lt hk)
  have hcov := (vis_run dom' run hms hres huw j (Nat.le_of_lt hk)).2.1
  rw [hrfe, if_neg hkw, empty_after_durRegion _ _ _
    (fun snap h => hres snap (List.mem_of_mem_take h)), visibleUpdate_eq] at hrf
  have hnone := lastWhere_none hrf
  have hjR : ((readRun (State.empty dom' dR) [] run)[(readRun (State.empty dom' dR) [] (run.take j)).length]?).isSome = true := by
    have hj' : (readRun (State.empty dom' dR) [] run)[j]? = some (.access h e a d) := hj
    rw [hlen, hj']
    rfl
  have huj' := hfwd u j huj
  have hul : u < (readRun (State.empty dom' dR) [] (run.take j)).length := by rw [hlen]; exact huj'
  rw [← hlen] at hsure
  have hsv := survivesIn_of_surely hpre hfwd hfresh hcov hul hjR hsure
  have hup := updates_to_in hpre hfresh hcov hul hu
  have := hnone u hul
  rw [hup, hsv] at this
  cases this

/-- A crash of the reading is ordered with every other event. -/
theorem reading_crashTotal (R : List Ev) (dom : Ctx → Nat) :
    ∀ k i, (Execution.ofList R dom dR).event k = some .crash → i < (Execution.ofList R dom dR).size → i ≠ k →
      Hb (Execution.ofList R dom dR) i k ∨ Hb (Execution.ofList R dom dR) k i := by
  intro k i hk hi hik
  have hk' : R[k]? = some .crash := hk
  have hil : i < R.length := hi
  rcases Nat.lt_or_gt_of_ne hik with h | h
  · exact Or.inl (hb_to_crash h (isSome_of_lt hil) hk')
  · exact Or.inr (hb_from_crash h hk' (isSome_of_lt hil))

end Gabbro.Core.AB
