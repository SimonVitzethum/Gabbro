module

public import Core.Trusted.Proofs.AB.Inv.Visible
public import Core.Trusted.Proofs.AB.Inv.VisStepA
public import Core.Trusted.Proofs.AB.Inv.VisStepBA
public import Core.Trusted.Proofs.AB.Inv.Queue.SegmentFind

/-
  Every step of A keeps `VisInv` and `CovInv` between its state and the events read so far: a step that touches no
  word leaves both; a write moves the update its word shows; an allocation or erasure sets its words to zero in
  memory and in their durable contents; a persist makes the shown updates of its cell durable; a crash makes the
  durable updates the shown ones. An erasure or persist needs the extent of its cell among the events read so far
  (`hcell`), which memory safety provides.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


/-- A device drain in the reading: the word shows the value before the drain and the drain makes it durable. -/
theorem visInv_point_drainDev {s : State} {evs : List Ev} {l' : Loc} (hv : VisInv s evs) (hcov : CovInv evs)
    (hdev : ∃ c via ev, (c, via, ev) ∈ s.devPending ∧ ev.loc = l') (l : Loc) :
    (Step.apply s (.drainDev l')).word l =
        valueIn l (evs ++ [readStep s evs (.drainDev l')])
          (visibleUpdate s.durRegion (evs ++ [readStep s evs (.drainDev l')]) l) ∧
      (Step.apply s (.drainDev l')).durable l =
        valueIn l (evs ++ [readStep s evs (.drainDev l')])
          (durableUpdate s.durRegion (evs ++ [readStep s evs (.drainDev l')]) l) := by
  by_cases hl : l' = l
  · subst hl
    obtain ⟨c0, via0, e0, hc0, hloc0⟩ := hdev
    cases hf : s.devPending.find? (fun p => p.2.2.loc = l') with
    | none =>
      exfalso
      have h1 := List.find?_eq_none.mp hf (c0, via0, e0) hc0
      exact h1 (decide_eq_true hloc0)
    | some p0 =>
      have hpred := List.find?_some hf
      have hploc : p0.2.2.loc = l' := decide_eq_true_iff.mp hpred
      have hf' : s.devPending.find? (fun p => p.2.2.loc = l') = some p0 := hf
      have hfmap : (queueOf evs).find? (fun q => q.2.loc = l') = some (p0.2.1, p0.2.2) := by
        rw [← hv.queue, List.find?_map]
        show Option.map (fun p => (p.2.1, p.2.2))
            (s.devPending.find? (fun p => p.2.2.loc = l')) = some (p0.2.1, p0.2.2)
        rw [hf']
        rfl
      obtain ⟨w, hw, hkind, hnc, hcl⟩ := segment_find_of_queueOf hfmap
      have hlt : w < evs.length := (List.getElem?_eq_some_iff.mp hw).1
      have hwr : p0.2.2.kind.writes = true := hkind
      have hu : (updatesIn (evs ++ [readStep s evs (.drainDev l')] ) l'
          evs.length ||
          drainedAt (evs ++ [readStep s evs (.drainDev l')]) l' evs.length) = true := by
        have hdtrue : drainedAt (evs ++ [readStep s evs (.drainDev l')]) l' evs.length = true := by
          unfold drainedAt
          rw [get_snoc_eq]
          simp only [readStep]
          show (true && _) = true
          rw [Bool.true_and]
          apply List.any_eq_true.mpr
          refine ⟨w, List.mem_range.mpr hlt, ?_⟩
          rw [get_snoc_lt hlt, hw]
          show (p0.2.2.kind.writes && decide (p0.2.2.loc = l') &&
              (List.range evs.length).all _ && (List.range evs.length).all _) = true
          simp only [Bool.and_eq_true]
          refine ⟨⟨⟨hwr, decide_eq_true hploc⟩, ?h1⟩, ?h2⟩
          case h1 =>
            apply List.all_eq_true.mpr
            intro w' hw'
            rw [List.mem_range] at hw'
            rw [get_snoc_lt hw']
            cases hev' : evs[w']? with
            | none => rfl
            | some x =>
              cases x with
              | devWrite h2 e' =>
                dsimp only
                by_cases hlt2 : w < w'
                · by_cases hw2 : e'.kind.writes = true
                  · by_cases hloc2 : e'.loc = l'
                    · obtain ⟨k, hk1, hk2, hk3⟩ := hcl w' h2 e' hlt2 hw' hev' hw2 hloc2
                      have hany : ((List.range evs.length).any fun k =>
                          decide (w' < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) h2 e' w' k) = true := by
                        apply List.any_eq_true.mpr
                        refine ⟨k, List.mem_range.mpr hk2, ?_⟩
                        have h1 : identAlive (fun j => (evs ++ [Ev.drainDev l'])[j]?)
                            e'.loc h2 e' w' (k + 1) =
                            identAlive (fun j => evs[j]?) e'.loc h2 e' w' (k + 1) := by
                          unfold identAlive
                          rw [identState_congr
                            (fun j hj => get_snoc_lt
                              (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk2))]
                        simp only [decide_eq_true hk1, Bool.true_and]
                        unfold consumesEntryAt
                        rw [h1]
                        unfold consumesEntryAt at hk3
                        exact hk3
                      simp only [decide_eq_true hlt2, hw2, decide_eq_true hloc2, hany, Bool.not_true,
                        Bool.and_false, Bool.false_and, Bool.not_false] <;> rfl
                    · simp only [decide_eq_false hloc2, Bool.and_false, Bool.false_and, Bool.not_false]
                  · cases hkw : e'.kind.writes with
                    | false => simp only [hkw, Bool.and_false, Bool.false_and, Bool.not_false] <;> rfl
                    | true => exact absurd hkw hw2
                · simp only [decide_eq_false hlt2, Bool.false_and, Bool.not_false]
              | _ => rfl
          case h2 =>
            apply List.all_eq_true.mpr
            intro k hk
            rw [List.mem_range] at hk
            by_cases hkw : w < k
            · simp only [decide_eq_true hkw, Bool.true_and]
              have hk2 := hnc k hkw hk
              have hal : identAlive (fun j => evs[j]?) p0.2.2.loc (toHandle p0.2.1) p0.2.2
                  w (k + 1) = true := by
                unfold consumesEntryAt at hk2
                cases hb : identAlive (fun j => evs[j]?) p0.2.2.loc (toHandle p0.2.1) p0.2.2
                    w (k + 1) with
                | false =>
                  rw [hb] at hk2
                  simp only [Bool.not_false, reduceCtorEq] at hk2
                | true => rfl
              have h1 : identAlive (fun j => (evs ++ [Ev.drainDev l'])[j]?) p0.2.2.loc
                  (toHandle p0.2.1) p0.2.2 w (k + 1) =
                  identAlive (fun j => evs[j]?) p0.2.2.loc (toHandle p0.2.1) p0.2.2 w (k + 1) := by
                unfold identAlive
                rw [identState_congr
                  (fun j hj => get_snoc_lt (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk))]
              unfold consumesEntryAt
              rw [h1, hal]
              rfl
            · simp only [decide_eq_false hkw, Bool.false_and, Bool.not_false]
        rw [hdtrue, Bool.or_true]
      rw [snoc_update_visible hu (keepsIn_last_of rfl), snoc_write_durable hcov (by simp only [setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, readStep, Bool.false_or]) rfl]
      refine ⟨?_, ?_⟩
      · have hword : (Step.apply s (.drainDev l')).word l' = p0.2.2.value := by
          show (if l' = l' then
            (s.devPending.find? (fun p => p.2.2.loc = l')).elim (s.word l') (fun p => p.2.2.value)
            else s.word l') = p0.2.2.value
          rw [if_pos rfl, hf]
          rfl
        rw [hword]
        show p0.2.2.value = valueIn l' (evs ++ [readStep s evs (.drainDev l')]) (some evs.length)
        simp only [valueIn, get_snoc_eq, readStep]
        have hlw : lastWhere evs.length (fun k => match (evs ++ [Ev.drainDev l'])[k]? with
            | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = l') &&
                ((List.range evs.length).all fun k' =>
                  !(decide (k < k') && consumesEntryAt (evs ++ [Ev.drainDev l']) h ee k k'))
            | _ => false) = some w := by
          apply lastWhere_of hlt
          · rw [get_snoc_lt hlt, hw]
            show (p0.2.2.kind.writes && decide (p0.2.2.loc = l') &&
                ((List.range evs.length).all fun k =>
                  !(decide (w < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) (toHandle p0.2.1) p0.2.2 w k))) = true
            have hall : ((List.range evs.length).all fun k =>
                !(decide (w < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) (toHandle p0.2.1) p0.2.2 w k)) = true := by
              apply List.all_eq_true.mpr
              intro k hk
              rw [List.mem_range] at hk
              by_cases hkw : w < k
              · have hk2 := hnc k hkw hk
                have hal : identAlive (fun j => evs[j]?) p0.2.2.loc (toHandle p0.2.1) p0.2.2
                    w (k + 1) = true := by
                  unfold consumesEntryAt at hk2
                  cases hb : identAlive (fun j => evs[j]?) p0.2.2.loc (toHandle p0.2.1) p0.2.2
                      w (k + 1) with
                  | false =>
                    rw [hb] at hk2
                    simp only [Bool.not_false, reduceCtorEq] at hk2
                  | true => rfl
                have h1 : identAlive (fun j => (evs ++ [Ev.drainDev l'])[j]?) p0.2.2.loc
                    (toHandle p0.2.1) p0.2.2 w (k + 1) =
                    identAlive (fun j => evs[j]?) p0.2.2.loc (toHandle p0.2.1) p0.2.2
                      w (k + 1) := by
                  unfold identAlive
                  rw [identState_congr
                    (fun j hj => get_snoc_lt (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk))]
                unfold consumesEntryAt
                rw [h1, hal]
                simp only [decide_eq_true hkw, Bool.true_and, Bool.not_true, Bool.not_false]
              · simp only [decide_eq_false hkw, Bool.false_and, Bool.not_false]
            simp only [hwr, decide_eq_true hploc, hall, Bool.true_and]
          · intro v hv1 hv2
            rw [get_snoc_lt (by omega)]
            cases hv' : evs[v]? with
            | none => rfl
            | some e2 =>
              cases e2 with
              | devWrite h2' e' =>
                show (e'.kind.writes && decide (e'.loc = l') &&
                    ((List.range evs.length).all fun k =>
                      !(decide (v < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) h2' e' v k))) = false
                by_cases hw2 : e'.kind.writes = true
                · by_cases hl2 : e'.loc = l'
                  · obtain ⟨k, hk1, hk2, hk3⟩ := hcl v h2' e' hv1 hv2 hv' hw2 hl2
                    have hall : ((List.range evs.length).all fun k =>
                        !(decide (v < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) h2' e' v k)) = false := by
                      cases hall2 : ((List.range evs.length).all fun k =>
                          !(decide (v < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) h2' e' v k)) with
                      | false => rfl
                      | true =>
                        have hterm := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                        simp only [decide_eq_true hk1, Bool.true_and] at hterm
                        unfold consumesEntryAt at hterm hk3
                        have h1 : identAlive (fun j => (evs ++ [Ev.drainDev l'])[j]?)
                            e'.loc h2' e' v (k + 1) =
                            identAlive (fun j => evs[j]?) e'.loc h2' e' v (k + 1) := by
                          unfold identAlive
                          rw [identState_congr
                            (fun j hj => get_snoc_lt
                              (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk2))]
                        rw [h1] at hterm
                        cases hb : identAlive (fun j => evs[j]?) e'.loc h2' e' v (k + 1) with
                        | false =>
                          simp only [hb, Bool.not_false, Bool.not_true, reduceCtorEq] at hterm
                        | true =>
                          simp only [hb, Bool.not_true, reduceCtorEq] at hk3
                    simp only [hw2, decide_eq_true hl2, Bool.true_and, hall, Bool.and_false, Bool.false_and] <;> rfl
                  · simp only [decide_eq_false hl2, Bool.and_false, Bool.false_and] <;> rfl
                · cases hkw : e'.kind.writes with
                  | false => simp only [hkw, Bool.false_and]
                  | true => exact absurd hkw hw2
              | _ => rfl
        show p0.2.2.value = ((lastWhere evs.length (fun k => match (evs ++ [Ev.drainDev l'])[k]? with
            | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = l') &&
                ((List.range evs.length).all fun k' =>
                  !(decide (k < k') && consumesEntryAt (evs ++ [Ev.drainDev l']) h ee k k'))
            | _ => false)).bind
          (fun k => match (evs ++ [Ev.drainDev l'])[k]? with
            | some (.devWrite _ ee) => some ee.value | _ => none)).getD 0
        rw [hlw]
        show p0.2.2.value = (match (evs ++ [Ev.drainDev l'])[w]? with | some (.devWrite _ ee) => some ee.value | _ => none).getD 0
        rw [get_snoc_lt hlt, hw]
        rfl
      · rw [valueIn_snoc (fun u h => durableUpdate_lt h)]
        exact hv.durable l'
  · refine vis_keep hv hcov ?_ rfl (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) ?_ rfl rfl
    · show (if l = l' then
        (s.devPending.find? (fun p => p.2.2.loc = l')).elim (s.word l) (fun p => p.2.2.value)
        else s.word l) = s.word l
      rw [if_neg (fun h => hl h.symm)]
    · unfold drainedAt
      rw [get_snoc_eq]
      simp only [readStep]
      rw [decide_eq_false hl]
      rfl

end Gabbro.Core.AB
