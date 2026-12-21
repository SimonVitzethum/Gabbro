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

/-- The word and durable contents of `l` after a step of A follow the updates of the events read so far. -/
theorem visInv_point {s : State} {evs : List Ev} (r : Step) (hv : VisInv s evs) (hcov : CovInv evs)
    (hcell : ∀ c via, (r = .erase c via ∨ r = .persist c via) →
      cellSizeIn evs (toHandle via) = some (capSize s via))
    (hdev : ∀ l, r = .drainDev l → ∃ c via ev, (c, via, ev) ∈ s.devPending ∧ ev.loc = l)
    (hdto : ∀ c via ev v, r = .drainDevTo c via ev v → ∃ w, evs[w]? = some (.devWrite (toHandle via) ev) ∧
      ev.kind.writes = true ∧
      ∀ k, w < k → k < evs.length → evs[k]? ≠ some (.drainDev ev.loc) ∧ evs[k]? ≠ some .crash ∧
        (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e' v', evs[k]? ≠ some (.drainDevTo h' e' v') ∨ ¬(h' = toHandle via ∧ e' = ev))
    (hres : ∀ snap : Snap, r ≠ .restore snap)
    (huw : ∀ l v, r ≠ .undWrite l v) (l : Loc) :
    (Step.apply s r).word l =
        valueIn l (evs ++ [readStep s evs r]) (visibleUpdate s.durRegion (evs ++ [readStep s evs r]) l) ∧
      (Step.apply s r).durable l =
        valueIn l (evs ++ [readStep s evs r]) (durableUpdate s.durRegion (evs ++ [readStep s evs r]) l) := by
  cases r with
  | access c via ev a d => exact visInv_access hv hcov l
  | alloc c base size label kind purpose dur layout exec shp =>
    have hk := keepsIn_alloc hv.labels c base size label kind purpose dur layout exec shp
    cases hkeep : s.keeps c base size label kind exec with
    | true =>
      rw [hkeep] at hk
      refine vis_keep hv hcov ?_ ?_ (Or.inr hk) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l) = s.word l
        rw [hkeep, if_neg (fun h => Bool.noConfusion h.1)]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l) = s.durable l
        rw [hkeep, if_neg (fun h => Bool.noConfusion h.1)]
    | false =>
    rw [hkeep] at hk
    by_cases hin : base ≤ l ∧ l < base + size
    · have hz : zeroesIn (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec shp)]) l
          evs.length = true := by
        rw [zeroesIn_last]
        show (decide (base ≤ l) && decide (l < base + size)) = true
        rw [decide_eq_true hin.1, decide_eq_true hin.2]
        rfl
      refine vis_zero ?_ ?_ (by rw [updatesIn_last]; show setsIn _ l _ = true; unfold setsIn; rw [hz]; rfl) hz ?_ hk
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l) = 0
        rw [if_pos ⟨hkeep, hin⟩]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l) = 0
        rw [if_pos ⟨hkeep, hin⟩]
      · show valueIn l (evs ++ [_]) (some evs.length) = 0
        simp only [valueIn, get_snoc_eq] <;> rfl
    · have hz : zeroesIn (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec shp)]) l
          evs.length = false := by
        rw [zeroesIn_last]
        show (decide (base ≤ l) && decide (l < base + size)) = false
        rw [decide_range]
        exact decide_eq_false hin
      refine vis_keep hv hcov ?_ ?_ (Or.inl (by rw [updatesIn_last]; show setsIn _ l _ = false; unfold setsIn; rw [hz]; simp only [faultsIn_last, undWritesIn_last, readStep, Bool.false_or, Bool.or_false])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l) = s.word l
        rw [if_neg (fun h => hin h.2)]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l) = s.durable l
        rw [if_neg (fun h => hin h.2)]
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    have hk := keepsIn_allocFresh hv.labels c base size label kind purpose dur layout exec shp content
    cases hkeep : s.keeps c base size label kind exec with
    | true =>
      rw [hkeep] at hk
      refine vis_keep hv hcov ?_ ?_ (Or.inr hk) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.word l) = s.word l
        rw [hkeep, if_neg (fun h => Bool.noConfusion h.1)]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.durable l) = s.durable l
        rw [hkeep, if_neg (fun h => Bool.noConfusion h.1)]
    | false =>
    rw [hkeep] at hk
    by_cases hin : base ≤ l ∧ l < base + size
    · have hz : zeroesIn (evs ++ [readStep s evs (.allocFresh c base size label kind purpose dur layout exec shp content)]) l
          evs.length = true := by
        rw [zeroesIn_last]
        show (decide (base ≤ l) && decide (l < base + size)) = true
        rw [decide_eq_true hin.1, decide_eq_true hin.2]
        rfl
      refine vis_fresh (v := content l) ?_ ?_ (by rw [updatesIn_last]; show setsIn _ l _ = true; unfold setsIn; rw [hz]; rfl) hz ?_ hk
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.word l) = content l
        rw [if_pos ⟨hkeep, hin⟩]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.durable l) = content l
        rw [if_pos ⟨hkeep, hin⟩]
      · show valueIn l (evs ++ [_]) (some evs.length) = content l
        simp only [valueIn, get_snoc_eq, readStep]
    · have hz : zeroesIn (evs ++ [readStep s evs (.allocFresh c base size label kind purpose dur layout exec shp content)]) l
          evs.length = false := by
        rw [zeroesIn_last]
        show (decide (base ≤ l) && decide (l < base + size)) = false
        rw [decide_range]
        exact decide_eq_false hin
      refine vis_keep hv hcov ?_ ?_ (Or.inl (by rw [updatesIn_last]; show setsIn _ l _ = false; unfold setsIn; rw [hz]; simp only [faultsIn_last, undWritesIn_last, readStep, Bool.false_or, Bool.or_false])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.word l) = s.word l
        rw [if_neg (fun h => hin h.2)]
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.durable l) = s.durable l
        rw [if_neg (fun h => hin h.2)]
  | erase c via =>
    have hs := hcell c via (Or.inl rfl)
    have hcov' : coversIn (evs ++ [readStep s evs (.erase c via)]) (toHandle via) l =
        decide (via.loc ≤ l ∧ l < via.loc + capSize s via) := by
      rw [coversIn_snoc (by rw [hs]; rfl), coversIn_cap hs, decide_range]
    by_cases hin : via.loc ≤ l ∧ l < via.loc + capSize s via
    · have hz : zeroesIn (evs ++ [readStep s evs (.erase c via)]) l evs.length = true := by
        rw [zeroesIn_last]
        show coversIn (evs ++ [readStep s evs (.erase c via)]) (toHandle via) l = true
        rw [hcov']
        exact decide_eq_true hin
      refine vis_zero ?_ ?_ (by rw [updatesIn_last]; show setsIn _ l _ = true; unfold setsIn; rw [hz]; rfl) hz ?_ (keepsIn_last_of rfl)
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.word l) = 0
        rw [if_pos hin]
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.durable l) = 0
        rw [if_pos hin]
      · show valueIn l (evs ++ [_]) (some evs.length) = 0
        simp only [valueIn, get_snoc_eq] <;> rfl
    · have hz : zeroesIn (evs ++ [readStep s evs (.erase c via)]) l evs.length = false := by
        rw [zeroesIn_last]
        show coversIn (evs ++ [readStep s evs (.erase c via)]) (toHandle via) l = false
        rw [hcov']
        exact decide_eq_false hin
      refine vis_keep hv hcov ?_ ?_ (Or.inl (by rw [updatesIn_last]; show setsIn _ l _ = false; unfold setsIn; rw [hz]; simp only [faultsIn_last, undWritesIn_last, readStep, Bool.false_or, Bool.or_false])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.word l) = s.word l
        rw [if_neg hin]
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.durable l) = s.durable l
        rw [if_neg hin]
  | persist c via =>
    have hs := hcell c via (Or.inr rfl)
    have hcov' : coversIn (evs ++ [readStep s evs (.persist c via)]) (toHandle via) l =
        decide (via.loc ≤ l ∧ l < via.loc + capSize s via) := by
      rw [coversIn_snoc (by rw [hs]; rfl), coversIn_cap hs, decide_range]
    by_cases hin : via.loc ≤ l ∧ l < via.loc + capSize s via
    · have hp : persistsIn (evs ++ [readStep s evs (.persist c via)]) l (some (readStep s evs (.persist c via))) = true := by
        show coversIn (evs ++ [readStep s evs (.persist c via)]) (toHandle via) l = true
        rw [hcov']
        exact decide_eq_true hin
      have hv' := snoc_visible_keep (dur := s.durRegion) (e := readStep s evs (.persist c via)) hcov (l := l) (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl
      rw [hv', snoc_persist hcov (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or]) hp rfl, valueIn_snoc (fun u h => visibleUpdate_lt h)]
      refine ⟨hv.word l, ?_⟩
      show (if via.loc ≤ l ∧ l < via.loc + capSize s via then s.word l else s.durable l) = _
      rw [if_pos hin]
      exact hv.word l
    · have hp : persistsIn (evs ++ [readStep s evs (.persist c via)]) l (some (readStep s evs (.persist c via))) = false := by
        show coversIn (evs ++ [readStep s evs (.persist c via)]) (toHandle via) l = false
        rw [hcov']
        exact decide_eq_false hin
      refine vis_keep hv hcov rfl ?_ (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) hp rfl
      show (if via.loc ≤ l ∧ l < via.loc + capSize s via then s.word l else s.durable l) = s.durable l
      rw [if_neg hin]
  | crash =>
    show s.durable l = valueIn l (evs ++ [Ev.crash]) (visibleUpdate s.durRegion (evs ++ [Ev.crash]) l) ∧
      s.durable l = valueIn l (evs ++ [Ev.crash]) (durableUpdate s.durRegion (evs ++ [Ev.crash]) l)
    rw [snoc_crash_visible hcov, snoc_crash_durable hcov, valueIn_snoc (fun u h => durableUpdate_lt h)]
    exact ⟨hv.durable l, hv.durable l⟩
  | crashWarm =>
    show s.durable l = valueIn l (evs ++ [Ev.crashWarm]) (visibleUpdate s.durRegion (evs ++ [Ev.crashWarm]) l) ∧
      s.durable l = valueIn l (evs ++ [Ev.crashWarm]) (durableUpdate s.durRegion (evs ++ [Ev.crashWarm]) l)
    rw [snoc_crashWarm_visible hcov, snoc_crashWarm_durable hcov, valueIn_snoc (fun u h => durableUpdate_lt h)]
    exact ⟨hv.durable l, hv.durable l⟩
  | fault l' v =>
    by_cases hl : l' = l
    · subst hl
      have hu : updatesIn (evs ++ [readStep s evs (.fault l' v)]) l' evs.length = true := by
        rw [updatesIn_last]
        show (zeroesIn (evs ++ [Ev.fault l' v]) l' evs.length || faultsIn (evs ++ [Ev.fault l' v]) l' evs.length ||
          undWritesIn (evs ++ [Ev.fault l' v]) l' evs.length) = true
        simp only [zeroesIn_last, faultsIn_last, undWritesIn_last]
        rfl
      have hu2 : (updatesIn (evs ++ [readStep s evs (.fault l' v)]) l'
          evs.length ||
          drainedAt (evs ++ [readStep s evs (.fault l' v)]) l' evs.length) = true :=
        (by rw [hu, Bool.true_or])
      rw [snoc_update_visible hu2 (keepsIn_last_of rfl), snoc_zero_durable hu (keepsIn_last_of rfl) (by have h2 := hu; rw [updatesIn_last] at h2; exact h2)]
      refine ⟨?_, ?_⟩
      · show (if l' = l' then v else s.word l') = valueIn l' (evs ++ [Ev.fault l' v]) (some evs.length)
        rw [if_pos rfl]
        simp only [valueIn, get_snoc_eq]
      · show (if l' = l' then v else s.durable l') = valueIn l' (evs ++ [Ev.fault l' v]) (some evs.length)
        rw [if_pos rfl]
        simp only [valueIn, get_snoc_eq]
    · refine vis_keep hv hcov ?_ ?_ (Or.inl ?_) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if l = l' then v else s.word l) = s.word l
        rw [if_neg (fun h => hl h.symm)]
      · show (if l = l' then v else s.durable l) = s.durable l
        rw [if_neg (fun h => hl h.symm)]
      · rw [updatesIn_last]
        show (zeroesIn (evs ++ [Ev.fault l' v]) l evs.length || faultsIn (evs ++ [Ev.fault l' v]) l evs.length ||
          undWritesIn (evs ++ [Ev.fault l' v]) l evs.length) = false
        simp only [zeroesIn_last, faultsIn_last, undWritesIn_last]
        rw [decide_eq_false hl]
        rfl
  | writeBack l' =>
    by_cases hl : l' = l
    · subst hl
      have hp : persistsIn (evs ++ [readStep s evs (.writeBack l')]) l' (some (readStep s evs (.writeBack l'))) =
          true := by
        show decide (l' = l') = true
        exact decide_eq_true rfl
      have hv' := snoc_visible_keep (dur := s.durRegion) (e := readStep s evs (.writeBack l')) hcov (l := l') (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl
      rw [hv', snoc_persist hcov (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or]) hp rfl, valueIn_snoc (fun u h => visibleUpdate_lt h)]
      refine ⟨hv.word l', ?_⟩
      show (if l' = l' then s.word l' else s.durable l') = _
      rw [if_pos rfl]
      exact hv.word l'
    · have hp : persistsIn (evs ++ [readStep s evs (.writeBack l')]) l (some (readStep s evs (.writeBack l'))) =
          false := by
        show decide (l' = l) = false
        exact decide_eq_false hl
      refine vis_keep hv hcov rfl ?_ (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) hp rfl
      show (if l = l' then s.word l' else s.durable l) = s.durable l
      rw [if_neg (fun h => hl h.symm)]
  | drainDev l' =>
    by_cases hl : l' = l
    · subst hl
      obtain ⟨c0, via0, e0, hc0, hloc0⟩ := hdev l' rfl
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
                            decide (w' < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) h2 e' k) = true := by
                          apply List.any_eq_true.mpr
                          refine ⟨k, List.mem_range.mpr hk2, ?_⟩
                          unfold consumesEntryAt
                          rw [get_snoc_lt hk2]
                          simp only [decide_eq_true hk1, Bool.true_and]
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
                unfold consumesEntryAt at hk2 ⊢
                rw [get_snoc_lt hk, hk2] <;> rfl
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
                    !(decide (k < k') && consumesEntryAt (evs ++ [Ev.drainDev l']) h ee k'))
              | _ => false) = some w := by
            apply lastWhere_of hlt
            · rw [get_snoc_lt hlt, hw]
              show (p0.2.2.kind.writes && decide (p0.2.2.loc = l') &&
                  ((List.range evs.length).all fun k =>
                    !(decide (w < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) (toHandle p0.2.1) p0.2.2 k))) = true
              have hall : ((List.range evs.length).all fun k =>
                  !(decide (w < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) (toHandle p0.2.1) p0.2.2 k)) = true := by
                apply List.all_eq_true.mpr
                intro k hk
                rw [List.mem_range] at hk
                by_cases hkw : w < k
                · have hk2 := hnc k hkw hk
                  unfold consumesEntryAt at hk2 ⊢
                  rw [get_snoc_lt hk]
                  simp only [decide_eq_true hkw, Bool.true_and, hk2, Bool.not_false]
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
                        !(decide (v < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) h2' e' k))) = false
                  by_cases hw2 : e'.kind.writes = true
                  · by_cases hl2 : e'.loc = l'
                    · obtain ⟨k, hk1, hk2, hk3⟩ := hcl v h2' e' hv1 hv2 hv' hw2 hl2
                      have hall : ((List.range evs.length).all fun k =>
                          !(decide (v < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) h2' e' k)) = false := by
                        cases hall2 : ((List.range evs.length).all fun k =>
                            !(decide (v < k) && consumesEntryAt (evs ++ [Ev.drainDev l']) h2' e' k)) with
                        | false => rfl
                        | true =>
                          have hterm := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                          simp only [decide_eq_true hk1, Bool.true_and] at hterm
                          unfold consumesEntryAt at hterm hk3
                          rw [get_snoc_lt hk2] at hterm
                          rw [hk3, Bool.not_true] at hterm
                          cases hterm
                      simp only [hw2, decide_eq_true hl2, Bool.true_and, hall, Bool.and_false, Bool.false_and] <;> rfl
                    · simp only [decide_eq_false hl2, Bool.and_false, Bool.false_and] <;> rfl
                  · cases hkw : e'.kind.writes with
                    | false => simp only [hkw, Bool.false_and]
                    | true => exact absurd hkw hw2
                | _ => rfl
          show p0.2.2.value = ((lastWhere evs.length (fun k => match (evs ++ [Ev.drainDev l'])[k]? with
              | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = l') &&
                  ((List.range evs.length).all fun k' =>
                    !(decide (k < k') && consumesEntryAt (evs ++ [Ev.drainDev l']) h ee k'))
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
  | resetDev d =>
    have hcz : ∀ b, lastCreationAt (evs ++ [readStep s evs (.resetDev d)]) b evs.length =
        lastCreationAt evs b evs.length := fun b => lastCreationAt_snoc (Nat.le_refl _)
    by_cases hz : resetZeroes (evs ++ [readStep s evs (.resetDev d)]) d l evs.length = true
    · have hdevCell : (List.range (l + 1)).any (fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
          | none => false) = true := by
        simp only [resetZeroes] at hz
        rw [List.any_eq_true] at hz ⊢
        obtain ⟨b, hb, hb2⟩ := hz
        refine ⟨b, hb, ?_⟩
        rw [hcz b, ← hv.creator b] at hb2
        cases hc : s.cells b with
        | none =>
          simp only [hc, Option.map_none] at hb2
          cases hb2
        | some cell =>
          simp only [hc, Option.map_some, Option.some.injEq] at hb2
          simp only [Bool.and_eq_true] at hb2
          obtain ⟨h1, h2⟩ := hb2
          exact decide_eq_true ⟨decide_eq_true_iff.mp h1, decide_eq_true_iff.mp h2⟩
      refine vis_zero ?_ ?_ ?_ ?_ ?_ (keepsIn_last_of rfl)
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) then 0 else s.word l) = 0
        rw [if_pos hdevCell]
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) then 0 else s.durable l) = 0
        rw [if_pos hdevCell]
      · rw [updatesIn_last]
        show setsIn _ l _ = true
        unfold setsIn
        rw [zeroesIn_last]
        show (resetZeroes (evs ++ [readStep s evs (Step.resetDev d)]) d l evs.length ||
          faultsIn (evs ++ [readStep s evs (Step.resetDev d)]) l evs.length ||
          undWritesIn (evs ++ [readStep s evs (Step.resetDev d)]) l evs.length) = true
        rw [hz]
        simp only [faultsIn_last, undWritesIn_last, readStep, Bool.true_or]
      · rw [zeroesIn_last]
        exact hz
      · show valueIn l (evs ++ [_]) (some evs.length) = 0
        simp only [valueIn, get_snoc_eq, readStep]
    · have hdevCell : (List.range (l + 1)).any (fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
          | none => false) = false := by
        by_cases hc : (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) = true
        · rw [List.any_eq_true] at hc
          obtain ⟨b, hb, hb2⟩ := hc
          exfalso
          apply hz
          simp only [resetZeroes, List.any_eq_true]
          refine ⟨b, hb, ?_⟩
          rw [hcz b, ← hv.creator b]
          cases hc2 : s.cells b with
          | none =>
            simp only [hc2, Option.map_none] at hb2
            cases hb2
          | some cell =>
            simp only [hc2, Option.map_some, Option.some.injEq] at hb2
            obtain ⟨h1, h2⟩ := decide_eq_true_iff.mp hb2
            show (decide (s.creator b cell.gen = d) && decide (l < b + cell.size)) = true
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨h1, h2⟩
        · exact Bool.eq_false_iff.mpr hc
      refine vis_keep hv hcov ?_ ?_ (Or.inl ?_) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) then 0 else s.word l) = s.word l
        rw [if_neg (fun h => by rw [hdevCell] at h; cases h)]
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
            | none => false) then 0 else s.durable l) = s.durable l
        rw [if_neg (fun h => by rw [hdevCell] at h; cases h)]
      · rw [updatesIn_last]
        show setsIn _ l _ = false
        unfold setsIn
        rw [zeroesIn_last]
        simp only [faultsIn_last, undWritesIn_last, readStep, Bool.false_or, Bool.or_false]
        cases hrz : resetZeroes (evs ++ [Ev.resetDev d]) d l evs.length with
        | false => rfl
        | true => exact absurd hrz hz
  | clockJump c d =>
    exact vis_keep hv hcov rfl rfl (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl
  | undWrite l' v' => exact absurd rfl (huw l' v')
  | restore snap => exact absurd rfl (hres snap)
  | drainDevTo c via ev v => exact visInv_point_drainDevTo hv hcov (hdto c via ev v rfl) l
  | _ => exact vis_keep hv hcov rfl rfl (Or.inl (by simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or])) (by unfold drainedAt; rw [get_snoc_eq]; rfl) rfl rfl

end Gabbro.Core.AB
