module

public import Core.Trusted.Proofs.K3.M1.Inout4.TransferB
public import Core.Trusted.Proofs.K3.B.PortableB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Assembly of the appended execution at the ask-once family over B (assignment
  K3-W2b r4): an execution built by appending built events to the event list of an
  execution of the family is again an execution of it, it extends the original, and
  its appended events contain no crash, fault or register fault. Happens-before on
  the prefix is preserved from the original. The `p0` original is
  `Proofs/K3/PG/AssemblyB.lean` and its family version `FamB5/AssemblyF1B.lean`.
-/

/-- A classified event of the family is no allocation. -/
theorem bformInout_not_alloc {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c b s g o l : Nat} {kk : CellKind} {p du : Nat} {ly : Nat → Option (Nat × Nat)}
    (heq : e = .alloc c b s g o l kk p du ly) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ <;> cases heq

/-- A classified event of the family is no lock wait. -/
theorem bformInout_not_lockWait {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c l : Nat} (heq : e = .lockWait c l) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l0, rfl⟩ <;> cases heq

/-- A classified event of the family is no lock acquire. -/
theorem bformInout_not_lockAcquire {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c l r : Nat} (heq : e = .lockAcquire c l r) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l0, rfl⟩ <;> cases heq

/-- A classified event of the family is no join. -/
theorem bformInout_not_join {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c c' : Nat} (heq : e = .join c c') : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ <;> cases heq

/-- A classified event of the family that is no crash is a non-hardware event of
    context `0`. -/
theorem ctx0_of_bformInout_ne {base : Nat} {e : Ev} (h : BEventFormInout base e)
    (hne : e ≠ .crash) : e.ctx = 0 ∧ e.ofHw = false := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (hne hcase).elim
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The crash pairs of a list of classified events of the family are pairwise in
    happens-before. -/
theorem crashPairs_pairwise_inout {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {base : Nat} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, BEventFormInout base e) →
      (crashPairs pre.length evs).Pairwise
        (fun p q => Hb (Execution.ofList (pre ++ evs) dom dur) p.1 q.1) := by
  intro pre evs
  induction evs generalizing pre with
  | nil =>
    intro _
    exact List.Pairwise.nil
  | cons e evs ih =>
    intro hforms
    have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
    by_cases hcrash : e = .crash
    · subst hcrash
      have hbeq : (match (.crash : Ev) with | .crash => true | _ => false) = true := rfl
      have ih' := ih (pre := pre ++ [.crash]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (.crash :: evs) =
          (pre.length, .crash) :: crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, ite_true]
      rw [hfilter]
      apply List.Pairwise.cons
      · intro p hp
        obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
        obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
        have hcrashP : p.2 = .crash := match_crash_eq_true_pg.mp hpBeq
        rw [hcrashP] at hk
        have hevHead : (pre ++ .crash :: evs)[pre.length]? = some .crash := by
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem?_cons_zero]
        have hevP : (pre ++ .crash :: evs)[p.1]? = some .crash := by
          rw [hik, List.getElem?_append_right (by omega)]
          have hsub : pre.length + 1 + k - pre.length = k + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact hk
        exact hb_crash_left_pg (by omega) hevHead ⟨.crash, hevP⟩
      · exact ih'
    · have hbeq : (match e with | .crash => true | _ => false) = false := by
        rcases hformE with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd hcase hcrash
        · rfl
        · rfl
        · rfl
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) =
          crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, Bool.false_eq_true,
          ite_false]
      rw [hfilter]
      exact ih'

/-- The crash events of an execution from classified events of the family are the
    events of any other context. -/
theorem eventsOf_ne_inout {base : Nat} {evs : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {c : Ctx} (hc : c ≠ 0)
    (hforms : ∀ e ∈ evs, BEventFormInout base e) :
    (Execution.ofList evs dom dur).EventsOf c (crashPairs 0 evs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi' : evs[i]? = some e := hi
    have hform := hforms e (List.mem_of_getElem? hi')
    rcases hdisj with ⟨hctx, -⟩ | hcrash
    · have hctx0 := ctx0_of_bformInout_ne hform (by
        intro hcr
        subst hcr
        rw [hctx] at hc
        exact hc rfl)
      exact (hc (hctx0.1.trans hctx).symm).elim
    · subst hcrash
      exact List.mem_filter.mpr ⟨mem_idxList.mpr ⟨i, by omega, hi'⟩, rfl⟩
  · intro p hp
    obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
    obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
    have hcrash : p.2 = .crash := match_crash_eq_true_pg.mp hpBeq
    refine ⟨?_, Or.inr hcrash⟩
    show (Execution.ofList evs dom dur).event p.1 = some p.2
    rw [hik]
    simp only [Nat.zero_add, ofList_event]
    exact hk
  · exact crashPairs_pairwise_inout (pre := ([] : List Ev)) (evs := evs) hforms

/-- A context other than `0` does nothing but crash in an execution from classified
    events of the family. -/
theorem thread_crashPairs_inout {code : Code} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {hw : Hw} {base : Nat} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, BEventFormInout base e) →
      ∀ (t : TCtl) (c : Ctx),
      Thread (Execution.ofList (pre ++ evs) dom dur) code hw c t
        (crashPairs pre.length evs) := by
  intro pre evs
  induction evs generalizing pre with
  | nil =>
    intro _ t _
    exact Thread.done t
  | cons e evs ih =>
    intro hforms t c
    have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
    by_cases hcrash : e = .crash
    · subst hcrash
      have hbeq : (match (.crash : Ev) with | .crash => true | _ => false) = true := rfl
      have ih' := ih (pre := pre ++ [.crash]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) (TCtl.init code c) c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (.crash :: evs) =
          (pre.length, .crash) :: crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, ite_true]
      show Thread (Execution.ofList (pre ++ .crash :: evs) dom dur) code hw c t
        (crashPairs pre.length (.crash :: evs))
      rw [hfilter]
      exact Thread.crash ih'
    · have hbeq : (match e with | .crash => true | _ => false) = false := by
        rcases hformE with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd hcase hcrash
        · rfl
        · rfl
        · rfl
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) t c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) =
          crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, Bool.false_eq_true,
          ite_false]
      show Thread (Execution.ofList (pre ++ e :: evs) dom dur) code hw c t
        (crashPairs pre.length (e :: evs))
      rw [hfilter]
      exact ih'

/-- The assembled appended execution. -/
theorem inout_execsB_append {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    {y : Execution} (hyE : M.execsB txt h y) {tail : List Ev}
    (htail : ∀ e ∈ tail, YEvFormInout e) (htailnc : ∀ e ∈ tail, e ≠ .crash)
    {evs0 : List (Nat × Ev)} (hEvOf0 : y.EventsOf 0 evs0)
    (hth : Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
      (M.code txt) h 0 (TCtl.init (M.code txt) 0)
      (evs0 ++ idxList (evList y).length tail)) :
    M.execsB txt h (Execution.ofList (evList y ++ tail) (M.initDom txt) none) ∧
    y.Extends (Execution.ofList (evList y ++ tail) (M.initDom txt) none) ∧
    (∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event
        i ≠ some (.glitch c' pc r v hh)) ∧
    (Execution.ofList (evList y ++ tail) (M.initDom txt) none).size =
      y.size + tail.length := by
  have hcls : ∀ i e, y.event i = some e → BEventFormInout base e :=
    b_class_inout F hrows hyE
  have hformsZ : ∀ e ∈ evList y ++ tail, BEventFormInout base e :=
    fun e he => (List.mem_append.mp he).elim
      (fun hh => by
        obtain ⟨i, -, hi⟩ := mem_evList hyE.1.1 hh
        exact hcls i e hi)
      (fun hh => yFormInout_to_bform (htail e hh))
  obtain ⟨hExec, hDurY, hRecvY, -, hFaultValY, -⟩ := hyE
  obtain ⟨hWF, hDom0, -, hFaultY, hCrashY, -, hNoiseY, hWbY, -, hHoffY⟩ := hExec
  set dom0 := M.initDom txt with hdom0def
  have hlen : (evList y).length = y.size := length_evList hWF
  have hsizeZ : (Execution.ofList (evList y ++ tail) (M.initDom txt) none).size =
      y.size + tail.length := by
    rw [ofList_size, List.length_append, length_evList hWF]
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event k = y.event k :=
    fun k hk => ofList_append_event hWF tail hk
  have hltOfMem : ∀ p ∈ evs0, p.1 < y.size := by
    intro p hp
    have hevp := (hEvOf0.2.1 p hp).1
    exact (hWF.domain p.1).mp (by rw [hevp]; exact Option.isSome_some)
  have hEvOfZ : (Execution.ofList (evList y ++ tail) (M.initDom txt) none).EventsOf 0
      (evs0 ++ idxList (evList y).length tail) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i e hi hdisj
      by_cases hi2 : i < y.size
      · have hiy : y.event i = some e := by
          rw [← hevZ i hi2]
          exact hi
        exact List.mem_append_left _ (hEvOf0.1 i e hiy hdisj)
      · have hi' : (evList y ++ tail)[i]? = some e := hi
        have hk : tail[i - (evList y).length]? = some e := by
          rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
          exact hi'
        exact List.mem_append_right _ (mem_idxList.mpr ⟨i - (evList y).length,
          by omega, hk⟩)
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨hev, hcond⟩ := hEvOf0.2.1 p hp
        refine ⟨?_, hcond⟩
        rw [hevZ p.1 (hltOfMem p hp)]
        exact hev
      · obtain ⟨k, hik, hk⟩ := mem_idxList.mp hp
        have hform : YEvFormInout p.2 := htail p.2 (List.mem_of_getElem? hk)
        refine ⟨?_, ?_⟩
        · show (Execution.ofList (evList y ++ tail) dom0 none).event p.1 = some p.2
          rw [hik, ofList_event, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          exact hk
        · have hne : p.2 ≠ .crash := htailnc p.2 (List.mem_of_getElem? hk)
          exact Or.inl (ctx0_of_yFormInout_ne hform hne)
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact hEvOf0.2.2.imp_of_mem (fun {p} {q} hp hq hHb =>
          (hb_append_iff_inout hWF hcls hHoffY dom0 tail (hltOfMem p hp)
            (hltOfMem q hq)).mpr hHb)
      · refine List.Pairwise.imp_of_mem (fun {p} {q} hp hq hlt => ?_) ?_
        · obtain ⟨k, hik, hk⟩ := mem_idxList.mp hp
          obtain ⟨k', hik', hk'⟩ := mem_idxList.mp hq
          have hevp : (evList y ++ tail)[p.1]? = some p.2 := by
            rw [hik, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            exact hk
          have hevq : (evList y ++ tail)[q.1]? = some q.2 := by
            rw [hik', List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            exact hk'
          have hformp : YEvFormInout p.2 := htail p.2 (List.mem_of_getElem? hk)
          have hformq : YEvFormInout q.2 := htail q.2 (List.mem_of_getElem? hk')
          by_cases hcrp : p.2 = .crash
          · rw [hcrp] at hevp
            exact hb_crash_left_pg hlt hevp ⟨q.2, hevq⟩
          · by_cases hcrq : q.2 = .crash
            · rw [hcrq] at hevq
              exact hb_crash_right_pg hlt ⟨p.2, hevp⟩ hevq
            · obtain ⟨hctxp, hofp⟩ := ctx0_of_yFormInout_ne hformp hcrp
              obtain ⟨hctxq, hofq⟩ := ctx0_of_yFormInout_ne hformq hcrq
              exact Hb.po ⟨hlt, p.2, q.2, hevp, hevq, by rw [hctxp, hctxq], hofp, hofq⟩
        · exact idxList_pairwise_lt
      · intro p hp q hq
        obtain ⟨k', hik', hk'⟩ := mem_idxList.mp hq
        have hlt : p.1 < q.1 := by
          have hp1 := hltOfMem p hp
          omega
        have hevp : (evList y ++ tail)[p.1]? = some p.2 := by
          have hev := (hEvOf0.2.1 p hp).1
          have h2 : (Execution.ofList (evList y ++ tail) dom0 none).event p.1 =
              some p.2 := by
            rw [hevZ p.1 (hltOfMem p hp)]
            exact hev
          exact h2
        have hevq : (evList y ++ tail)[q.1]? = some q.2 := by
          rw [hik', List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          exact hk'
        have hformq : YEvFormInout q.2 := htail q.2 (List.mem_of_getElem? hk')
        by_cases hcrp : p.2 = .crash
        · rw [hcrp] at hevp
          exact hb_crash_left_pg hlt hevp ⟨q.2, hevq⟩
        · by_cases hcrq : q.2 = .crash
          · rw [hcrq] at hevq
            exact hb_crash_right_pg hlt ⟨p.2, hevp⟩ hevq
          · obtain ⟨hctxq, hofq⟩ := ctx0_of_yFormInout_ne hformq hcrq
            have hcondp := (hEvOf0.2.1 p hp).2
            rcases hcondp with ⟨hctxp, hofp⟩ | hcrp2
            · exact Hb.po ⟨hlt, p.2, q.2, hevp, hevq, by rw [hctxp, hctxq], hofp, hofq⟩
            · exact (hcrp hcrp2).elim
  have hpre : ∀ (c : Ctx) (j : Nat) (c₀ : Ctx) (hs : List Handle) (l : List (Nat × Ev)),
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event j =
        some (.preempt c₀ c hs) → ∀ p ∈ l, j < p.1 →
      (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
        (Execution.ofList (evList y ++ tail) dom0 none).event k = some .crash := by
    intro c j c₀ hs l hj
    exact (bformInout_not_preempt (hformsZ _ (List.mem_of_getElem? hj)) rfl).elim
  have hpre2 : ∀ (c : Ctx) (j : Nat) (c₀ : Ctx) (hs : List Handle) (l : List (Nat × Ev)),
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event j =
        some (.preempt c₀ c hs) → ∀ p ∈ l, p.1 < j →
      (∀ q ∈ l, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
      (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
        ∃ pc r v hh, p.2 = .glitch c pc r v hh :=
    fun c j c₀ hs l hj => (bformInout_not_preempt (hformsZ _ (List.mem_of_getElem? hj))
      rfl).elim
  have hCrashZ : ∀ i, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event
      i = some .crash → h.crashes = true := by
    intro i hi
    have hi' : (evList y ++ tail)[i]? = some .crash := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some .crash := by
        rw [← hevZ i hi2]
        exact hi
      exact hCrashY i hiy
    · have hk : tail[i - (evList y).length]? = some .crash := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact (htailnc .crash (List.mem_of_getElem? hk) rfl).elim
  have hFaultZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom txt)
      none).event i = some (.fault l v) → h.faults = true := by
    intro i l v hi
    have hi' : (evList y ++ tail)[i]? = some (.fault l v) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultY i l v hiy
    · have hk : tail[i - (evList y).length]? = some (.fault l v) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact (yFormInout_not_fault (htail _ (List.mem_of_getElem? hk)) rfl).elim
  have hFaultValZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom txt)
      none).event i = some (.fault l v) → v < 2 ^ 64 := by
    intro i l v hi
    have hi' : (evList y ++ tail)[i]? = some (.fault l v) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultValY i l v hiy
    · have hk : tail[i - (evList y).length]? = some (.fault l v) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact (yFormInout_not_fault (htail _ (List.mem_of_getElem? hk)) rfl).elim
  have hNoiseZ : ∀ i cell w,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i =
        some (.noise cell w) → h.outsideTouches cell = true := by
    intro i cell w hi
    have hi' : (evList y ++ tail)[i]? = some (.noise cell w) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.noise cell w) := by
        rw [← hevZ i hi2]
        exact hi
      exact hNoiseY i cell w hiy
    · have hk : tail[i - (evList y).length]? = some (.noise cell w) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨vv, hcase, -⟩ | ⟨dd, _rd, hcase⟩ |
        ⟨cell', w', hcase⟩ <;> cases hcase
  have hWbZ : ∀ i l, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event
      i = some (.writeBack l) → h.crashes = true := by
    intro i l hi
    have hi' : (evList y ++ tail)[i]? = some (.writeBack l) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.writeBack l) := by
        rw [← hevZ i hi2]
        exact hi
      exact hWbY i l hiy
    · have hk : tail[i - (evList y).length]? = some (.writeBack l) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨vv, hcase, -⟩ | ⟨dd, _rd, hcase⟩ |
        ⟨cell', w', hcase⟩ <;> cases hcase
  have hDurZ : (Execution.ofList (evList y ++ tail) (M.initDom txt) none).durRegion =
      durableOfText txt := F.durableF.symm
  have hRecvZ : ∀ i c m,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i =
        some (.recv c m) → m.label = labelOfText txt m.qid ∧ m.payload < 2 ^ 64 := by
    intro i c m hi
    have hi' : (evList y ++ tail)[i]? = some (.recv c m) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.recv c m) := by
        rw [← hevZ i hi2]
        exact hi
      exact hRecvY i c m hiy
    · have hk : tail[i - (evList y).length]? = some (.recv c m) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨vv, hcase, -⟩ | ⟨dd, _rd, hcase⟩ |
        ⟨cell', w', hcase⟩ <;> cases hcase
  have hExtendsZ : y.Extends (Execution.ofList (evList y ++ tail) (M.initDom txt)
      none) := by
    refine ⟨?_, hDom0.symm, fun i hi => hevZ i hi, fun i j hi hj => ?_⟩
    · rw [hsizeZ]
      exact Nat.le_add_right _ _
    · refine ⟨po_append_iff hWF tail hi hj, ?_⟩
      show canonicalHandoff
          (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i j ↔
        y.handoff i j
      rw [hHoffY]
      exact canonical_append_iff hWF tail hi hj
  have hNoBadZ : ∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event
        i ≠ some (.glitch c' pc r v hh) := by
    intro i hi
    have htailmem : ∀ {e : Ev},
        (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i = some e →
        e ∈ tail := by
      intro e hev
      have hlt : i < (evList y ++ tail).length := by
        have hz := ofList_wellFormed_any (evs := evList y ++ tail)
          (dom := M.initDom txt) (dur := none)
        have hdi := (hz.domain i).mp (by rw [hev]; exact Option.isSome_some)
        rwa [ofList_size] at hdi
      have hk : tail[i - (evList y).length]? = some e := by
        have h2 : (evList y ++ tail)[i]? = some e := hev
        rwa [List.getElem?_append_right (by rw [hlen]; exact hi)] at h2
      exact List.mem_of_getElem? hk
    refine ⟨fun hc => (htailnc _ (htailmem hc) rfl).elim, fun l v hc => ?_,
      fun c' pc r v hh hc => ?_⟩
    · exact yFormInout_not_fault (htail _ (htailmem hc)) rfl
    · have hform := htail _ (htailmem hc)
      rcases hform with hcase | ⟨vv, hcase, -⟩ | ⟨dd, _rd, hcase⟩ |
        ⟨cell', w', hcase⟩ <;> cases hcase
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event k =
        some (.alloc c b s g o l kk p du ly) → False :=
    fun hk => bformInout_not_alloc (hformsZ _ (List.mem_of_getElem? hk)) rfl
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event k =
        some (.access hh e a d) → False :=
    fun hk => bformInout_not_access (hformsZ _ (List.mem_of_getElem? hk)) rfl
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event k =
        some (.lockWait c l) → False :=
    fun hk => bformInout_not_lockWait (hformsZ _ (List.mem_of_getElem? hk)) rfl
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event k =
        some (.join c c') → False :=
    fun hk => bformInout_not_join (hformsZ _ (List.mem_of_getElem? hk)) rfl
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event k =
        some (.lockAcquire c l r) → False :=
    fun hk => bformInout_not_lockAcquire (hformsZ _ (List.mem_of_getElem? hk)) rfl
  have hwfZ := ofList_wellFormed_any (evs := evList y ++ tail)
    (dom := M.initDom txt) (dur := none)
  have hruntimeZ : Runtime (Execution.ofList (evList y ++ tail) (M.initDom txt)
      none) := by
    refine ⟨⟨fun a b s g o l k p hc => by
        obtain ⟨c, du, ly, ha⟩ := hc
        exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
      by obtain ⟨c, du, ly, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
      fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ _ ha _ =>
        (hnoAlloc ha).elim,
      ?_, fun j hh e a d w hj => (hnoAcc hj).elim,
      fun i j c c' l r r' hi => (hnoAcq hi).elim,
      fun j hh e a d hj => (hnoAcc hj).elim,
      ?_, fun i j c c' l hi => (hnoWait hi).elim,
      fun w₁ w₂ a₂ c₁ c₂ l r₂ hw1 => (hnoWait hw1).elim,
      ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
        fun i j hi _ _ => by
          obtain ⟨hh, e, a, d, ha, -⟩ := hi
          exact (hnoAcc ha).elim,
        fun i j hi _ h => by
          obtain ⟨hh, e, a, d, ha, -⟩ := hi
          exact (hnoAcc ha).elim,
        fun j hh e a d w v hj => (hnoAcc hj).elim⟩,
      fun j c c' hj => (hnoJoin hj).elim,
      fun a c l r ha => (hnoAcq ha).elim,
      fun w₁ w₂ c l hw1 => (hnoWait hw1).elim⟩
    · intro j hh e a d i hj
      exact (hnoAcc hj).elim
    · intro k i hk hik hikne
      by_cases hlt : i < k
      · exact Or.inl (hwfZ.crashIn k i hk hlt)
      · have hgt : k < i := by omega
        have hik' : i < (evList y ++ tail).length := hik
        refine Or.inr (hwfZ.crashOut k i hk ⟨(evList y ++ tail)[i]'hik', ?_⟩ hgt)
        rw [ofList_event]
        exact List.getElem?_eq_getElem hik'
  have hmcaZ : h.mca = true →
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).MultiCopyAtomic
        (M.decl txt).outside := by
    intro _
    refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
      fun i j k h1 h2 => Nat.lt_trans h1 h2, ?_, ?_, ?_, ?_⟩
    · intro i j hi _
      obtain ⟨hh, e, a, d, ha, -⟩ := hi
      exact (hnoAcc ha).elim
    · intro i j hi _
      obtain ⟨hh, e, a, d, ha, -⟩ := hi
      exact (hnoAcc ha).elim
    · intro j hh e a d w v hj
      exact (hnoAcc hj).elim
    · intro j hh e a d v hj
      exact (hnoAcc hj).elim
  refine ⟨⟨⟨ofList_wellFormed_any, rfl, hruntimeZ, hFaultZ, hCrashZ, hmcaZ, hNoiseZ,
      hWbZ, ?_, rfl⟩, hDurZ, hRecvZ,
      fun i hh e a d hi _ => (bformInout_not_access (hformsZ _ (List.mem_of_getElem?
        hi)) rfl).elim, hFaultValZ,
      fun i c b s g o l kk p du ly hi =>
        (bformInout_not_alloc (hformsZ _ (List.mem_of_getElem? hi)) rfl).elim⟩,
    hExtendsZ, hNoBadZ, hsizeZ⟩
  intro c
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨evs0 ++ idxList (evList y).length tail, hEvOfZ,
      fun _ => ⟨hth, fun hne => absurd rfl hne,
        fun j c₀ hs hj => hpre 0 j c₀ hs (evs0 ++ idxList (evList y).length tail) hj,
        fun j c₀ hs hj => hpre2 0 j c₀ hs (evs0 ++ idxList (evList y).length tail) hj⟩,
      fun ht => absurd ht (by rw [F.outsideF 0]; exact Bool.false_ne_true)⟩
  · refine ⟨crashPairs 0 (evList y ++ tail), eventsOf_ne_inout hc0 hformsZ,
      fun _ => ⟨thread_crashPairs_inout (pre := ([] : List Ev))
          (evs := evList y ++ tail) hformsZ (TCtl.init (M.code txt) c) c, ?_,
        fun j c₀ hs hj => hpre c j c₀ hs (crashPairs 0 (evList y ++ tail)) hj,
        fun j c₀ hs hj => hpre2 c j c₀ hs (crashPairs 0 (evList y ++ tail)) hj⟩,
      fun ht => absurd ht (by rw [F.outsideF c]; exact Bool.false_ne_true)⟩
    intro _ p hp hne
    obtain ⟨-, hpBeq⟩ := List.mem_filter.mp hp
    exact (hne (match_crash_eq_true_pg.mp hpBeq)).elim

end Gabbro.Core.Goal.M1.Inout
