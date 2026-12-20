module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.RunsBTermInd
import Mathlib.Data.Finset.Card

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The execution classification of `p_term` over machine B (assignment K3-W8): every
  event of an execution under hardware satisfying its rows is a classified event of
  context `0` (or a hardware event), by the thread classification of
  `RunsBTermInd.lean`, the impossibility of spawns by strong induction on the spawn
  index, and the hardware event forms; and a crash-free execution has at most
  sixty-five ticks of context `0`.
-/

/-- The classified events of an execution of `p_term`. -/
def termBEventForm (e : Ev) : Prop :=
  e = .ask 0 0 ∨ (∃ d rd, e = .tick 0 d rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
  (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧ pc ≤ 17) ∨
  (∃ shp, e = .endCtx 0 shp) ∨ e = .crash ∨ (∃ l v, e = .fault l v) ∨
  (∃ cell w, e = .noise cell w) ∨ (∃ l, e = .writeBack l) ∨ ∃ l, e = .drainDev l

/-- The thread of context `0` of an execution of `p_term`, with pairwise indices. -/
theorem pTerm_thread0 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_term h) {x : Execution} (hx : M.execsB p_term h x) :
    ∃ evs, x.EventsOf 0 evs ∧ evs.Pairwise (fun p q => p.1 < q.1) ∧
      Thread x (M.code p_term) h 0 (TCtl.init (M.code p_term) 0) evs := by
  obtain ⟨hEx, -, -, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hEx
  obtain ⟨evs, hevOf, hcInfo⟩ := hctxs 0
  have hout : (M.decl p_term).outside 0 = false := pTerm_declB.1 0
  obtain ⟨hth, -, -⟩ := hcInfo.1 hout
  exact ⟨evs, hevOf, hevOf.2.2.imp (fun hd => hwf.hbForward _ _ hd), hth⟩

/-- Execution classification of `p_term` over B: the classified event forms, and at
    most sixty-five ticks of context `0` in a crash-free execution. -/
theorem pTerm_b_class {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_term h) {x : Execution} (hx : M.execsB p_term h x) :
    (∀ i e, x.event i = some e → termBEventForm e) ∧
      ((∀ i, x.event i ≠ some .crash) → x.actsOf 0 ≤ 65) := by
  have hx' := hx
  obtain ⟨hEx, -, hrecv, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hEx
  have hout : ∀ c, (M.decl p_term).outside c = false := pTerm_declB.1
  have hcpu : h.cpuFaults = false := (pTerm_rowsHold_faultfree hE hrows).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hlab⟩ := pTerm_declB
  obtain ⟨evs0, hevOf0, hpair0, hth0⟩ := pTerm_thread0 hE hrows hx'
  obtain ⟨hforms0, hticks0⟩ := thread_term_class
    (fun pc i hi => pTerm_instr_cases hE hi) (pTerm_entry hE 0) hcpu hth0
    (termInv_init (pTerm_entry hE 0)).1 hpair0
  have hspawn : ∀ s c0 c' d, x.event s ≠ some (.spawn c0 c' d) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro c0 c' d hs
      by_cases hc0 : c0 = 0
      · subst hc0
        have hmem : (s, Ev.spawn 0 c' d) ∈ evs0 :=
          hevOf0.1 s (.spawn 0 c' d) hs (Or.inl ⟨rfl, rfl⟩)
        have hf := hforms0 (s, .spawn 0 c' d) hmem
        rcases hf with h | ⟨d1, rd1, h⟩ | ⟨cell, w, h⟩ | ⟨m, h⟩ | h | ⟨shp, h⟩ |
          ⟨pc, n, cell, w, sc, ds, h, -⟩ <;> cases h
      · obtain ⟨evsc, hevOfc, hcInfo⟩ := hctxs c0
        have hmemc : (s, Ev.spawn c0 c' d) ∈ evsc :=
          hevOfc.1 s (.spawn c0 c' d) hs (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨s', c00, d0, hs', hhb, -⟩ :=
          (hcInfo.1 (hout c0)).2.1 hc0 (s, .spawn c0 c' d) hmemc (fun hh => by cases hh)
        exact ih s' (hwf.hbForward s' s hhb) c00 c0 d0 hs'
  refine ⟨?_, ?_⟩
  · intro i e hi
    by_cases hof : e.ofHw = true
    · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        exact Or.inl rfl
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        exact Or.inl ⟨_, _, rfl⟩
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        exact Or.inl ⟨_, _, rfl⟩
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        exact Or.inl ⟨_, rfl⟩
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        exact ⟨_, rfl⟩
    · have hofF : e.ofHw = false := by
        cases h2 : e.ofHw with
        | false => rfl
        | true => exact absurd h2 hof
      by_cases hc0 : e.ctx = 0
      · have hmem : (i, e) ∈ evs0 := hevOf0.1 i e hi (Or.inl ⟨hc0, hofF⟩)
        have hf := hforms0 (i, e) hmem
        rcases hf with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl | ⟨shp, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨d, rd, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, ?_, ?_⟩)))
          · rw [(hrecv i 0 m hi).1]; exact hlab m.qid
          · exact (hrecv i 0 m hi).2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨shp, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl,
            hpc⟩))))
      · by_cases hcr : e = .crash
        · rw [hcr]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · obtain ⟨evsc, hevOfc, hcInfo⟩ := hctxs e.ctx
          have hmemc : (i, e) ∈ evsc := hevOfc.1 i e hi (Or.inl ⟨rfl, hofF⟩)
          obtain ⟨s, c0, d, hs, -, -⟩ :=
            (hcInfo.1 (hout e.ctx)).2.1 hc0 (i, e) hmemc (fun hh => hcr hh)
          exact absurd hs (hspawn s c0 e.ctx d)
  · intro hcrashfree
    have hnc : ∀ p ∈ evs0, p.2 ≠ .crash :=
      fun p hp hc =>
        hcrashfree p.1 ((hevOf0.2.1 p hp).1.trans (congrArg Option.some hc))
    have hticks : ticksOf evs0 ≤ 65 := by
      have ht2 := hticks0 hnc
      rwa [(termInv_init (pTerm_entry hE 0)).2] at ht2
    have hle : x.actsOf 0 ≤ ticksOf evs0 := by
      classical
      have hsub : (List.range x.size).filter
            (fun i => decide (∃ d rd, x.event i = some (.tick 0 d rd))) ⊆
          (evs0.filter (fun p => match p.2 with | .tick c _ _ => c == 0 | _ => false)).map
            Prod.fst := by
        intro i hi
        have hitick : ∃ d rd, x.event i = some (.tick 0 d rd) := by
          simpa only [decide_eq_true_eq] using (List.mem_filter.mp hi).2
        obtain ⟨d, rd, hd⟩ := hitick
        apply List.mem_map.mpr
        exact ⟨(i, .tick 0 d rd), List.mem_filter.mpr
          ⟨hevOf0.1 i (.tick 0 d rd) hd (Or.inl ⟨rfl, rfl⟩), rfl⟩, rfl⟩
      have hnodup1 : ((List.range x.size).filter
          (fun i => decide (∃ d rd, x.event i = some (.tick 0 d rd)))).Nodup :=
        List.nodup_range.filter _
      have hnodup2 : ((evs0.filter (fun p => match p.2 with
          | .tick c _ _ => c == 0 | _ => false)).map Prod.fst).Nodup :=
        (List.Pairwise.map (f := Prod.fst) (fun {p q} (h : p.1 < q.1) => h)
          (hpair0.filter _)).imp (fun h => Nat.ne_of_lt h)
      have hcard : ((List.range x.size).filter
            (fun i => decide (∃ d rd, x.event i = some (.tick 0 d rd)))).toFinset.card ≤
          ((evs0.filter (fun p => match p.2 with | .tick c _ _ => c == 0 | _ => false)).map
            Prod.fst).toFinset.card :=
        Finset.card_le_card (fun i hi => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hi)))
      rw [List.toFinset_card_of_nodup hnodup1, List.toFinset_card_of_nodup hnodup2] at hcard
      rw [List.length_map] at hcard
      simp only [Execution.actsOf, ticksOf, List.length_map]
      exact hcard
    exact hle.trans hticks

end Gabbro.Core.Goal.M1.ProbB
