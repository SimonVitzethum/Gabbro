module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.RunsBEndsInd
import Mathlib.Data.Finset.Card

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The execution classification of `p_ends` over machine B (assignment K3-W8,
  continuation r4): every event of an execution under hardware satisfying its rows
  is a classified event of context `0` (or a hardware event), by the thread
  classification of `RunsBEndsInd.lean` and the impossibility of spawns; a
  crash-free execution has at most five ticks of context `0` or a nonzero answer
  stands in it, and it asks question `0` at most once.
-/

/-- The classified events of an execution of `p_ends`. -/
def endsBEventForm (e : Ev) : Prop :=
  e = .ask 0 0 ∨ (∃ d rd, e = .tick 0 d rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
  (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧ pc ≤ 10) ∨
  (∃ m, e = .send 0 m 0 false none ∧ m.qid = 0 ∧ m.payload = 0) ∨
  e = .endCtx 0 ∨ e = .crash ∨ (∃ l v, e = .fault l v) ∨
  (∃ cell w, e = .noise cell w) ∨ ∃ l, e = .writeBack l

/-- The thread of context `0` of an execution of `p_ends`, with pairwise indices. -/
theorem pEnds_thread0 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) {x : Execution} (hx : M.execsB p_ends h x) :
    ∃ evs, x.EventsOf 0 evs ∧ evs.Pairwise (fun p q => p.1 < q.1) ∧
      Thread x (M.code p_ends) h 0 (TCtl.init (M.code p_ends) 0) evs := by
  obtain ⟨hEx, -, -, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, -, -, -, -, -, hctxs, -⟩ := hEx
  obtain ⟨evs, hevOf, hcInfo⟩ := hctxs 0
  have hout : (M.decl p_ends).outside 0 = false := pEnds_declB.1 0
  obtain ⟨hth, -, -⟩ := hcInfo.1 hout
  exact ⟨evs, hevOf, hevOf.2.2.imp (fun hd => hwf.hbForward _ _ hd), hth⟩

/-- Execution classification of `p_ends` over B: the classified event forms, and for
    a crash-free execution at most five ticks or a nonzero answer, and at most one
    ask. -/
theorem pEnds_b_class {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) {x : Execution} (hx : M.execsB p_ends h x) :
    (∀ i e, x.event i = some e → endsBEventForm e) ∧
      ((∀ i, x.event i ≠ some .crash) → x.actsOf 0 ≤ 5 ∨ endsBadRecv x) ∧
      ((∀ i, x.event i ≠ some .crash) →
        x.countEv (fun e => match e with | .ask c q => c == 0 && q == 0 | _ => false) ≤ 1) := by
  have hx' := hx
  obtain ⟨hEx, -, hrecv, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, -, -, -, -, -, hctxs, -⟩ := hEx
  have hout : ∀ c, (M.decl p_ends).outside c = false := pEnds_declB.1
  have hcpu : h.cpuFaults = false := (pEnds_rowsHold_faultfree hE hrows).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlab⟩ :=
    pEnds_declB
  obtain ⟨evs0, hevOf0, hpair0, hth0⟩ := pEnds_thread0 hE hrows hx'
  obtain ⟨hforms0, hticks0, hask0⟩ := thread_ends_class
    (fun pc i hi => pEnds_instr_cases hE hi) (pEnds_entry hE 0) hcpu hth0
    (endsInvX_init (pEnds_entry hE 0) x).1 hpair0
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
        rcases hf with h | ⟨d1, rd1, h⟩ | ⟨cell, w, h⟩ | ⟨m, h⟩ | h | h |
          ⟨m, h, -, -⟩ | ⟨pc, n, cell, w, sc, ds, h, -⟩ <;> cases h
      · obtain ⟨evsc, hevOfc, hcInfo⟩ := hctxs c0
        have hmemc : (s, Ev.spawn c0 c' d) ∈ evsc :=
          hevOfc.1 s (.spawn c0 c' d) hs (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨s', c00, d0, hs', hhb, -⟩ :=
          (hcInfo.1 (hout c0)).2.1 hc0 (s, .spawn c0 c' d) hmemc (fun hh => by cases hh)
        exact ih s' (hwf.hbForward s' s hhb) c00 c0 d0 hs'
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi
    by_cases hof : e.ofHw = true
    · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
      · apply Or.inr
        apply Or.inr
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
        apply Or.inr
        exact ⟨_, rfl⟩
    · have hofF : e.ofHw = false := by
        cases h2 : e.ofHw with
        | false => rfl
        | true => exact absurd h2 hof
      by_cases hc0 : e.ctx = 0
      · have hmem : (i, e) ∈ evs0 := hevOf0.1 i e hi (Or.inl ⟨hc0, hofF⟩)
        have hf := hforms0 (i, e) hmem
        rcases hf with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl | rfl |
          ⟨m, rfl, hqid, hpay⟩ | ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨d, rd, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, ?_, ?_⟩)))
          · rw [(hrecv i 0 m hi).1]; exact hlab m.qid
          · exact (hrecv i 0 m hi).2
        · apply Or.inr
          apply Or.inr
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
          exact Or.inl rfl
        · apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          exact Or.inl ⟨m, rfl, hqid, hpay⟩
        · apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          exact Or.inl ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩
      · by_cases hcr : e = .crash
        · rw [hcr]
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          exact Or.inl rfl
        · obtain ⟨evsc, hevOfc, hcInfo⟩ := hctxs e.ctx
          have hmemc : (i, e) ∈ evsc := hevOfc.1 i e hi (Or.inl ⟨rfl, hofF⟩)
          obtain ⟨s, c0, d, hs, -, -⟩ :=
            (hcInfo.1 (hout e.ctx)).2.1 hc0 (i, e) hmemc (fun hh => hcr hh)
          exact absurd hs (hspawn s c0 e.ctx d)
  · intro hcrashfree
    have hnc : ∀ p ∈ evs0, p.2 ≠ .crash :=
      fun p hp hc =>
        hcrashfree p.1 ((hevOf0.2.1 p hp).1.trans (congrArg Option.some hc))
    rcases hticks0 hnc with hticks | hbad
    · refine Or.inl ?_
      have hpot : endsPot (TCtl.init (M.code p_ends) 0) = 5 := by
        simp only [endsPot, TCtl.init, pEnds_entry hE 0, endsPot0]
      rw [hpot] at hticks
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
    · exact Or.inr hbad
  · intro hcrashfree
    have hnc : ∀ p ∈ evs0, p.2 ≠ .crash :=
      fun p hp hc =>
        hcrashfree p.1 ((hevOf0.2.1 p hp).1.trans (congrArg Option.some hc))
    have hask := hask0 hnc
    have hpc2 : (TCtl.init (M.code p_ends) 0).pc = 2 := pEnds_entry hE 0 0
    simp only [hpc2, ↓reduceIte] at hask
    have hle : x.countEv (fun e => match e with | .ask c q => c == 0 && q == 0 | _ => false)
        ≤ askCountOf evs0 := by
      classical
      have hsub : (List.range x.size).filter
          (fun i => (x.event i).any (fun e => match e with
            | .ask c q => c == 0 && q == 0 | _ => false)) ⊆
        (evs0.filter (fun p => match p.2 with
          | .ask c q => c == 0 && q == 0 | _ => false)).map Prod.fst := by
        intro i hi
        have hi2 := (List.mem_filter.mp hi).2
        have hmem : (i, x.event i |>.getD .crash) ∈ evs0 := by
          have hlt : i < x.size := List.mem_range.mp (List.mem_filter.mp hi).1
          have hevi : x.event i ≠ none := by
            intro hh
            rw [hh] at hi2
            simp only [Option.any_none, Bool.false_eq_true] at hi2
          obtain ⟨e, he⟩ : ∃ e, x.event i = some e := by
            cases h2 : x.event i with
            | none => exact absurd h2 hevi
            | some e => exact ⟨e, rfl⟩
          have hdi : (x.event i).getD Ev.crash = e := by rw [he]; rfl
          rw [hdi]
          exact hevOf0.1 i e he (Or.inl ⟨?_, ?_⟩)
          · cases e with
            | ask c q =>
              have hcc : c == 0 && q == 0 = true := by
                rw [he] at hi2
                simpa only [Option.any_some] using hi2
              simp only [Bool.and_eq_true, beq_iff_eq] at hcc
              exact hcc.1
            | _ =>
              rw [he] at hi2
              simp only [Option.any_some] at hi2
              cases hi2
          · cases e with
            | ask c q =>
              have hcc : c == 0 && q == 0 = true := by
                rw [he] at hi2
                simpa only [Option.any_some] using hi2
              simp only [Bool.and_eq_true, beq_iff_eq] at hcc
              have hof : (Ev.ask c q).ofHw = false := rfl
              exact hof
            | _ =>
              rw [he] at hi2
              simp only [Option.any_some] at hi2
              cases hi2
        have hmemf : (i, (x.event i).getD Ev.crash) ∈ evs0.filter (fun p => match p.2 with
            | .ask c q => c == 0 && q == 0 | _ => false) := by
          apply List.mem_filter.mpr
          refine ⟨hmem, ?_⟩
          have hlt : i < x.size := List.mem_range.mp (List.mem_filter.mp hi).1
          have hevi : x.event i ≠ none := by
            intro hh
            rw [hh] at hi2
            simp only [Option.any_none, Bool.false_eq_true] at hi2
          obtain ⟨e, he⟩ : ∃ e, x.event i = some e := by
            cases h2 : x.event i with
            | none => exact absurd h2 hevi
            | some e => exact ⟨e, rfl⟩
          rw [he] at hi2 ⊢
          simpa only [Option.any_some, Option.getD_some] using hi2
        exact List.mem_map.mpr ⟨(i, (x.event i).getD Ev.crash), hmemf, rfl⟩
      have hnodup1 : ((List.range x.size).filter
          (fun i => (x.event i).any (fun e => match e with
            | .ask c q => c == 0 && q == 0 | _ => false))).Nodup :=
        List.nodup_range.filter _
      have hnodup2 : ((evs0.filter (fun p => match p.2 with
          | .ask c q => c == 0 && q == 0 | _ => false)).map Prod.fst).Nodup :=
        (List.Pairwise.map (f := Prod.fst) (fun {p q} (h : p.1 < q.1) => h)
          (hpair0.filter _)).imp (fun h => Nat.ne_of_lt h)
      have hcard : ((List.range x.size).filter
          (fun i => (x.event i).any (fun e => match e with
            | .ask c q => c == 0 && q == 0 | _ => false))).toFinset.card ≤
        ((evs0.filter (fun p => match p.2 with
          | .ask c q => c == 0 && q == 0 | _ => false)).map Prod.fst).toFinset.card :=
        Finset.card_le_card (fun i hi => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hi)))
      rw [List.toFinset_card_of_nodup hnodup1, List.toFinset_card_of_nodup hnodup2] at hcard
      rw [List.length_map] at hcard
      simp only [Execution.countEv, askCountOf, List.length_map]
      exact hcard
    exact hle.trans hask

end Gabbro.Core.Goal.M1.ProbB
