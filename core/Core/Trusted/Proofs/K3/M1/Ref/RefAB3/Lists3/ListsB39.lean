module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB38
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The `ErasesOrdered` refutation (index `32`) on `rB12`: context
  `0`'s store through the allocated handle at `12` and context
  `1`'s erasure of the empty handle at `15` are unordered.
-/

/-- No other context has events in the erasure-ordered execution. -/
theorem heventsEraseOther {c : Nat} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    xEraseB12.EventsOf c [] := by
  refine ⟨?_, ?_, List.Pairwise.nil⟩
  · intro i e hi hdisj
    have hc := evsEraseB12_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [allocEv16, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [allocEv16, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [spawnEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [storeEvB12, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [storeEvB12, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [eraseEvB12, Ev.ctx] at hctx
        exact absurd hctx.symm hc1
      · simp only [eraseEvB12, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc1
      · simp only [tickEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc1
      · simp only [touchEvB11, reduceCtorEq] at hcrash
  · intro p hp
    exact (List.not_mem_nil hp).elim

/-- NV:230 index `32` (`ErasesOrdered`): the store at `12` and the
    erasure at `15` share the cell's base and generation but are
    unordered. -/
theorem k3m1_nv230_j32 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB12 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 32 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _,
      htcellE, _, hmcaE, hholds⟩ :=
    refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by rw [hdurE]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by rw [htouchE]
  have tcell : ∀ d, h.timingCell d = 0 := fun d => by rw [htcellE]
  have hrow : ∀ i ∈ rowsOfText rB12, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText rB12 = [] := by
      show rowsOfText (printTextOf rB12D rB12S) = []
      rw [rowsOfText_printTextOf rB12_declPrintable rB12_textOk rB12_ne]
      simp only [rB12D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText rB12 = 0 := by
    show osOfText (printTextOf rB12D rB12S) = 0
    rw [osOfText_printTextOf rB12_declPrintable rB12_textOk rB12_ne]
    rfl
  have hrowsH : M.rowsHold rB12 h :=
    rowsHold_printHeader hE rB12_declPrintable rB12_textOk rB12_ne hplat hblind
      hholds hrow hos
  have hdoms : ∀ c, M.initDom rB12 c = 0 := by
    intro c
    show domainsOfText rB12 c = 0
    rw [show rB12 = printTextOf rB12D rB12S from rfl,
      domainsOfText_printTextOf rB12_declPrintable rB12_textOk rB12_ne]
    rfl
  have hdurable : durableOfText rB12 = none := by
    rw [show rB12 = printTextOf rB12D rB12S from rfl,
      durableOfText_printTextOf rB12_declPrintable rB12_textOk rB12_ne]
    rfl
  have houtall : ∀ c, (M.decl rB12).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf rB12D rB12S)).outside c = false
    rw [decl_outside_printTextOf rB12_declPrintable rB12_textOk rB12_ne]
    rfl
  have hruntime : Runtime xEraseB12 :=
    runtime_of_classified_alloc_access ofList_wellFormed_any
      (fun hi => eraseB12_no_crash hi) (fun hi => eraseB12_no_lockWait hi)
      (fun hi => eraseB12_no_join hi) (fun hi => eraseB12_no_lockAcquire hi)
      (fun hi => by
        obtain ⟨h1, h2, h3⟩ := eraseB12_allocEv hi
        have h512 := pow64_ge_512
        exact ⟨h1, by omega, by omega⟩)
      (fun hi => ⟨(eraseB12_accessEv hi).1, (eraseB12_accessEv hi).2.1⟩)
  have hthread0 : Thread xEraseB12 (M.code rB12) h 0 (TCtl.init (M.code rB12) 0)
      ((idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
          spawnEvB11, tickEvN, touchEvN]) ++
        (idxFrom 12 [storeEvB12, tickEvN, touchEvN])) :=
    threadEraseB12_0 hE hdur htouch tcell
  have hthread1 : Thread xEraseB12 (M.code rB12) h 1 (TCtl.init (M.code rB12) 1)
      (idxFrom 15 [eraseEvB12, tickEvB11, touchEvB11]) :=
    threadEraseB12_1 hE hdur htouch tcell
  have hexecs : M.execsB rB12 h xEraseB12 := by
    refine ⟨⟨ofList_wellFormed_any, ?_, hruntime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · funext c
      show (0 : Nat) = M.initDom rB12 c
      exact (hdoms c).symm
    · intro i l v hi
      exact (eraseB12_no_fault hi).elim
    · intro i hi
      exact (eraseB12_no_crash hi).elim
    · intro hm
      rw [hmcaE] at hm
      cases hm
    · intro i cell w hi
      exact (eraseB12_no_noise hi).elim
    · intro i l hi
      exact (eraseB12_no_writeBack hi).elim
    · intro i l hi
      exact (eraseB12_no_drainDev hi).elim
    · intro i hh e hi
      exact (eraseB12_no_devWrite hi).elim
    · intro c
      by_cases hc0 : c = 0
      · subst hc0
        refine ⟨(idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN,
            touchEvN, tickEvN, touchEvN, spawnEvB11, tickEvN, touchEvN]) ++
          (idxFrom 12 [storeEvB12, tickEvN, touchEvN]), heventsErase0, ?_, ?_⟩
        · intro _
          refine ⟨hthread0, fun hne => absurd rfl hne, ?_, ?_⟩
          · intro j c₀ hs hj
            exact (eraseB12_no_preempt hj).elim
          · intro j c₀ hs hj
            exact (eraseB12_no_preempt hj).elim
        · intro hout
          rw [houtall 0] at hout
          cases hout
      · by_cases hc1 : c = 1
        · subst hc1
          refine ⟨idxFrom 15 [eraseEvB12, tickEvB11, touchEvB11], heventsErase1, ?_, ?_⟩
          · intro _
            refine ⟨hthread1, ?_, ?_, ?_⟩
            · intro _ p hp _
              obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
              have hj3 : j < 3 := (List.getElem_of_getElem? hj).1
              interval_cases j
              · have he : e = eraseEvB12 := by
                  simpa only [List.getElem?_cons_zero, Option.some.injEq] using hj.symm
                subst he
                refine ⟨9, 0, 0, rfl, Hb.sw (Or.inr (Or.inr (Or.inl
                  ⟨0, 1, 0, eraseEvB12, by omega, rfl, rfl, rfl, rfl⟩))), ?_⟩
                rintro ⟨k, hk, -, -⟩
                exact (eraseB12_no_crash hk).elim
              · have he : e = tickEvB11 := by
                  simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                    Option.some.injEq] using hj.symm
                subst he
                refine ⟨9, 0, 0, rfl, Hb.sw (Or.inr (Or.inr (Or.inl
                  ⟨0, 1, 0, tickEvB11, by omega, rfl, rfl, rfl, rfl⟩))), ?_⟩
                rintro ⟨k, hk, -, -⟩
                exact (eraseB12_no_crash hk).elim
              · have he : e = touchEvB11 := by
                  simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                    Option.some.injEq] using hj.symm
                subst he
                refine ⟨9, 0, 0, rfl, Hb.sw (Or.inr (Or.inr (Or.inl
                  ⟨0, 1, 0, touchEvB11, by omega, rfl, rfl, rfl, rfl⟩))), ?_⟩
                rintro ⟨k, hk, -, -⟩
                exact (eraseB12_no_crash hk).elim
            · intro j c₀ hs hj
              exact (eraseB12_no_preempt hj).elim
            · intro j c₀ hs hj
              exact (eraseB12_no_preempt hj).elim
          · intro hout
            rw [houtall 1] at hout
            cases hout
        · refine ⟨[], heventsEraseOther hc0 hc1, ?_, ?_⟩
          · intro _
            refine ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, ?_, ?_⟩
            · intro j c₀ hs hj
              exact (eraseB12_no_preempt hj).elim
            · intro j c₀ hs hj
              exact (eraseB12_no_preempt hj).elim
          · intro hout
            rw [houtall c] at hout
            cases hout
    · show (none : Option (Nat × Nat)) = durableOfText rB12
      exact hdurable.symm
    · intro i c m hi
      exact (eraseB12_no_recv hi).elim
    · intro i hh e a d hi hout
      have hctx : e.ctx = 0 := (eraseB12_accessEv hi).2.2
      rw [hctx, houtall 0] at hout
      cases hout
    · intro i l v hi
      exact (eraseB12_no_fault hi).elim
    · intro i c base size gen owner label kind purpose du ly shp hi hout
      have hc := evsEraseB12_cases hi
      rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
        ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
        ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
        ⟨-, hcase⟩
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [allocEv16, Ev.alloc.injEq] at hcase
        obtain ⟨rfl, -⟩ := hcase
        rw [houtall 0] at hout
        cases hout
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [spawnEvB11, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [storeEvB12, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [eraseEvB12, reduceCtorEq] at hcase
      · simp only [tickEvB11, reduceCtorEq] at hcase
      · simp only [touchEvB11, reduceCtorEq] at hcase
  refine ⟨rB12, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB12_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xEraseB12, hexecs, ?_⟩
  intro hg
  have h32 : ErasesOrdered xEraseB12 := hg
  have hcon := h32.1 12 15 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 0, none, 1, 0, 0⟩ none 1
    1 noHandle rfl rfl rfl rfl
  rcases hcon with h | h
  · exact eraseB12_not_hb_10_13 h
  · exact eraseB12_not_hb_13_10 h

end Gabbro.Core.Goal.M1.RefAB3
