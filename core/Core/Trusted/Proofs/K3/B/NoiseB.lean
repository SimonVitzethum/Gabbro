module

public import Core.Trusted.Proofs.K3.B.NoiseExec
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Axiomatic.OfEvents
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-- The events of context `0` in the noise execution, with their indices. -/
theorem xNoise_eventsOf_zero :
    xNoise.EventsOf 0 [(0, tickEvN), (1, touchEvN), (2, sendEvN), (4, tickEvN), (5, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsNoise[a]? = some ea →
      evsNoise[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xNoise a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi6 : i < 6 := (List.getElem_of_getElem? hi).1
    have hc := evsNoise_cases hi
    rcases hc with rfl | rfl | rfl | rfl
    · interval_cases i
      · rw [show xNoise.event 0 = some tickEvN from rfl] at hi
        cases hi
      · rw [show xNoise.event 1 = some touchEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [show xNoise.event 3 = some noiseEvN from rfl] at hi
        cases hi
      · rw [show xNoise.event 4 = some tickEvN from rfl] at hi
        cases hi
      · rw [show xNoise.event 5 = some touchEvN from rfl] at hi
        cases hi
    · rcases hdisj with ⟨-, hofw⟩ | hcr
      · simp only [noiseEvN, Ev.ofHw, reduceCtorEq] at hofw
      · simp only [noiseEvN, reduceCtorEq] at hcr
    · interval_cases i
      · exact List.mem_cons_self
      · rw [show xNoise.event 1 = some touchEvN from rfl] at hi
        cases hi
      · rw [show xNoise.event 2 = some sendEvN from rfl] at hi
        cases hi
      · rw [show xNoise.event 3 = some noiseEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))
      · rw [show xNoise.event 5 = some touchEvN from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show xNoise.event 0 = some tickEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [show xNoise.event 2 = some sendEvN from rfl] at hi
        cases hi
      · rw [show xNoise.event 3 = some noiseEvN from rfl] at hi
        cases hi
      · rw [show xNoise.event 4 = some tickEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
      · apply List.Pairwise.cons
        · intro p hp
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
        · apply List.Pairwise.cons
          · intro p hp
            simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
            subst hp
            exact hpo (by omega) rfl rfl rfl rfl rfl
          · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- The events of context `0` in the plain execution, with their indices. -/
theorem xPlain_eventsOf_zero :
    xPlain.EventsOf 0 [(0, tickEvN), (1, touchEvN), (2, sendEvN), (3, tickEvN), (4, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsPlain[a]? = some ea →
      evsPlain[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xPlain a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi5 : i < 5 := (List.getElem_of_getElem? hi).1
    have hc := evsPlain_cases hi
    rcases hc with rfl | rfl | rfl | rfl
    · interval_cases i
      · rw [show xPlain.event 0 = some tickEvN from rfl] at hi
        cases hi
      · rw [show xPlain.event 1 = some touchEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [show xPlain.event 3 = some tickEvN from rfl] at hi
        cases hi
      · rw [show xPlain.event 4 = some touchEvN from rfl] at hi
        cases hi
    · rcases hdisj with ⟨-, hofw⟩ | hcr
      · simp only [noiseEvN, Ev.ofHw, reduceCtorEq] at hofw
      · simp only [noiseEvN, reduceCtorEq] at hcr
    · interval_cases i
      · exact List.mem_cons_self
      · rw [show xPlain.event 1 = some touchEvN from rfl] at hi
        cases hi
      · rw [show xPlain.event 2 = some sendEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))
      · rw [show xPlain.event 4 = some touchEvN from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show xPlain.event 0 = some tickEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [show xPlain.event 2 = some sendEvN from rfl] at hi
        cases hi
      · rw [show xPlain.event 3 = some tickEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
      · apply List.Pairwise.cons
        · intro p hp
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
        · apply List.Pairwise.cons
          · intro p hp
            simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
            subst hp
            exact hpo (by omega) rfl rfl rfl rfl rfl
          · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- A hardware choice satisfying the rows of `p0`, unit durations and touches, one timing cell,
    and the outside touching every timing cell. -/
theorem hwNoise_erfuellbar : ∃ h : Hw, M0.rowsHold p0 h ∧
    (∀ ins w v, h.dur ins w v = 1) ∧ (∀ w ins t, h.touch w ins t = 0) ∧
    (∀ d, h.timingCell d = 0) ∧ (∀ cell, h.outsideTouches cell = true) := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, timingCell := fun _ => 0,
    storeBypass := false, bufferSampling := false, specBarrier := true,
    specFollowsCode := true, cpuFaults := false, faults := false, crashes := false,
    dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true,
    blindHost := false, outsideTouches := fun _ => true, specWindow := 0,
    imageIntact := true } with hhdef
  refine ⟨h, ⟨?_, ?_, ?_⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro i hi
    rw [p0_rowsOf] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · show h.cpuFaults = false
      rfl
    · show h.faults = false
      rfl
    · show h.imageIntact = true
      rfl
  · refine ⟨hh0, ⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  · show h.blindHost = ((S.osCatalogue (osOfText p0)).map fun c => c.io.blind).getD false
    rw [p0_blind_false]

/-- The thread of context `0` for the noise execution: the write instruction and its tick and
    touch, then the send, the noise at index `3` (on another timing cell, so the cell state the
    send's tick at index `4` requires is still `0`), its tick and its touch. -/
theorem threadNoise {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xNoise (M0.code p0) hw 0 (TCtl.init (M0.code p0) 0)
      [(0, tickEvN), (1, touchEvN), (2, sendEvN), (4, tickEvN), (5, touchEvN)] := by
  have hpc : (TCtl.init (M0.code p0) 0).pc = 3 := p0_code_entry 0
  have hinstrC : (M0.code p0).instr (TCtl.init (M0.code p0) 0).pc =
      some (.const 0 0) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hdomC : xNoise.DomainAt 0
      (nextIndex xNoise [(0, tickEvN), (1, touchEvN), (2, sendEvN), (4, tickEvN), (5, touchEvN)]) 0 :=
    mem4_domainAt_zero (fun i e hi => evsNoise_cases hi) _
  have hpc1 : (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
      (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.pc = 4 := by
    show (TCtl.init (M0.code p0) 0).pc + 1 = 4
    rw [hpc]
  have hinstrS : (M0.code p0).instr
        ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc1, p0_code_instr]
    simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
  have hemits : Emits xNoise hw (fun ins' => hw.dur ins' 0
        (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
          (M0.code p0).joinAt).view ins')) 0 2
      ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
        (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
        (M0.code p0).joinAt)
      (.send 0 0 0 0 false none) sendEvN
      ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
        (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
        (M0.code p0).joinAt).next :=
    Emits.send 0 0 0 0 false none none rfl
  have hdomS : xNoise.DomainAt 0 2 0 := mem4_domainAt_zero (fun i e hi => evsNoise_cases hi) 2
  have hrest : Thread xNoise (M0.code p0) hw 0
      { (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
          (M0.code p0).joinAt).next) with
        owed := some ⟨.send 0 0 0 0 false none,
          ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
            (.send 0 0 0 0 false none),
          ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
            (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
              (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩ }
      [(4, tickEvN), (5, touchEvN)] := by
    have hu : xNoise.uarchAt 4 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xNoise (M0.code p0) hw 0
        { (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
            (M0.code p0).joinAt).next) with
          owed := some ⟨.send 0 0 0 0 false none,
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩ }
        [(5, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xNoise.uarchAt 5 (hw.timingCell 0)) (.send 0 0 0 0 false none)
            (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xNoise (M0.code p0) hw 0 _ ⟨.send 0 0 0 0 false none,
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩
            5 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (hw.dur (.send 0 0 0 0 false none) 0
        (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
          (.send 0 0 0 0 false none))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xNoise (M0.code p0) hw 0 _ ⟨.send 0 0 0 0 false none,
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩
            4 [(5, touchEvN)] rfl rfl hu htick
  have hsend : Thread xNoise (M0.code p0) hw 0
      ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
        (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
      [(2, sendEvN), (4, tickEvN), (5, touchEvN)] :=
    Thread.emit 0 0 rfl hinstrS hemits hdomS hrest
  have htouchC : Thread xNoise (M0.code p0) hw 0
      { ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next) with
        owed := some ⟨.const 0 0, (TCtl.init (M0.code p0) 0).view (.const 0 0),
          (TCtl.init (M0.code p0) 0).touchOf
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
            (.const 0 0), hw.timingCell 0, 0, true⟩ }
      [(1, touchEvN), (2, sendEvN), (4, tickEvN), (5, touchEvN)] := by
    nth_rewrite 1 [show touchEvN = .touch 0 (hw.timingCell 0)
        (hw.touch (xNoise.uarchAt 1 (hw.timingCell 0)) (.const 0 0)
          ((TCtl.init (M0.code p0) 0).touchOf
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
            (.const 0 0))) from by
      simp only [touchEvN, tcell 0, htouch]]
    exact @Thread.touch xNoise (M0.code p0) hw 0
        { ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next) with
          owed := some ⟨.const 0 0, (TCtl.init (M0.code p0) 0).view (.const 0 0),
            (TCtl.init (M0.code p0) 0).touchOf
              ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
              (.const 0 0), hw.timingCell 0, 0, true⟩ } ⟨.const 0 0,
          (TCtl.init (M0.code p0) 0).view (.const 0 0),
          (TCtl.init (M0.code p0) 0).touchOf
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
            (.const 0 0), hw.timingCell 0, 0, true⟩
        1 [(2, sendEvN), (4, tickEvN), (5, touchEvN)] rfl rfl hsend
  have hu0 : xNoise.uarchAt 0 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  nth_rewrite 1 [show tickEvN = .tick 0 (hw.dur (.const 0 0) 0
      ((TCtl.init (M0.code p0) 0).view (.const 0 0))) false from by
    simp only [tickEvN, hdur]]
  exact Thread.silent 0 0 rfl hinstrC (Silent.const 0 0) hdomC
    (@Thread.tick xNoise (M0.code p0) hw 0 _ ⟨.const 0 0,
      (TCtl.init (M0.code p0) 0).view (.const 0 0),
      (TCtl.init (M0.code p0) 0).touchOf
        ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
        (.const 0 0), hw.timingCell 0, 0, false⟩ 0
      [(1, touchEvN), (2, sendEvN), (4, tickEvN), (5, touchEvN)] rfl rfl hu0 htouchC)

/-- The thread of context `0` for the plain execution: the write instruction and its tick and
    touch, then the send, its tick and its touch. -/
theorem threadPlain {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xPlain (M0.code p0) hw 0 (TCtl.init (M0.code p0) 0)
      [(0, tickEvN), (1, touchEvN), (2, sendEvN), (3, tickEvN), (4, touchEvN)] := by
  have hpc : (TCtl.init (M0.code p0) 0).pc = 3 := p0_code_entry 0
  have hinstrC : (M0.code p0).instr (TCtl.init (M0.code p0) 0).pc =
      some (.const 0 0) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hdomC : xPlain.DomainAt 0
      (nextIndex xPlain [(0, tickEvN), (1, touchEvN), (2, sendEvN), (3, tickEvN), (4, touchEvN)]) 0 :=
    mem4_domainAt_zero (fun i e hi => evsPlain_cases hi) _
  have hpc1 : (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
      (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.pc = 4 := by
    show (TCtl.init (M0.code p0) 0).pc + 1 = 4
    rw [hpc]
  have hinstrS : (M0.code p0).instr
        ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc1, p0_code_instr]
    simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
  have hemits : Emits xPlain hw (fun ins' => hw.dur ins' 0
        (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
          (M0.code p0).joinAt).view ins')) 0 2
      ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
        (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
        (M0.code p0).joinAt)
      (.send 0 0 0 0 false none) sendEvN
      ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
        (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
        (M0.code p0).joinAt).next :=
    Emits.send 0 0 0 0 false none none rfl
  have hdomS : xPlain.DomainAt 0 2 0 := mem4_domainAt_zero (fun i e hi => evsPlain_cases hi) 2
  have hrest : Thread xPlain (M0.code p0) hw 0
      { (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
          (M0.code p0).joinAt).next) with
        owed := some ⟨.send 0 0 0 0 false none,
          ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
            (.send 0 0 0 0 false none),
          ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
            (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
              (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩ }
      [(3, tickEvN), (4, touchEvN)] := by
    have hu : xPlain.uarchAt 3 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xPlain (M0.code p0) hw 0
        { (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
            (M0.code p0).joinAt).next) with
          owed := some ⟨.send 0 0 0 0 false none,
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩ }
        [(4, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xPlain.uarchAt 4 (hw.timingCell 0)) (.send 0 0 0 0 false none)
            (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xPlain (M0.code p0) hw 0 _ ⟨.send 0 0 0 0 false none,
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩
            4 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (hw.dur (.send 0 0 0 0 false none) 0
        (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
          (.send 0 0 0 0 false none))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xPlain (M0.code p0) hw 0 _ ⟨.send 0 0 0 0 false none,
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next).touchOf
              (((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩
            3 [(4, touchEvN)] rfl rfl hu htick
  have hsend : Thread xPlain (M0.code p0) hw 0
      ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
        (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
      [(2, sendEvN), (3, tickEvN), (4, touchEvN)] :=
    Thread.emit 0 0 rfl hinstrS hemits hdomS hrest
  have htouchC : Thread xPlain (M0.code p0) hw 0
      { ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next) with
        owed := some ⟨.const 0 0, (TCtl.init (M0.code p0) 0).view (.const 0 0),
          (TCtl.init (M0.code p0) 0).touchOf
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
            (.const 0 0), hw.timingCell 0, 0, true⟩ }
      [(1, touchEvN), (2, sendEvN), (3, tickEvN), (4, touchEvN)] := by
    nth_rewrite 1 [show touchEvN = .touch 0 (hw.timingCell 0)
        (hw.touch (xPlain.uarchAt 1 (hw.timingCell 0)) (.const 0 0)
          ((TCtl.init (M0.code p0) 0).touchOf
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
            (.const 0 0))) from by
      simp only [touchEvN, tcell 0, htouch]]
    exact @Thread.touch xPlain (M0.code p0) hw 0
        { ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
            (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next) with
          owed := some ⟨.const 0 0, (TCtl.init (M0.code p0) 0).view (.const 0 0),
            (TCtl.init (M0.code p0) 0).touchOf
              ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
                (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
              (.const 0 0), hw.timingCell 0, 0, true⟩ } ⟨.const 0 0,
          (TCtl.init (M0.code p0) 0).view (.const 0 0),
          (TCtl.init (M0.code p0) 0).touchOf
            ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
              (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
            (.const 0 0), hw.timingCell 0, 0, true⟩
        1 [(2, sendEvN), (3, tickEvN), (4, touchEvN)] rfl rfl hsend
  have hu0 : xPlain.uarchAt 0 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  nth_rewrite 1 [show tickEvN = .tick 0 (hw.dur (.const 0 0) 0
      ((TCtl.init (M0.code p0) 0).view (.const 0 0))) false from by
    simp only [tickEvN, hdur]]
  exact Thread.silent 0 0 rfl hinstrC (Silent.const 0 0) hdomC
    (@Thread.tick xPlain (M0.code p0) hw 0 _ ⟨.const 0 0,
      (TCtl.init (M0.code p0) 0).view (.const 0 0),
      (TCtl.init (M0.code p0) 0).touchOf
        ((((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).put 0 0
          (((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).ctlLab)).next)
        (.const 0 0), hw.timingCell 0, 0, false⟩ 0
      [(1, touchEvN), (2, sendEvN), (3, tickEvN), (4, touchEvN)] rfl rfl hu0 htouchC)


/-- An execution whose events are the four gate events, whose context `0` thread is `evs0`, is an
    execution of `p0` in B under hardware with unit durations and touches, one timing cell, and the
    outside touching every timing cell. -/
theorem execsB_of_mem {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = noiseEvN ∨ e = tickEvN ∨ e = touchEvN)
    {evs0 : List (Nat × Ev)} (hev0 : (Execution.ofList evs (fun _ => 0) none).EventsOf 0 evs0)
    {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0)
    (htouches : ∀ cell, hw.outsideTouches cell = true)
    (hthread : Thread (Execution.ofList evs (fun _ => 0) none) (M0.code p0) hw 0
      (TCtl.init (M0.code p0) 0) evs0) :
    M0.execsB p0 hw (Execution.ofList evs (fun _ => 0) none) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdomains, -⟩ :=
    p0_decl
  have houtside : ∀ c, (M0.decl p0).outside c = false := fun c => p0_decl.1 c
  have hpre : ∀ j c₀ hs, (Execution.ofList evs (fun _ => 0) none).event j =
      some (.preempt c₀ 0 hs) → ∀ p ∈ evs0, j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
        (Execution.ofList evs (fun _ => 0) none).event k = some .crash :=
    fun j c₀ hs hj => (mem4_no_preempt hmem hj).elim
  have hpre2 : ∀ j c₀ hs, (Execution.ofList evs (fun _ => 0) none).event j =
      some (.preempt c₀ 0 hs) → ∀ p ∈ evs0, p.1 < j →
      (∀ q ∈ evs0, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (mem4_no_preempt hmem hj).elim
  refine ⟨⟨ofList_wellFormed evs _ (mem4_no_sw hmem), ?_, mem4_runtime hmem,
    fun i l v hi => (mem4_no_fault hmem hi).elim,
    fun i hi => (mem4_no_crash hmem hi).elim, fun _ => mem4_mca hmem,
    fun i cell w hi => htouches cell,
    fun i l hi => (mem4_no_writeBack hmem hi).elim,
    fun i l hi => (mem4_no_drainDev hmem hi).elim,
    fun i h e hi => (mem4_no_devWrite hmem hi).elim, ?_, rfl⟩,
    (p0_selections.2.2.1).symm, fun i c m hi => (mem4_no_recv hmem hi).elim,
    fun i hh e a d hi => (mem4_no_access hmem hi).elim,
    fun i l v hi => (mem4_no_fault hmem hi).elim,
    fun i c base size gen owner label kind purpose du ly shp hi =>
      (mem4_no_alloc hmem hi).elim⟩
  · funext c
    exact (hdomains c).symm
  · intro c
    by_cases hc : c = 0
    · subst hc
      exact ⟨evs0, hev0, fun _ => ⟨hthread, fun hne => absurd rfl hne, hpre, hpre2⟩,
        fun ht => absurd ht (by rw [houtside 0]; exact Bool.false_ne_true)⟩
    · have hpreC : ∀ j c₀ hs, (Execution.ofList evs (fun _ => 0) none).event j =
          some (.preempt c₀ c hs) → ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
            (Execution.ofList evs (fun _ => 0) none).event k = some .crash :=
        fun j c₀ hs hj => (mem4_no_preempt hmem hj).elim
      have hpreC2 : ∀ j c₀ hs, (Execution.ofList evs (fun _ => 0) none).event j =
          some (.preempt c₀ c hs) → ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
          (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
            (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
            ∃ pc r v h, p.2 = .glitch c pc r v h :=
        fun j c₀ hs hj => (mem4_no_preempt hmem hj).elim
      exact ⟨[], mem4_eventsOf_ne_zero hmem hc,
        fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC, hpreC2⟩,
        fun ht => absurd ht (by rw [houtside c]; exact Bool.false_ne_true)⟩

/-- The noise execution is an execution of `p0` in B under the gate hardware. -/
theorem xNoise_execsB {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0)
    (htouches : ∀ cell, hw.outsideTouches cell = true) :
    M0.execsB p0 hw xNoise :=
  execsB_of_mem (fun i e hi => evsNoise_cases hi) xNoise_eventsOf_zero hdur htouch tcell
    htouches (threadNoise hdur htouch tcell)

/-- The plain execution is an execution of `p0` in B under the gate hardware. -/
theorem xPlain_execsB {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0)
    (htouches : ∀ cell, hw.outsideTouches cell = true) :
    M0.execsB p0 hw xPlain :=
  execsB_of_mem (fun i e hi => evsPlain_cases hi) xPlain_eventsOf_zero hdur htouch tcell
    htouches (threadPlain hdur htouch tcell)

/-- Satisfiable: a unit of machine B with interspersed noise — the send, noise, its tick and its
    touch group as one unit with the send as its visible step (the noise is shown, counts not, and
    the tick stays invisible, as no answer arrived before its reading point). -/
theorem implB_mid_noise_erfuellbar :
    ∃ (x : Execution) (ls : List (Option (Ev × Bool))),
      IsUnit (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = x) (fun _ => false) none) 0 [] ls
        [sendEvN, noiseEvN, tickEvN, touchEvN] := by
  refine ⟨Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN] (fun _ => 0) none,
    [some (sendEvN.untimed, sendEvN.shown (fun _ => false) none []),
     some (noiseEvN.untimed, noiseEvN.shown (fun _ => false) none [sendEvN]),
     some (tickEvN.untimed, tickEvN.shown (fun _ => false) none [sendEvN, noiseEvN]),
     some (touchEvN.untimed, touchEvN.shown (fun _ => false) none
       [sendEvN, noiseEvN, tickEvN])], ?_⟩
  have h1 : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN]
        (fun _ => 0) none) (fun _ => false) none).step []
      (some (sendEvN.untimed, sendEvN.shown (fun _ => false) none []))
      [sendEvN] :=
    ⟨sendEvN, Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 1 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h2 : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN]
        (fun _ => 0) none) (fun _ => false) none).step [sendEvN]
      (some (noiseEvN.untimed, noiseEvN.shown (fun _ => false) none [sendEvN]))
      [sendEvN, noiseEvN] :=
    ⟨noiseEvN, Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 2 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h3 : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN]
        (fun _ => 0) none) (fun _ => false) none).step [sendEvN, noiseEvN]
      (some (tickEvN.untimed, tickEvN.shown (fun _ => false) none [sendEvN, noiseEvN]))
      [sendEvN, noiseEvN, tickEvN] :=
    ⟨tickEvN, Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 3 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h4 : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN]
        (fun _ => 0) none) (fun _ => false) none).step [sendEvN, noiseEvN, tickEvN]
      (some (touchEvN.untimed, touchEvN.shown (fun _ => false) none
        [sendEvN, noiseEvN, tickEvN]))
      [sendEvN, noiseEvN, tickEvN, touchEvN] :=
    ⟨touchEvN, Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN] (fun _ => 0) none, rfl,
      fun i hi => by
        have hi' : i < 4 := hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have hmid : (implB (⟨fun _ => none, fun _ => 0⟩ : Code) (fun y => y = Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN]
        (fun _ => 0) none) (fun _ => false) none).midCan [sendEvN]
      (some (noiseEvN.untimed, noiseEvN.shown (fun _ => false) none [sendEvN])) 0 = true :=
    rfl
  refine ⟨List.cons_ne_nil _ _, ⟨1, UnitPath.cons h1 (Or.inl ⟨rfl, rfl⟩) (UnitPath.cons h2
    (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩) (UnitPath.cons h3
    (Or.inl ⟨rfl, rfl⟩) (UnitPath.cons h4 (Or.inl ⟨rfl, rfl⟩) (.nil _)))), Nat.le_refl _⟩, ?_⟩
  intro l u hs _
  obtain ⟨e, y, hy, hst, rfl, rfl⟩ := hs
  subst hy
  have h4i := hst 4 (show (4 : Nat) < 5 by omega)
  have hget : ([sendEvN, noiseEvN, tickEvN, touchEvN] ++ [e])[4]? = some e := rfl
  rw [hget] at h4i
  have hev : (Execution.ofList [sendEvN, noiseEvN, tickEvN, touchEvN] (fun _ => 0)
      none).event 4 = none := rfl
  rw [hev] at h4i
  simp only [Option.map_none, Option.map_some] at h4i
  cases h4i

end Gabbro.Core.Goal
