module

public import Core.Trusted.Proofs.K3.B.NoiseB
public import Core.Trusted.Proofs.K3.B.EffectsB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Site reach over machine B for `p0` (assignment K3-B5): the one site of the text is reached by
  the plain execution `xPlain` (its send instruction at context `0` after the write at its
  entry), under the gate hardware of `NoiseB`.
-/

/-- The one site of `p0` over B is reached: in the plain execution the context stands at the
    send instruction at address `4` after the write's tick and touch, under a hardware choice
    satisfying the selected rows. -/
theorem k3_siteReachedB : ∀ p, M0.accepts p → ∀ s, s < (sitesOf p).length →
    ∃ h, M0.rowsHold p h ∧ SiteReachedB (M0.execsB p h) (M0.code p) h (M0.decl p).outside
      (M0.siteOf p) (deviceCtx p) s := by
  intro p haccept s hs
  have hp : p = p0 := (m0_accepts_iff p).mp haccept
  subst hp
  have hlen : (sitesOf p0).length = 1 := by
    rw [p0_sitesOf]
    rfl
  have hs0 : s = 0 := by omega
  subst hs0
  obtain ⟨h, hrows, hdur, htouch, tcell, htouches⟩ := hwNoise_erfuellbar
  have hpc : (TCtl.init (M0.code p0) 0).pc = 3 := p0_code_entry 0
  have hinstrC : (M0.code p0).instr (TCtl.init (M0.code p0) 0).pc =
      some (.const 0 0) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hdomC : xPlain.DomainAt 0
      (nextIndex xPlain [(0, tickEvN), (1, touchEvN), (2, sendEvN), (3, tickEvN), (4, touchEvN)]) 0 :=
    mem4_domainAt_zero (fun i e hi => evsPlain_cases hi) _
  have hpc1 : ((TCtl.init (M0.code p0) 0).put 0 0
      ((TCtl.init (M0.code p0) 0).ctlLab)).next.pc = 4 := by
    show (TCtl.init (M0.code p0) 0).pc + 1 = 4
    rw [hpc]
  have hinstrS : (M0.code p0).instr
        (((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc1, p0_code_instr]
    simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
  have hemits : Emits xPlain h (fun ins' => h.dur ins' 0
        ((((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next.atJoin
          (M0.code p0).joinAt).view ins')) 0 2
      (((TCtl.init (M0.code p0) 0).put 0 0
        ((TCtl.init (M0.code p0) 0).ctlLab)).next.atJoin
        (M0.code p0).joinAt)
      (.send 0 0 0 0 false none) sendEvN
      (((TCtl.init (M0.code p0) 0).put 0 0
        ((TCtl.init (M0.code p0) 0).ctlLab)).next.atJoin
        (M0.code p0).joinAt).next :=
    Emits.send 0 0 0 0 false none none rfl
  have hdomS : xPlain.DomainAt 0 2 0 := mem4_domainAt_zero (fun i e hi => evsPlain_cases hi) 2
  have hrest : Thread xPlain (M0.code p0) h 0
      { ((((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next.atJoin
          (M0.code p0).joinAt).next) with
        owed := some ⟨.send 0 0 0 0 false none,
          (((TCtl.init (M0.code p0) 0).put 0 0
            ((TCtl.init (M0.code p0) 0).ctlLab)).next).view
            (.send 0 0 0 0 false none),
          (((TCtl.init (M0.code p0) 0).put 0 0
            ((TCtl.init (M0.code p0) 0).ctlLab)).next).touchOf
            ((((TCtl.init (M0.code p0) 0).put 0 0
              ((TCtl.init (M0.code p0) 0).ctlLab)).next.atJoin
              (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), h.timingCell 0, 0, false⟩ }
      [(3, tickEvN), (4, touchEvN)] := by
    have hu : xPlain.uarchAt 3 (h.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xPlain (M0.code p0) h 0
        { ((((TCtl.init (M0.code p0) 0).put 0 0
            ((TCtl.init (M0.code p0) 0).ctlLab)).next.atJoin
            (M0.code p0).joinAt).next) with
          owed := some ⟨.send 0 0 0 0 false none,
            (((TCtl.init (M0.code p0) 0).put 0 0
              ((TCtl.init (M0.code p0) 0).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            (((TCtl.init (M0.code p0) 0).put 0 0
              ((TCtl.init (M0.code p0) 0).ctlLab)).next).touchOf
              ((((TCtl.init (M0.code p0) 0).put 0 0
                ((TCtl.init (M0.code p0) 0).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), h.timingCell 0, 0, true⟩ }
        [(4, touchEvN)] := by
      rw [show touchEvN = .touch 0 (h.timingCell 0)
          (h.touch (xPlain.uarchAt 4 (h.timingCell 0)) (.send 0 0 0 0 false none)
            ((((TCtl.init (M0.code p0) 0).put 0 0
              ((TCtl.init (M0.code p0) 0).ctlLab)).next).touchOf
              ((((TCtl.init (M0.code p0) 0).put 0 0
                ((TCtl.init (M0.code p0) 0).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xPlain (M0.code p0) h 0 _ ⟨.send 0 0 0 0 false none,
            (((TCtl.init (M0.code p0) 0).put 0 0
              ((TCtl.init (M0.code p0) 0).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            (((TCtl.init (M0.code p0) 0).put 0 0
              ((TCtl.init (M0.code p0) 0).ctlLab)).next).touchOf
              ((((TCtl.init (M0.code p0) 0).put 0 0
                ((TCtl.init (M0.code p0) 0).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), h.timingCell 0, 0, true⟩
            4 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (h.dur (.send 0 0 0 0 false none) 0
        ((((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next).view
          (.send 0 0 0 0 false none))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xPlain (M0.code p0) h 0 _ ⟨.send 0 0 0 0 false none,
            (((TCtl.init (M0.code p0) 0).put 0 0
              ((TCtl.init (M0.code p0) 0).ctlLab)).next).view
              (.send 0 0 0 0 false none),
            (((TCtl.init (M0.code p0) 0).put 0 0
              ((TCtl.init (M0.code p0) 0).ctlLab)).next).touchOf
              ((((TCtl.init (M0.code p0) 0).put 0 0
                ((TCtl.init (M0.code p0) 0).ctlLab)).next.atJoin
                (M0.code p0).joinAt).next) (.send 0 0 0 0 false none), h.timingCell 0, 0, false⟩
            3 [(4, touchEvN)] rfl rfl hu htick
  have hsend : Thread xPlain (M0.code p0) h 0
      (((TCtl.init (M0.code p0) 0).put 0 0
        ((TCtl.init (M0.code p0) 0).ctlLab)).next)
      [(2, sendEvN), (3, tickEvN), (4, touchEvN)] :=
    Thread.emit 0 0 rfl hinstrS hemits hdomS hrest

  have hu0 : xPlain.uarchAt 0 (h.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hvis : Visits xPlain (M0.code p0) h 0 (TCtl.init (M0.code p0) 0)
      [(0, tickEvN), (1, touchEvN), (2, sendEvN), (3, tickEvN), (4, touchEvN)]
      ((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next
      [(2, sendEvN), (3, tickEvN), (4, touchEvN)] := by
    refine Visits.silent 0 0 rfl hinstrC (Silent.const 0 0) hdomC ?_
    nth_rewrite 1 [show tickEvN = .tick 0 (h.dur (.const 0 0) 0
        ((TCtl.init (M0.code p0) 0).view (.const 0 0))) false from by
      simp only [tickEvN, hdur]]
    refine @Visits.tick _ _ _ _ _ _ (⟨.const 0 0, (TCtl.init (M0.code p0) 0).view (.const 0 0),
      (TCtl.init (M0.code p0) 0).touchOf
        ((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next
        (.const 0 0), h.timingCell 0, 0, false⟩ : Pending) 0 _ _ rfl rfl hu0 ?_
    nth_rewrite 1 [show touchEvN = .touch 0 (h.timingCell 0)
        (h.touch (xPlain.uarchAt 1 (h.timingCell 0)) (.const 0 0)
          ((TCtl.init (M0.code p0) 0).touchOf
            ((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next
            (.const 0 0))) from by
      simp only [touchEvN, tcell 0, htouch]]
    refine @Visits.touch _ _ _ _ _ _ (⟨.const 0 0, (TCtl.init (M0.code p0) 0).view (.const 0 0),
      (TCtl.init (M0.code p0) 0).touchOf
        ((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next
        (.const 0 0), h.timingCell 0, 0, true⟩ : Pending) 1 _ _ rfl rfl ?_
    exact Visits.here hsend
  refine ⟨h, hrows, xPlain, 0,
    [(0, tickEvN), (1, touchEvN), (2, sendEvN), (3, tickEvN), (4, touchEvN)],
    ((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next,
    2, sendEvN, [(3, tickEvN), (4, touchEvN)], .send 0 0 0 0 false none, 0,
    ((((TCtl.init (M0.code p0) 0).put 0 0 (TCtl.init (M0.code p0) 0).ctlLab).next.atJoin
      (M0.code p0).joinAt).next), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact xPlain_execsB hdur htouch tcell htouches
  · exact p0_declAt.1 0
  · exact p0_not_device 0
  · exact Or.inl rfl
  · exact xPlain_eventsOf_zero
  · exact hvis
  · show M0.siteOf p0 (((TCtl.init (M0.code p0) 0).put 0 0
        (TCtl.init (M0.code p0) 0).ctlLab).next).pc = some 0
    rw [p0_siteOf, hpc1]
    simp only [↓reduceIte]
  · rfl
  · exact hinstrS
  · exact hemits

end Gabbro.Core.Goal
