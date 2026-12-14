module

public import Core.Trusted.Proofs.K3.B.NoiseB
public import Core.Trusted.Proofs.K3.B.EffectsB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Site reach over machine B for `p0` (assignment K3-B5): the one site of the text is reached by
  the plain send execution `xPlain` (its send instruction at context `0` from the start control),
  under the gate hardware of `NoiseB`.
-/

/-- The one site of `p0` over B is reached: in the plain execution the context stands at the
    send instruction at address `0` before its first event, under a hardware choice satisfying
    the selected rows. -/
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdevice, -, -, -⟩ :=
    p0_decl
  have hpc : (TCtl.init (M0.code p0) 0).pc = 0 := p0_code_entry 0
  have hinstr : (M0.code p0).instr (TCtl.init (M0.code p0) 0).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  refine ⟨h, hrows, xPlain, 0, [(0, sendEvN), (1, tickEvN), (2, touchEvN)],
    TCtl.init (M0.code p0) 0, 0, sendEvN, [(1, tickEvN), (2, touchEvN)],
    .send 0 0 0 0 false none, 0, (TCtl.init (M0.code p0) 0).next, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact xPlain_execsB hdur htouch tcell htouches
  · exact p0_declAt.1 0
  · exact p0_not_device 0
  · exact Or.inl rfl
  · exact xPlain_eventsOf_zero
  · exact Visits.here (threadPlain hdur htouch tcell)
  · show M0.siteOf p0 (TCtl.init (M0.code p0) 0).pc = some 0
    rw [p0_siteOf, hpc]
    simp only [↓reduceIte]
  · rfl
  · exact hinstr
  · exact Emits.send 0 0 0 0 false none none rfl

end Gabbro.Core.Goal
