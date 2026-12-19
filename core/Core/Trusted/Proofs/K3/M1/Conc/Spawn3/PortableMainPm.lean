module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.Replay.ReplayPm

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Portability over A at `p_preempt`: every run of A under a hardware choice satisfying
    its rows replays under every other such choice agreeing on the rows named in the goal
    conjunct, with the same threads untimed. -/
theorem k3m1_preempt_portableA {M : CodeModel} (hE : M.elaborate = elaborateText) {h h' : Hw}
    (hrows : M.rowsHold p_preempt h) (hrows' : M.rowsHold p_preempt h')
    (_hconf : h.confined = h'.confined) (_hhash : h.hash = h'.hash) (_hmac : h.mac = h'.mac)
    (_hkey : h.keyOf = h'.keyOf) (_hfaults : h.faults = h'.faults)
    (_hcpu : h.cpuFaults = h'.cpuFaults) (hcrashEq : h.crashes = h'.crashes)
    (_hpage : h.pageWords = h'.pageWords) (_hclock : Code.ClockFree (M.code p_preempt)) :
    ∀ x, M.execsA p_preempt h x → ∃ y, M.execsA p_preempt h' y ∧
      SameThreads Ev.untimed x y := by
  obtain ⟨hf, hc⟩ := pPreempt_rowsHold_faultfree hE hrows
  obtain ⟨hf', hc'⟩ := pPreempt_rowsHold_faultfree hE hrows'
  intro x hx
  obtain ⟨es, u, hr, hxeq⟩ := hx
  have hallowed := (pm_a_class_of hE hrows hr).2.2
  rw [pm_step_of_class hE, pm_init_of_class hE] at hr
  obtain ⟨es', u', hr', -, -, -, -, -, -, -, hcorr⟩ :=
    replay_pm hf hc hf' hc' hcrashEq hr pmInv_init pmInv_init rfl rfl rfl rfl rfl rfl
  rw [← pm_step_of_class hE, ← pm_init_of_class hE] at hr'
  refine ⟨Execution.ofList (AB.readRun (M.start p_preempt) [] (emitted CEv.emit es'))
    (M.initDom p_preempt) (durableOfText p_preempt), ⟨es', u', hr', rfl⟩, ?_⟩
  intro c es0
  rw [hxeq, threadIs_ofList_iff, threadIs_ofList_iff,
    threadSurv_corr_pm hcorr (M.start p_preempt) (M.start p_preempt) c rfl hallowed
      (pm_a_class_of hE hrows' hr').2.2]

end Gabbro.Core.Goal.M1
