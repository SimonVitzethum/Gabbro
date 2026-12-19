module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.RunsA

/- The initial invariant facts of the F1 family, split out of `FamA.RunsA` for size. -/

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem f1RefInv_init {p : String} (hdom : ∀ c, domainsOfText p c = 0)
    (hdur : durableOfText p = none) (M : CodeModel) :
    F1RefInv (M.decl p) (M.start p) := by
  refine ⟨fun c => rfl, fun c => rfl, fun c => ?_, fun c => ?_, fun l => rfl, ?_, rfl, rfl, rfl, rfl,
    And.intro (fun p hp => by cases hp) ⟨rfl, rfl⟩⟩
  · show domainsOfText p c = 0
    exact hdom c
  · show domainsOfText p c = 0
    exact hdom c
  · show durableOfText p = none
    exact hdur

theorem f1Inv_init {M : CodeModel} {p : String} {K : Nat}
    (hentry : ∀ c, (M.code p).entry c = K) (hdom : ∀ c, domainsOfText p c = 0)
    (hdur : durableOfText p = none) :
    F1Inv (M.decl p) K (M.init p) := by
  refine ⟨f1RefInv_init hdom hdur M, Or.inl ?_, ?_, ?_⟩
  · show (Ctl.init (M.code p) 0).pc = K
    simp only [Ctl.init, hentry 0]
  · intro c _
    show (Ctl.init (M.code p) c).pc = K
    simp only [Ctl.init, hentry c]
  · intro c r
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The reachable states and steps of `M` at an F1 program under register-fault-free
    hardware whose `cpuFaults` is off. -/
theorem f1_class_prog {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hcode : ∀ pc i, (M.code p).instr pc = some i →
      (pc = K ∧ i = .const 0 0) ∨ (pc = K + 1 ∧ i = .send 0 0 Ls Ch false none) ∨
        (pc = K + 2 ∧ i = .jump K))
    (hentry : ∀ c, (M.code p).entry c = K) (hout : ∀ c, (M.decl p).outside c = false)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hc : h.cpuFaults = false) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p h) (M.init p) es u) :
    F1Inv (M.decl p) K u ∧ (∀ e ∈ es, ∃ s, @F1EvForm (M.decl p) K Ls Ch h s e) ∧
      (∀ st ∈ emitted CEv.emit es, F1Allowed (M.decl p) Ls Ch st) :=
  f1_class hcode hentry hout hc (f1Inv_init hentry hdom hdur) hr

end Gabbro.Core.Goal.M1.FamA

