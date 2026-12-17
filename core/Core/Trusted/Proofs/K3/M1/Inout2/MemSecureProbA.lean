module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemBridgeB
public import Core.Trusted.Proofs.K3.M1.Inout.SecureProbA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy and the vacuous probabilistic legs over machine A for `p_mem`
  (assignment K3-W2b): every receipt carries label `0` and every access is by
  context `0`, which is not outside, so the read of every trace is secret-free at
  every level and the identity trace matches every trace; the family declares no
  determinism, faults, random question, ending, expectation, privacy, guessing
  bound or share, so the probabilistic legs are vacuous.
-/

/-- The form of an event read from an allowed step of `p_mem`: a receipt carries
    label `0`, and an access is by context `0`. -/
def MemReadForm (ev : Ev) : Prop :=
  (∀ c m, ev = .recv c m → m.label = 0) ∧ ∀ hh e a d, ev = .access hh e a d → e.ctx = 0

/-- Reading an allowed step of `p_mem` gives an event of the read form. -/
theorem readStep_mem_form {r : Step} (hr : AllowedStepMem r) (s : State) (evs : List Ev) :
    MemReadForm (AB.readStep s evs r) := by
  rcases hr with ⟨b, d, shp, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, hl, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ <;>
    simp only [AB.readStep] <;>
    refine ⟨?_, ?_⟩
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
    rfl
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
    rfl
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
  · intro c m' hev
    cases hev
    exact hl
  · intro hh e a d hev
    cases hev
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev

/-- Every event read from a run of allowed steps of `p_mem` (with events already
    read kept) has the read form or was already read. -/
theorem readRun_mem_form {s : State} {acc : List Ev} {rs : Run}
    (hallow : ∀ r ∈ rs, AllowedStepMem r) {ev : Ev}
    (hev : ev ∈ AB.readRun s acc rs) : ev ∈ acc ∨ MemReadForm ev := by
  induction rs generalizing s acc with
  | nil =>
      simp only [AB.readRun] at hev
      exact Or.inl hev
  | cons r rs ih =>
      have hr : AllowedStepMem r := hallow r List.mem_cons_self
      have htail : ∀ st ∈ rs, AllowedStepMem st :=
        fun st hst => hallow st (List.mem_cons_of_mem _ hst)
      have hsplit : AB.readRun s acc (r :: rs) =
          AB.readRun (r.apply s) (acc ++ [AB.readStep s acc r]) rs := rfl
      rw [hsplit] at hev
      rcases ih htail hev with hmem | hform
      · simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | hmem
        · exact Or.inl hmem
        · exact Or.inr (hmem ▸ readStep_mem_form hr s acc)
      · exact Or.inr hform

/-- The read run of a trace of `p_mem` is secret-free at every level: its receipts
    carry label `0`, which flows everywhere, and its accesses are by context `0`,
    which is not outside. -/
theorem readOf_secretsZero_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) {tr : List (Option CEv × CSys)}
    (htr : Trace (M.step txt h) (M.init txt) tr) :
    (M.readOf txt tr).SecretsZero (M.decl txt).outside (M.decl txt).clearance ℓ := by
  obtain ⟨v, hreach⟩ := trace_reachesBy_inout htr
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hreach
  have hform : ∀ ev ∈ AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)),
      MemReadForm ev := by
    intro ev hev
    rcases readRun_mem_form hallowed hev with hmem | hform
    · cases hmem
    · exact hform
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    have hmem : Ev.recv c m ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hl : m.label = 0 := (hform _ hmem).1 c m rfl
    refine (hnot ?_).elim
    rw [hl]
    simp only [Flows, Nat.zero_and]
  · intro i hh e a d hev hout _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hctx : e.ctx = 0 := (hform _ hmem).2 hh e a d rfl
    rw [hctx, F.outsideF 0] at hout
    cases hout
  · intro i c b sz g o l k pu du ly shp hev hout _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hctx : e.ctx = 0 := (hform _ hmem).2 hh e a d rfl
    rw [hctx, F.outsideF 0] at hout
    cases hout
  · intro i c d hh a hev hout _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hctx : e.ctx = 0 := (hform _ hmem).2 hh e a d rfl
    rw [hctx, F.outsideF 0] at hout
    cases hout
  · intro i c d hh hev hout _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hctx : e.ctx = 0 := (hform _ hmem).2 hh e a d rfl
    rw [hctx, F.outsideF 0] at hout
    cases hout

/-- Secrecy over machine A for `p_mem`, by the identity pairing. -/
theorem k3m1_memFam_secureA {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.SecureA txt h ℓ := by
  intro tr htr
  refine ⟨tr, htr, readOf_secretsZero_mem F hf hc ℓ htr, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, readOf_secretsZero_mem F hf hc ℓ hz, rfl, rfl, rfl,
      rfl, rfl⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Secrecy over machine A at `p_mem`, for a model elaborating by `elaborateText`. -/
theorem k3m1_mem_secureA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.faults = false → h.cpuFaults = false → ∀ ℓ,
    M.SecureA p_mem h ℓ :=
  fun h _ hf hc ℓ => k3m1_memFam_secureA (memFacts_p_mem hE) hf hc ℓ

/-- The probabilistic guarantees over A for `p_mem` are vacuous: it declares no
    bound. -/
theorem k3m1_memFam_probGuarantees {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (ℓ : Nat) :
    ProbGuarantees (M.code txt) (M.decl txt) h (M.init txt) ℓ := by
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [F.randomF q] at hws
    subst hws
    exact (hne rfl).elim
  · intro A _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c n p r hmem
      rw [F.endsF] at hmem
      cases hmem
    · intro c ht
      rw [F.terminatesF c] at ht
      cases ht
    · intro c b hexp'
      rw [F.expectedF c] at hexp'
      cases hexp'
    · intro q p r A' hpriv'
      rw [F.privacyF q] at hpriv'
      cases hpriv'
    · intro q p r b hguess'
      rw [F.guessF q] at hguess'
      cases hguess'

/-- Determinism over A for `p_mem` is vacuous: it declares none. -/
theorem k3m1_memFam_deterministic {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} :
    (M.decl txt).deterministic = true →
      DeterministicRuns (M.execsA txt h) (M.decl txt).outside := by
  intro hdet
  rw [F.deterministicF] at hdet
  cases hdet

/-- Shares over A for `p_mem` are vacuous: it declares none. -/
theorem k3m1_memFam_shares {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} :
    SharesKept (M.code txt) (M.decl txt) h (M.init txt) (deviceCtx txt) := by
  refine ⟨?_, ?_⟩
  · intro es u c n _ _ _ _ _ hsh _
    have hnone := F.shareF (u.ref.dom c)
    rw [hnone] at hsh
    cases hsh
  · intro k state label _ _ _ _ _ i c n _ _ _ _ hsh _
    have hnone := F.shareF ((state i).ref.dom c)
    rw [hnone] at hsh
    cases hsh

/-- Masked faults over A for `p_mem` are vacuous: it declares none. -/
theorem k3m1_memFam_faultsMasked {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl txt).faults = some (k, pt) →
      FaultsMasked (M.execsA txt h) (M.decl txt).outside k pt := by
  intro hf
  rw [F.faultsF] at hf
  cases hf

/-- The probabilistic guarantees over A at `p_mem`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_mem_probGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.cpuFaults = false → ∀ ℓ,
    ProbGuarantees (M.code p_mem) (M.decl p_mem) h (M.init p_mem) ℓ :=
  fun h _ _ ℓ => k3m1_memFam_probGuarantees (memFacts_p_mem hE) ℓ

end Gabbro.Core.Goal.M1.Inout
