module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy and the vacuous probabilistic legs over machine A for the session
  body (assignment K3-W5, the `SecureProbA` pattern of W2b): every run released
  at most label `0`, so the identity trace matches every trace secret-free; the
  body declares no determinism, faults, random question, ending, expectation,
  privacy, guessing bound or share, so the probabilistic legs are vacuous.
-/

/-- Reading an allowed step does not depend on the state or on the events read so far. -/
theorem readStep_eq_of_allowed_sess {r : Step} (hr : AllowedStepSess r)
    (σ σ' : State) (evs evs' : List Ev) :
    AB.readStep σ evs r = AB.readStep σ' evs' r := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl

/-- Reading a run after events already read appends those events. -/
theorem readRun_append_allowed_sess {σ : State} {acc : List Ev} {rs : List Step}
    (hallow : ∀ st ∈ rs, AllowedStepSess st) :
    AB.readRun σ acc rs = acc ++ AB.readRun σ [] rs := by
  induction rs generalizing σ acc with
  | nil =>
    simp only [AB.readRun, List.append_nil]
  | cons r rs ih =>
    have hr : AllowedStepSess r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, AllowedStepSess st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    calc AB.readRun σ acc (r :: rs) =
          AB.readRun (r.apply σ) (acc ++ [AB.readStep σ acc r]) rs := rfl
      _ = (acc ++ [AB.readStep σ acc r]) ++ AB.readRun (r.apply σ) [] rs := ih htail
      _ = acc ++ ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) := by
          rw [readStep_eq_of_allowed_sess hr σ σ acc [], List.append_assoc]
      _ = acc ++ AB.readRun σ [] (r :: rs) := by
          simp only [AB.readRun, List.nil_append]
          rw [show AB.readRun (r.apply σ) [AB.readStep σ [] r] rs =
            [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs from ih htail]

/-- A trace, read by its events, reaches a state: the state lists of a trace are its
    runs. -/
theorem trace_reachesBy_sess {step : CSys → Option CEv → CSys → Prop} {u : CSys} :
    ∀ {tr : List (Option CEv × CSys)}, Trace step u tr →
      ∃ v, ReachesBy step u (tr.map Prod.fst) v := by
  intro tr htr
  induction htr with
  | nil s => exact ⟨s, ReachesBy.refl s⟩
  | cons hstep _ ih =>
      rename_i s0 v0 e0 tr0 _
      obtain ⟨v, hv⟩ := ih
      exact ⟨v, ReachesBy.cons e0 hstep hv⟩

/-- The form of an event read from an allowed step of the session body: a receipt
    carries label `0`, and no event is a memory access. -/
def SessReadForm (ev : Ev) : Prop :=
  (∀ c m, ev = .recv c m → m.label = 0) ∧ ∀ hh e a d, ev ≠ .access hh e a d

/-- Reading an allowed step of the session body gives an event of the read form. -/
theorem readStep_sess_form {r : Step} (hr : AllowedStepSess r) (s : State) (evs : List Ev) :
    SessReadForm (AB.readStep s evs r) := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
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

/-- Every event read from a run of allowed steps of the session body has the read
    form. -/
theorem readRun_sess_form {s : State} {rs : Run} (hallow : ∀ r ∈ rs, AllowedStepSess r)
    {ev : Ev} (hev : ev ∈ AB.readRun s [] rs) : SessReadForm ev := by
  induction rs generalizing s with
  | nil =>
      simp only [AB.readRun, List.not_mem_nil] at hev
  | cons r rs ih =>
      have hr : AllowedStepSess r := hallow r List.mem_cons_self
      have htail : ∀ st ∈ rs, AllowedStepSess st :=
        fun st hst => hallow st (List.mem_cons_of_mem _ hst)
      have hsplit : AB.readRun s [] (r :: rs) =
          [AB.readStep s [] r] ++ AB.readRun (r.apply s) [] rs :=
        readRun_append_allowed_sess htail
      rw [hsplit] at hev
      simp only [List.mem_append, List.mem_singleton] at hev
      rcases hev with rfl | hev
      · exact readStep_sess_form hr s []
      · exact ih htail hev

/-- The read run of a trace of the session body is secret-free at every level: its
    receipts carry label `0`, which flows everywhere, and it holds no access. -/
theorem readOf_secretsZero_sess {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) {tr : List (Option CEv × CSys)}
    (htr : Trace (M.step txt h) (M.init txt) tr) :
    (M.readOf txt tr).SecretsZero (M.decl txt).outside (M.decl txt).clearance ℓ := by
  obtain ⟨v, hreach⟩ := trace_reachesBy_sess htr
  obtain ⟨-, -, hallowed⟩ := a_class_sess F hf hc (sessInv_init F) hreach
  have hform : ∀ ev ∈ AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)),
      SessReadForm ev :=
    fun ev hev => readRun_sess_form hallowed hev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    have hmem : Ev.recv c m ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hl : m.label = 0 := (hform _ hmem).1 c m rfl
    refine (hnot ?_).elim
    rw [hl]
    simp only [Flows, Nat.zero_and]
  · intro i hh e a d hev _ _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c b sz g o l k pu du ly shp hev hout _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c d hh a hev hout _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c d hh hev hout _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim

/-- Secrecy over machine A for the session body, by the identity pairing. -/
theorem k3m1_sessFam_secureA {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.SecureA txt h ℓ := by
  intro tr htr
  refine ⟨tr, htr, readOf_secretsZero_sess F hf hc ℓ htr, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, readOf_secretsZero_sess F hf hc ℓ hz, rfl, rfl, rfl,
      rfl, rfl⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Secrecy over machine A at `p_sessA`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_sessA_secureA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessA h → h.faults = false → h.cpuFaults = false → ∀ ℓ,
    M.SecureA p_sessA h ℓ :=
  fun h _ hf hc ℓ => k3m1_sessFam_secureA (sessFacts_p_sessA hE) hf hc ℓ

/-- Secrecy over machine A at `p_sessB`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_sessB_secureA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessB h → h.faults = false → h.cpuFaults = false → ∀ ℓ,
    M.SecureA p_sessB h ℓ :=
  fun h _ hf hc ℓ => k3m1_sessFam_secureA (sessFacts_p_sessB hE) hf hc ℓ

/-- The probabilistic guarantees over A for the session body are vacuous: it
    declares no bound. -/
theorem k3m1_sessFam_probGuarantees {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (ℓ : Nat) :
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

/-- Determinism over A for the session body is vacuous: it declares none. -/
theorem k3m1_sessFam_deterministic {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} :
    (M.decl txt).deterministic = true →
      DeterministicRuns (M.execsA txt h) (M.decl txt).outside := by
  intro hdet
  rw [F.deterministicF] at hdet
  cases hdet

/-- Shares over A for the session body are vacuous: it declares none. -/
theorem k3m1_sessFam_shares {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} :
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

/-- Masked faults over A for the session body are vacuous: it declares none. -/
theorem k3m1_sessFam_faultsMasked {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl txt).faults = some (k, pt) →
      FaultsMasked (M.execsA txt h) (M.decl txt).outside k pt := by
  intro hf
  rw [F.faultsF] at hf
  cases hf

/-- The probabilistic guarantees over A at `p_sessA`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_sessA_probGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessA h → h.cpuFaults = false → ∀ ℓ,
    ProbGuarantees (M.code p_sessA) (M.decl p_sessA) h (M.init p_sessA) ℓ :=
  fun h _ _ ℓ => k3m1_sessFam_probGuarantees (sessFacts_p_sessA hE) ℓ

/-- The probabilistic guarantees over A at `p_sessB`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_sessB_probGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessB h → h.cpuFaults = false → ∀ ℓ,
    ProbGuarantees (M.code p_sessB) (M.decl p_sessB) h (M.init p_sessB) ℓ :=
  fun h _ _ ℓ => k3m1_sessFam_probGuarantees (sessFacts_p_sessB hE) ℓ

end Gabbro.Core.Goal.M1.Session
