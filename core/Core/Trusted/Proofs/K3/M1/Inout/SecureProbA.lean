module

public import Core.Trusted.Proofs.K3.M1.Inout.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy and the vacuous probabilistic legs over machine A for the ask-once family
  (assignment K3-W2): every run released at most label `0`, so the identity trace
  matches every trace secret-free; the family declares no determinism, faults, random
  question, ending, expectation, privacy, guessing bound or share, so the
  probabilistic legs are vacuous.
-/

/-- Reading an allowed step does not depend on the state or on the events read so far. -/
theorem readStep_eq_of_allowed_inout {r : Step} (hr : AllowedStepInout r)
    (σ σ' : State) (evs evs' : List Ev) :
    AB.readStep σ evs r = AB.readStep σ' evs' r := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl

/-- Reading a run after events already read appends those events. -/
theorem readRun_append_allowed_inout {σ : State} {acc : List Ev} {rs : List Step}
    (hallow : ∀ st ∈ rs, AllowedStepInout st) :
    AB.readRun σ acc rs = acc ++ AB.readRun σ [] rs := by
  induction rs generalizing σ acc with
  | nil =>
    simp only [AB.readRun, List.append_nil]
  | cons r rs ih =>
    have hr : AllowedStepInout r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, AllowedStepInout st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    calc AB.readRun σ acc (r :: rs) =
          AB.readRun (r.apply σ) (acc ++ [AB.readStep σ acc r]) rs := rfl
      _ = (acc ++ [AB.readStep σ acc r]) ++ AB.readRun (r.apply σ) [] rs := ih htail
      _ = acc ++ ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) := by
          rw [readStep_eq_of_allowed_inout hr σ σ acc [], List.append_assoc]
      _ = acc ++ AB.readRun σ [] (r :: rs) := by
          simp only [AB.readRun, List.nil_append]
          rw [show AB.readRun (r.apply σ) [AB.readStep σ [] r] rs =
            [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs from ih htail]

/-- A trace, read by its events, reaches a state: the state lists of a trace are its
    runs. -/
theorem trace_reachesBy_inout {step : CSys → Option CEv → CSys → Prop} {u : CSys} :
    ∀ {tr : List (Option CEv × CSys)}, Trace step u tr →
      ∃ v, ReachesBy step u (tr.map Prod.fst) v := by
  intro tr htr
  induction htr with
  | nil s => exact ⟨s, ReachesBy.refl s⟩
  | cons hstep _ ih =>
      rename_i s0 v0 e0 tr0 _
      obtain ⟨v, hv⟩ := ih
      exact ⟨v, ReachesBy.cons e0 hstep hv⟩

/-- The form of an event read from an allowed step of the ask-once family: a receipt
    carries label `0`, and no event is a memory access. -/
def InoutReadForm (ev : Ev) : Prop :=
  (∀ c m, ev = .recv c m → m.label = 0) ∧ ∀ hh e a d, ev ≠ .access hh e a d

/-- Reading an allowed step of the ask-once family gives an event of the read form. -/
theorem readStep_inout_form {r : Step} (hr : AllowedStepInout r) (s : State) (evs : List Ev) :
    InoutReadForm (AB.readStep s evs r) := by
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

/-- Every event read from a run of allowed steps of the ask-once family has the read
    form. -/
theorem readRun_inout_form {s : State} {rs : Run} (hallow : ∀ r ∈ rs, AllowedStepInout r)
    {ev : Ev} (hev : ev ∈ AB.readRun s [] rs) : InoutReadForm ev := by
  induction rs generalizing s with
  | nil =>
      simp only [AB.readRun, List.not_mem_nil] at hev
  | cons r rs ih =>
      have hr : AllowedStepInout r := hallow r List.mem_cons_self
      have htail : ∀ st ∈ rs, AllowedStepInout st :=
        fun st hst => hallow st (List.mem_cons_of_mem _ hst)
      have hsplit : AB.readRun s [] (r :: rs) =
          [AB.readStep s [] r] ++ AB.readRun (r.apply s) [] rs :=
        readRun_append_allowed_inout htail
      rw [hsplit] at hev
      simp only [List.mem_append, List.mem_singleton] at hev
      rcases hev with rfl | hev
      · exact readStep_inout_form hr s []
      · exact ih htail hev

/-- The read run of a trace of the ask-once family is secret-free at every level: its
    receipts carry label `0`, which flows everywhere, and it holds no access. -/
theorem readOf_secretsZero_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) {tr : List (Option CEv × CSys)}
    (htr : Trace (M.step txt h) (M.init txt) tr) :
    (M.readOf txt tr).SecretsZero (M.decl txt).outside (M.decl txt).clearance ℓ := by
  obtain ⟨v, hreach⟩ := trace_reachesBy_inout htr
  obtain ⟨-, -, hallowed⟩ := a_class_inout F hf hc (inoutInv_init F) hreach
  have hform : ∀ ev ∈ AB.readRun (M.start txt) [] (emitted CEv.emit (tr.map Prod.fst)),
      InoutReadForm ev :=
    fun ev hev => readRun_inout_form hallowed hev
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

/-- Secrecy over machine A for the ask-once family, by the identity pairing. -/
theorem k3m1_inoutFam_secureA {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.SecureA txt h ℓ := by
  intro tr htr
  refine ⟨tr, htr, readOf_secretsZero_inout F hf hc ℓ htr, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, readOf_secretsZero_inout F hf hc ℓ hz, rfl, rfl, rfl,
      rfl, rfl⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Secrecy over machine A at `p_inout`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_inout_secureA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_inout h → h.faults = false → h.cpuFaults = false → ∀ ℓ,
    M.SecureA p_inout h ℓ :=
  fun h _ hf hc ℓ => k3m1_inoutFam_secureA (inoutFacts_p_inout hE) hf hc ℓ

/-- The probabilistic guarantees over A for the ask-once family are vacuous: it
    declares no bound. -/
theorem k3m1_inoutFam_probGuarantees {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (ℓ : Nat) :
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

/-- Determinism over A for the ask-once family is vacuous: it declares none. -/
theorem k3m1_inoutFam_deterministic {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} :
    (M.decl txt).deterministic = true →
      DeterministicRuns (M.execsA txt h) (M.decl txt).outside := by
  intro hdet
  rw [F.deterministicF] at hdet
  cases hdet

/-- Shares over A for the ask-once family are vacuous: it declares none. -/
theorem k3m1_inoutFam_shares {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} :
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

/-- Masked faults over A for the ask-once family are vacuous: it declares none. -/
theorem k3m1_inoutFam_faultsMasked {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl txt).faults = some (k, pt) →
      FaultsMasked (M.execsA txt h) (M.decl txt).outside k pt := by
  intro hf
  rw [F.faultsF] at hf
  cases hf

/-- The probabilistic guarantees over A at `p_inout`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_inout_probGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_inout h → h.cpuFaults = false → ∀ ℓ,
    ProbGuarantees (M.code p_inout) (M.decl p_inout) h (M.init p_inout) ℓ :=
  fun h _ _ ℓ => k3m1_inoutFam_probGuarantees (inoutFacts_p_inout hE) ℓ

end Gabbro.Core.Goal.M1.Inout
