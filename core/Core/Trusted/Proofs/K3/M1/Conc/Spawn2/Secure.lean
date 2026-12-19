module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.Guarantees.GuaranteesMainA
public import Core.Trusted.Proofs.K3.A.SecureA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy over machine A at `p_preempt` (assignment K3-W6), by the identity pairing: every
  trace is its own secret-free match. The only answers a trace carries are receives of label
  `0`, which flow everywhere, and no event of the read run is an access, so every read run is
  secret-free at every level.
-/

/-- The form of an event read from an allowed step of `p_preempt`. -/
def PmReadForm (ev : Ev) : Prop :=
  (∀ c m, ev = .recv c m → m.label = 0) ∧ ∀ h e a d, ev ≠ .access h e a d

/-- Reading an allowed step of `p_preempt` gives an event of the read form. -/
theorem pm_readStep_form {r : Step} (hr : PmAllowedStep r) (s : State) (evs : List Ev) :
    PmReadForm (AB.readStep s evs r) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
    ⟨c, m, rfl, -, hl, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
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
  · intro c m' hev
    cases hev
  · intro hh e a d hev
    cases hev

/-- Reading an allowed step of `p_preempt` does not depend on the state or on the events
    read so far. -/
theorem pm_readStep_eq_of_allowed {r : Step} (hr : PmAllowedStep r)
    (σ : State) (evs evs' : List Ev) :
    AB.readStep σ evs r = AB.readStep σ evs' r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
    ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- Reading a run of allowed steps of `p_preempt` after events already read appends those
    events. -/
theorem pm_readRun_append_allowed {σ : State} {acc : List Ev} {rs : List Step}
    (hallow : ∀ st ∈ rs, PmAllowedStep st) :
    AB.readRun σ acc rs = acc ++ AB.readRun σ [] rs := by
  induction rs generalizing σ acc with
  | nil =>
    simp only [AB.readRun, List.append_nil]
  | cons r rs ih =>
    have hr : PmAllowedStep r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, PmAllowedStep st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    calc AB.readRun σ acc (r :: rs) =
          AB.readRun (r.apply σ) (acc ++ [AB.readStep σ acc r]) rs := rfl
      _ = (acc ++ [AB.readStep σ acc r]) ++ AB.readRun (r.apply σ) [] rs := ih htail
      _ = acc ++ ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) := by
          rw [pm_readStep_eq_of_allowed hr σ acc [], List.append_assoc]
      _ = acc ++ AB.readRun σ [] (r :: rs) := by
          simp only [AB.readRun, List.nil_append]
          rw [show AB.readRun (r.apply σ) [AB.readStep σ [] r] rs =
            [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs from ih htail]

/-- Every event read from a run of allowed steps of `p_preempt` has the read form. -/
theorem pm_readRun_form {s : State} {rs : Run} (hallow : ∀ r ∈ rs, PmAllowedStep r)
    {ev : Ev} (hev : ev ∈ AB.readRun s [] rs) : PmReadForm ev := by
  induction rs generalizing s with
  | nil =>
      simp only [AB.readRun, List.not_mem_nil] at hev
  | cons r rs ih =>
      have hr : PmAllowedStep r := hallow r List.mem_cons_self
      have htail : ∀ st ∈ rs, PmAllowedStep st :=
        fun st hst => hallow st (List.mem_cons_of_mem _ hst)
      have hsplit : AB.readRun s [] (r :: rs) =
          [AB.readStep s [] r] ++ AB.readRun (r.apply s) [] rs :=
        pm_readRun_append_allowed htail
      rw [hsplit] at hev
      simp only [List.mem_append, List.mem_singleton] at hev
      rcases hev with rfl | hev
      · exact pm_readStep_form hr s []
      · exact ih htail hev

/-- The read run of a trace of `p_preempt` is secret-free at every level. -/
theorem pm_readOf_secretsZero {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_preempt h) (ℓ : Nat)
    {tr : List (Option CEv × CSys)} (htr : Trace (M.step p_preempt h) (M.init p_preempt) tr) :
    (M.readOf p_preempt tr).SecretsZero (M.decl p_preempt).outside (M.decl p_preempt).clearance ℓ := by
  obtain ⟨v, hreach⟩ := trace_reachesBy htr
  obtain ⟨-, -, hallowed⟩ := pm_a_class_of hE hrows hreach
  have hform : ∀ ev ∈ AB.readRun (M.start p_preempt) [] (emitted CEv.emit (tr.map Prod.fst)),
      PmReadForm ev :=
    fun ev hev => pm_readRun_form hallowed hev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    have hmem : Ev.recv c m ∈
        AB.readRun (M.start p_preempt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hl : m.label = 0 := (hform _ hmem).1 c m rfl
    refine (hnot ?_).elim
    rw [hl]
    simp only [Flows, Nat.zero_and]
  · intro i hh e a d hev _ _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start p_preempt) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c b sz g o l k pu du ly shp hev hout _
    have h0 : (M.decl p_preempt).outside c = false := pPreempt_declAt.1 c
    rw [h0] at hout
    cases hout
  · intro i c d hh a shp hev hout _ _
    have h0 : (M.decl p_preempt).outside c = false := pPreempt_declAt.1 c
    rw [h0] at hout
    cases hout
  · intro i c d hh shp hev hout _
    have h0 : (M.decl p_preempt).outside c = false := pPreempt_declAt.1 c
    rw [h0] at hout
    cases hout

/-- Secrecy over machine A at `p_preempt`, by the identity pairing. -/
theorem k3m1_preempt_secureA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_preempt h) (ℓ : Nat) :
    M.SecureA p_preempt h ℓ := by
  intro tr htr
  refine ⟨tr, htr, pm_readOf_secretsZero hE hrows ℓ htr, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, pm_readOf_secretsZero hE hrows ℓ hz, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl,
      rfl, rfl⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal.M1
