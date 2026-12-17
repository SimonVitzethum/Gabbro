module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.GuaranteesMainA
public import Core.Trusted.Proofs.K3.A.SecureA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy over machine A at `p_spawnjoin` (assignment K3-W6), by the identity pairing: every
  trace is its own secret-free match. The only answers a trace carries are receives of label
  `0`, which flow everywhere, and no event of the read run is an access, so every read run is
  secret-free at every level.
-/

/-- The form of an event read from an allowed step of `p_spawnjoin`. -/
def SjReadForm (ev : Ev) : Prop :=
  (∀ c m, ev = .recv c m → m.label = 0) ∧ ∀ h e a d, ev ≠ .access h e a d

/-- Reading an allowed step of `p_spawnjoin` gives an event of the read form. -/
theorem sj_readStep_form {r : Step} (hr : SjAllowedStep r) (s : State) (evs : List Ev) :
    SjReadForm (AB.readStep s evs r) := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
    ⟨c, m, rfl, -, hl, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;>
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

/-- Reading an allowed step of `p_spawnjoin` does not depend on the state or on the events
    read so far. -/
theorem sj_readStep_eq_of_allowed {r : Step} (hr : SjAllowedStep r)
    (σ σ' : State) (evs evs' : List Ev) :
    AB.readStep σ evs r = AB.readStep σ' evs' r := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
    ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> rfl

/-- Reading a run of allowed steps of `p_spawnjoin` after events already read appends those
    events. -/
theorem sj_readRun_append_allowed {σ : State} {acc : List Ev} {rs : List Step}
    (hallow : ∀ st ∈ rs, SjAllowedStep st) :
    AB.readRun σ acc rs = acc ++ AB.readRun σ [] rs := by
  induction rs generalizing σ acc with
  | nil =>
    simp only [AB.readRun, List.append_nil]
  | cons r rs ih =>
    have hr : SjAllowedStep r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, SjAllowedStep st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    calc AB.readRun σ acc (r :: rs) =
          AB.readRun (r.apply σ) (acc ++ [AB.readStep σ acc r]) rs := rfl
      _ = (acc ++ [AB.readStep σ acc r]) ++ AB.readRun (r.apply σ) [] rs := ih htail
      _ = acc ++ ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) := by
          rw [sj_readStep_eq_of_allowed hr σ σ acc [], List.append_assoc]
      _ = acc ++ AB.readRun σ [] (r :: rs) := by
          simp only [AB.readRun, List.nil_append]
          rw [show AB.readRun (r.apply σ) [AB.readStep σ [] r] rs =
            [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs from ih htail]

/-- Every event read from a run of allowed steps of `p_spawnjoin` has the read form. -/
theorem sj_readRun_form {s : State} {rs : Run} (hallow : ∀ r ∈ rs, SjAllowedStep r)
    {ev : Ev} (hev : ev ∈ AB.readRun s [] rs) : SjReadForm ev := by
  induction rs generalizing s with
  | nil =>
      simp only [AB.readRun, List.not_mem_nil] at hev
  | cons r rs ih =>
      have hr : SjAllowedStep r := hallow r List.mem_cons_self
      have htail : ∀ st ∈ rs, SjAllowedStep st :=
        fun st hst => hallow st (List.mem_cons_of_mem _ hst)
      have hsplit : AB.readRun s [] (r :: rs) =
          [AB.readStep s [] r] ++ AB.readRun (r.apply s) [] rs :=
        sj_readRun_append_allowed htail
      rw [hsplit] at hev
      simp only [List.mem_append, List.mem_singleton] at hev
      rcases hev with rfl | hev
      · exact sj_readStep_form hr s []
      · exact ih htail hev

/-- The read run of a trace of `p_spawnjoin` is secret-free at every level. -/
theorem sj_readOf_secretsZero {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_spawnjoin h) (ℓ : Nat)
    {tr : List (Option CEv × CSys)} (htr : Trace (M.step p_spawnjoin h) (M.init p_spawnjoin) tr) :
    (M.readOf p_spawnjoin tr).SecretsZero (M.decl p_spawnjoin).outside (M.decl p_spawnjoin).clearance ℓ := by
  obtain ⟨v, hreach⟩ := trace_reachesBy htr
  obtain ⟨-, -, hallowed⟩ := sj_a_class_of hE hrows hreach
  have hform : ∀ ev ∈ AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit (tr.map Prod.fst)),
      SjReadForm ev :=
    fun ev hev => sj_readRun_form hallowed hev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    have hmem : Ev.recv c m ∈
        AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hl : m.label = 0 := (hform _ hmem).1 c m rfl
    refine (hnot ?_).elim
    rw [hl]
    simp only [Flows, Nat.zero_and]
  · intro i hh e a d hev _ _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c b sz g o l k pu du ly shp hev hout _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c d hh a hev hout _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c d hh hev hout _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim

/-- Secrecy over machine A at `p_spawnjoin`, by the identity pairing. -/
theorem k3m1_spawnjoin_secureA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_spawnjoin h) (ℓ : Nat) :
    M.SecureA p_spawnjoin h ℓ := by
  intro tr htr
  refine ⟨tr, htr, sj_readOf_secretsZero hE hrows ℓ htr, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, sj_readOf_secretsZero hE hrows ℓ hz, rfl, rfl, rfl, rfl,
      rfl⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal.M1
