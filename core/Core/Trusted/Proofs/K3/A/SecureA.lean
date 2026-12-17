module

public import Core.Trusted.Proofs.K3.A.ReplayA
public import Core.Trusted.Proofs.K3.M1.DeclOf

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy over machine A for `p0` (assignment K3-A4a): every run of `p0` released at most the label
  `0`, so the identity trace matches every trace and secret-free (assignment K3-A4a): the only
  answers a trace of `p0` carries are of label `0`, which flows to every level, and no event of the
  read run is an access, so every read run is secret-free at every level; the identity pairing then
  discharges `SecureA` and its extension clauses literally.
-/

/-- A trace, read by its events, reaches a state: the state lists of a trace are its runs. -/
theorem trace_reachesBy {step : CSys → Option CEv → CSys → Prop} {u : CSys} :
    ∀ {tr : List (Option CEv × CSys)}, Trace step u tr →
      ∃ v, ReachesBy step u (tr.map Prod.fst) v := by
  intro tr htr
  induction htr with
  | nil s => exact ⟨s, ReachesBy.refl s⟩
  | cons hstep _ ih =>
      rename_i s0 v0 e0 tr0 _
      obtain ⟨v, hv⟩ := ih
      exact ⟨v, ReachesBy.cons e0 hstep hv⟩

/-- The form of an event read from an allowed step of `p0`: a receipt carries label `0`, and no
    event is a memory access. -/
def P0ReadForm (ev : Ev) : Prop :=
  (∀ c m, ev = .recv c m → m.label = 0) ∧ ∀ h e a d, ev ≠ .access h e a d

/-- Reading an allowed step of `p0` gives an event of the read form. -/
theorem readStep_p0_form {r : Step} (hr : AllowedStep r) (s : State) (evs : List Ev) :
    P0ReadForm (AB.readStep s evs r) := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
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

/-- Every event read from a run of allowed steps of `p0` has the read form. -/
theorem readRun_p0_form {s : State} {rs : Run} (hallow : ∀ r ∈ rs, AllowedStep r)
    {ev : Ev} (hev : ev ∈ AB.readRun s [] rs) : P0ReadForm ev := by
  induction rs generalizing s with
  | nil =>
      simp only [AB.readRun, List.not_mem_nil] at hev
  | cons r rs ih =>
      have hr : AllowedStep r := hallow r List.mem_cons_self
      have htail : ∀ st ∈ rs, AllowedStep st :=
        fun st hst => hallow st (List.mem_cons_of_mem _ hst)
      have hsplit : AB.readRun s [] (r :: rs) =
          [AB.readStep s [] r] ++ AB.readRun (r.apply s) [] rs :=
        readRun_append_allowed htail
      rw [hsplit] at hev
      simp only [List.mem_append, List.mem_singleton] at hev
      rcases hev with rfl | hev
      · exact readStep_p0_form hr s []
      · exact ih htail hev

/-- The read run of a trace of `p0` is secret-free at every level: its receipts carry label `0`,
    which flows everywhere, and it holds no access. -/
theorem readOf_secretsZero_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat)
    {tr : List (Option CEv × CSys)} (htr : Trace (M0.step p0 h) (M0.init p0) tr) :
    (M0.readOf p0 tr).SecretsZero (M0.decl p0).outside (M0.decl p0).clearance ℓ := by
  obtain ⟨v, hreach⟩ := trace_reachesBy htr
  obtain ⟨-, -, hallowed⟩ := a_class hf hc p0Inv_init hreach
  have hform : ∀ ev ∈ AB.readRun (M0.start p0) [] (emitted CEv.emit (tr.map Prod.fst)),
      P0ReadForm ev :=
    fun ev hev => readRun_p0_form hallowed hev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    have hmem : Ev.recv c m ∈ AB.readRun (M0.start p0) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    have hl : m.label = 0 := (hform _ hmem).1 c m rfl
    refine (hnot ?_).elim
    rw [hl]
    simp only [Flows, Nat.zero_and]
  · intro i hh e a d hev _ _ _
    have hmem : Ev.access hh e a d ∈
        AB.readRun (M0.start p0) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact ((hform _ hmem).2 hh e a d rfl).elim
  · intro i c b sz g o l k pu du ly shp hev hout _
    have h0 : (M0.decl p0).outside c = false := by
      show (Decl.ofText (M1.printTextOf [] p0Stmts)).outside c = false
      rw [M1.decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) p0Stmts_textOk (by decide)]
      rfl
    rw [h0] at hout
    cases hout
  · intro i c d hh a shp hev hout _ _
    have h0 : (M0.decl p0).outside c = false := by
      show (Decl.ofText (M1.printTextOf [] p0Stmts)).outside c = false
      rw [M1.decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) p0Stmts_textOk (by decide)]
      rfl
    rw [h0] at hout
    cases hout
  · intro i c d hh shp hev hout _
    have h0 : (M0.decl p0).outside c = false := by
      show (Decl.ofText (M1.printTextOf [] p0Stmts)).outside c = false
      rw [M1.decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) p0Stmts_textOk (by decide)]
      rfl
    rw [h0] at hout
    cases hout

/-- Secrecy over machine A for `p0`, by the identity pairing: every trace is its own secret-free
    match, and every extension matches itself. -/
theorem k3_secureA {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    M0.SecureA p0 h ℓ := by
  intro tr htr
  refine ⟨tr, htr, readOf_secretsZero_p0 hf hc ℓ htr,
    (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))),
    rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩, readOf_secretsZero_p0 hf hc ℓ hz,
      (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))),
      rfl, rfl, rfl, rfl, rfl⟩
  · intro z hz hzi
    obtain ⟨suf, hsuf⟩ := hzi
    subst hsuf
    exact ⟨tr ++ suf, hz, ⟨suf, rfl⟩,
      (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))),
      rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal
