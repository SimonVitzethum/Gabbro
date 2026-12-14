module

public import Core.Trusted.Proofs.K3.SC.ThreadC
public import Core.Trusted.Proofs.K3.A.ReplayA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step facts for the SC leg at `p0` (assignment K3-SC): the receive and crash steps of machine
  A exist from an invariant state, the reading of a step of machine A at `p0` is its own event,
  and the surviving thread of an A reading is the surviving thread of its emitted steps, with
  non-reading ticks dropped on both sides of the comparison.
-/

/-- The event a step of machine A reads as, from the start state. -/
def stepEv (r : Step) : Ev := AB.readStep (M0.start p0) [] r

/-- The filtered surviving thread of a list of steps of machine A: surviving events, untimed,
    with non-reading ticks dropped. -/
def aScEvs (rs : List Step) (c : Ctx) : List Ev :=
  (rs.filterMap (fun r => scSurvEv c (stepEv r))).filter (fun e => !e.quietTick)

/-- The filtered surviving thread of a thread derivation list of machine B. -/
def bScEvs (evs : List (Nat × Ev)) (c : Ctx) : List Ev :=
  (evs.filterMap (fun p => scSurvEv c p.2)).filter (fun e => !e.quietTick)

/-- The filtered surviving contribution of one event. -/
def scFilteredEv (c : Ctx) (e : Ev) : List Ev :=
  (scSurvEv c e).toList.filter (fun e => !e.quietTick)

/-- The filtered surviving thread appends over concatenated step lists. -/
theorem aScEvs_append {rs1 rs2 : List Step} {c : Ctx} :
    aScEvs (rs1 ++ rs2) c = aScEvs rs1 c ++ aScEvs rs2 c := by
  simp only [aScEvs, List.filterMap_append, List.filter_append]

/-- The filtered surviving thread of a consed step list. -/
theorem aScEvs_cons {r : Step} {rs : List Step} {c : Ctx} :
    aScEvs (r :: rs) c = scFilteredEv c (stepEv r) ++ aScEvs rs c := by
  cases h : scSurvEv c (stepEv r) with
  | none =>
    simp only [aScEvs, scFilteredEv, h, List.filterMap_cons, Option.toList_none,
      List.nil_append, List.filter_nil]
  | some b =>
    simp only [aScEvs, scFilteredEv, h, List.filterMap_cons, Option.toList_some]
    rw [show b :: rs.filterMap (fun r => scSurvEv c (stepEv r)) =
        [b] ++ rs.filterMap (fun r => scSurvEv c (stepEv r)) from rfl,
      List.filter_append]

/-- The filtered surviving thread of a consed thread list. -/
theorem bScEvs_cons {p : Nat × Ev} {evs : List (Nat × Ev)} {c : Ctx} :
    bScEvs (p :: evs) c = scFilteredEv c p.2 ++ bScEvs evs c := by
  cases h : scSurvEv c p.2 with
  | none =>
    simp only [bScEvs, scFilteredEv, h, List.filterMap_cons, Option.toList_none,
      List.nil_append, List.filter_nil]
  | some b =>
    simp only [bScEvs, scFilteredEv, h, List.filterMap_cons, Option.toList_some]
    rw [show b :: evs.filterMap (fun p => scSurvEv c p.2) =
        [b] ++ evs.filterMap (fun p => scSurvEv c p.2) from rfl,
      List.filter_append]

/-- A timing event contributes nothing to a filtered surviving thread. -/
theorem scFilteredEv_nil_of_timing {c : Ctx} {e : Ev} (h : e.timing = true) :
    scFilteredEv c e = [] := by
  have hnone : scSurvEv c e = none := by
    apply scSurvEv_none_of_not
    intro hcond
    rw [h] at hcond
    cases hcond.1
  simp only [scFilteredEv, hnone, Option.toList_none, List.filter_nil]

/-- The untimed reading of a non-reading tick is dropped from a filtered thread. -/
theorem scFilteredEv_tick_false {c : Ctx} {d : Nat} :
    scFilteredEv c (.tick 0 d false) = [] := by
  by_cases hc : c = 0
  · subst hc
    have hsurv : scSurvEv 0 (.tick 0 d false) = some (.tick 0 0 false) :=
      scSurvEv_of_cond ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    simp only [scFilteredEv, hsurv, Option.toList_some, List.filter_cons,
      Ev.quietTick, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
  · have hnone : scSurvEv c (.tick 0 d false) = none := by
      apply scSurvEv_none_of_not
      rintro ⟨-, hdisj⟩
      rcases hdisj with hh | ⟨hctx, -⟩
      · cases hh
      · exact hc hctx.symm
    simp only [scFilteredEv, hnone, Option.toList_none, List.filter_nil]

/-- The send of context `0` contributes itself to its own filtered thread, nothing elsewhere. -/
theorem scFilteredEv_send {c : Ctx} :
    scFilteredEv c (.send 0 ⟨0, 0, 0⟩ 0 false none) =
      if c = 0 then [.send 0 ⟨0, 0, 0⟩ 0 false none] else [] := by
  by_cases hc : c = 0
  · subst hc
    have hsurv : scSurvEv 0 (.send 0 ⟨0, 0, 0⟩ 0 false none) =
        some (.send 0 ⟨0, 0, 0⟩ 0 false none) :=
      scSurvEv_of_cond ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    simp only [scFilteredEv, hsurv, Option.toList_some, List.filter_cons,
      Ev.quietTick, Bool.not_false, eq_self_iff_true, ↓reduceIte, List.filter_nil]
  · have hnone : scSurvEv c (.send 0 ⟨0, 0, 0⟩ 0 false none) = none := by
      apply scSurvEv_none_of_not
      rintro ⟨-, hdisj⟩
      rcases hdisj with hh | ⟨hctx, -⟩
      · cases hh
      · exact hc hctx.symm
    simp only [scFilteredEv, hnone, Option.toList_none, List.filter_nil, hc,
      ↓reduceIte]

/-- A crash contributes itself to every filtered thread. -/
theorem scFilteredEv_crash {c : Ctx} :
    scFilteredEv c .crash = [.crash] := by
  have hsurv : scSurvEv c .crash = some .crash :=
    scSurvEv_of_cond ⟨rfl, Or.inl rfl⟩
  simp only [scFilteredEv, hsurv, Option.toList_some, List.filter_cons,
    Ev.quietTick, Bool.not_false, eq_self_iff_true, ↓reduceIte, List.filter_nil]

/-- An answer to context `0` contributes itself to its filtered thread, nothing elsewhere. -/
theorem scFilteredEv_recv {c : Ctx} {m : Message} :
    scFilteredEv c (.recv 0 m) = if c = 0 then [.recv 0 m] else [] := by
  by_cases hc : c = 0
  · subst hc
    have hsurv : scSurvEv 0 (.recv 0 m) = some (.recv 0 m) :=
      scSurvEv_of_cond ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    simp only [scFilteredEv, hsurv, Option.toList_some, List.filter_cons,
      Ev.quietTick, Bool.not_false, eq_self_iff_true, ↓reduceIte, List.filter_nil]
  · have hnone : scSurvEv c (.recv 0 m) = none := by
      apply scSurvEv_none_of_not
      rintro ⟨-, hdisj⟩
      rcases hdisj with hh | ⟨hctx, -⟩
      · cases hh
      · exact hc hctx.symm
    simp only [scFilteredEv, hnone, Option.toList_none, List.filter_nil, hc,
      ↓reduceIte]

/-- The reading of the send step at `p0` is the send event. -/
theorem stepEv_send : stepEv (.send 0 ⟨0, 0, 0⟩ 0 false none) =
    .send 0 ⟨0, 0, 0⟩ 0 false none := rfl

/-- The reading of a tick step is the tick event. -/
theorem stepEv_tick {d : Nat} {rd : Bool} :
    stepEv (.tick 0 d rd) = .tick 0 d rd := rfl

/-- The reading of a touch step is the touch event. -/
theorem stepEv_touch {cell w : Nat} :
    stepEv (.touch 0 cell w) = .touch 0 cell w := rfl

/-- The reading of a crash step is the crash event. -/
theorem stepEv_crash : stepEv .crash = .crash := rfl

/-- The receive step of context `0` exists in machine A at `p0` from an invariant state, and
    keeps the address of context `0`. -/
theorem recv_step_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {m : Msg} (hl : m.label = 0) (hp : m.payload < 2 ^ 64) :
    ∃ v, CStep (M0.code p0) (M0.decl p0) h u (some (.env (.recv 0 m))) v ∧
      P0Inv v ∧ (v.ctl 0).pc = (u.ctl 0).pc := by
  have hout : OutsideStep (M0.decl p0) h h.confined h.faults h.crashes u.ref
      (.recv 0 m) :=
    ⟨p0_started_zero hu, by rw [hl]; exact (p0_declAt.2.1 m.qid).symm, hp⟩
  obtain ⟨v, hstep⟩ : ∃ v, CStep (M0.code p0) (M0.decl p0) h u
      (some (.env (.recv 0 m))) v :=
    ⟨_, CStep.env (Or.inr (Or.inr ⟨0, m, rfl⟩)) hout⟩
  exact ⟨v, hstep, (cstep_p0_class hf hc hu hstep).1,
    pc_preserved_p0 hf hc hu hstep
      (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)⟩

/-- The crash step exists in machine A at `p0` from an invariant state when the hardware
    crashes, and lands context `0` at its entry. -/
theorem crash_step_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hcr : h.crashes = true) {u : CSys} (hu : P0Inv u) :
    ∃ v, CStep (M0.code p0) (M0.decl p0) h u (some (.env .crash)) v ∧
      P0Inv v ∧ (v.ctl 0).pc = 0 := by
  have hout : OutsideStep (M0.decl p0) h h.confined h.faults h.crashes u.ref .crash :=
    hcr
  obtain ⟨v, hstep⟩ : ∃ v, CStep (M0.code p0) (M0.decl p0) h u
      (some (.env .crash)) v :=
    ⟨_, CStep.env (Or.inr (Or.inl rfl)) hout⟩
  refine ⟨v, hstep, (cstep_p0_class hf hc hu hstep).1, ?_⟩
  cases hstep with
  | env _ _ =>
    simp only [afterOutside, Ctl.init, p0_code_entry]

/-- The surviving events of the reading of a run of allowed steps are the surviving events of
    the steps, read one by one. -/
theorem scSurvEvs_readRun {rs : List Step}
    (hallow : ∀ st ∈ rs, AllowedStep st) (σ : State) (c : Ctx) :
    scSurvEvs (AB.readRun σ [] rs) c =
      rs.filterMap (fun r => scSurvEv c (stepEv r)) := by
  induction rs generalizing σ with
  | nil =>
    rfl
  | cons r rs ih =>
    have hr : AllowedStep r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, AllowedStep st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    have h1 : AB.readRun σ [] (r :: rs) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs := by
      simp only [AB.readRun, List.nil_append]
      exact readRun_append_allowed htail
    calc scSurvEvs (AB.readRun σ [] (r :: rs)) c
        = scSurvEvs ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) c := by
          rw [h1]
      _ = scSurvEvs [AB.readStep σ [] r] c ++
            scSurvEvs (AB.readRun (r.apply σ) [] rs) c := by
          simp only [scSurvEvs, List.filterMap_append]
      _ = scSurvEvs [stepEv r] c ++
            rs.filterMap (fun r => scSurvEv c (stepEv r)) := by
          rw [show AB.readStep σ [] r = stepEv r from
            readStep_eq_of_allowed hr σ (M0.start p0) [] [], ih htail (r.apply σ)]
      _ = (r :: rs).filterMap (fun r => scSurvEv c (stepEv r)) := by
          cases h : scSurvEv c (stepEv r) with
          | none =>
            simp only [scSurvEvs, h, List.filterMap_cons, List.filterMap_nil,
              Option.toList_none, List.nil_append, List.append_nil]
          | some b =>
            simp only [scSurvEvs, h, List.filterMap_cons, List.filterMap_nil,
              Option.toList_some, List.append_nil, List.cons_append, List.nil_append]

end Gabbro.Core.Goal
