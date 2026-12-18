module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RunsA
public import Core.Trusted.Proofs.K3.M1.F1.FamB.RunsB
public import Core.Trusted.Proofs.K3.SC.Steps

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  Step facts for the SC leg at a family program (assignment K3-W1e): the send, jump, receive
  and crash steps of machine A exist from a family invariant state, and the surviving thread
  of an A reading is the surviving thread of its emitted steps. These are the `p0` step facts
  (`A/StepsA.lean`, `SC/Steps.lean`) with head address, send label, channel and answer labels
  as parameters; no hypothesis on the hardware faults is needed, since the family step
  classification (`cstep_f1_class`) carries the fault case.
-/

/-- An invariant state is not final: context `0` has started and not ended. -/
theorem f1_not_codeFinal {M : CodeModel} {p : String} {head : Nat} {qlab : Nat → Nat}
    (hout : ∀ c, (M.decl p).outside c = false) {u : CSys} (hu : f1AInv head qlab u) :
    ¬ CodeFinal (M.decl p) u := by
  intro hfin
  have hstarted : u.ref.started 0 = true := (hu.1.1 0).trans rfl
  have hended := hfin 0 hstarted (hout 0)
  rw [hu.1.2.1 0] at hended
  cases hended

/-- Context `0` has started in an invariant state. -/
theorem f1_started_zero {head : Nat} {qlab : Nat → Nat} {u : CSys} (hu : f1AInv head qlab u) :
    u.ref.started 0 = true :=
  (hu.1.1 0).trans rfl

/-- The send step of context `0` from an invariant state at the head: it is a step of machine
    A, the successor keeps the invariant and stands just after the head. -/
theorem f1_send_step {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head) :
    ∃ d cell w v, CStep (M.code p) (M.decl p) h u
        (some (.act 0 (some (.send 0 ⟨0, lbl, 0⟩ ch false none)) true d cell w false)) v ∧
      f1AInv head qlab v ∧ (v.ctl 0).pc = head + 1 := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  obtain ⟨hctlReg0, hctlLab0, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
  have haj := ctl_atJoin_fields hctl0 (M.code p)
  have hregA : ((u.ctl 0).atJoin (M.code p)).reg 0 = 0 := (haj.2.1 0).trans hctlReg0
  have hlabA : ((u.ctl 0).atJoin (M.code p)).lab 0 = 0 := (haj.2.2.1 0).trans hctlLab0
  have hctlLabA : ((u.ctl 0).atJoin (M.code p)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (M.code p).instr (u.ctl 0).pc = some (.send 0 0 lbl ch false none) := by
    rw [hpc, hInstrF]
    simp only [↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p))
      (h.dur (.send 0 0 lbl ch false none) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.send 0 0 lbl ch false none))) u.wallTimeline
      (.send 0 0 lbl ch false none)
      (some (.send 0 ⟨((u.ctl 0).atJoin (M.code p)).reg 0,
        joinLabel (joinLabel (joinLabel lbl (((u.ctl 0).atJoin (M.code p)).lab 0))
          (if false && ((u.ctl 0).atJoin (M.code p)).rel 0 then 0
            else ((u.ctl 0).atJoin (M.code p)).lab 0))
          (((u.ctl 0).atJoin (M.code p)).ctlLab),
        ((u.ctl 0).atJoin (M.code p)).reg 0⟩ ch
        (false && ((u.ctl 0).atJoin (M.code p)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (M.code p)) none)))
      (((u.ctl 0).atJoin (M.code p)).next) :=
    Exec.send 0 0 lbl ch false none
  have hstep0 := CStep.act (f1_not_codeFinal hout ⟨href, hpcInv, hpcOther, hctlInv⟩)
    (hout 0) (f1_started_zero ⟨href, hpcInv, hpcOther, hctlInv⟩) (href.2.1 0)
    hinstr hexec
  have hr : (some (.send 0 ⟨((u.ctl 0).atJoin (M.code p)).reg 0,
        joinLabel (joinLabel (joinLabel lbl (((u.ctl 0).atJoin (M.code p)).lab 0))
          (if false && ((u.ctl 0).atJoin (M.code p)).rel 0 then 0
            else ((u.ctl 0).atJoin (M.code p)).lab 0))
          (((u.ctl 0).atJoin (M.code p)).ctlLab),
        ((u.ctl 0).atJoin (M.code p)).reg 0⟩ ch
        (false && ((u.ctl 0).atJoin (M.code p)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (M.code p)) none)) : Option Step) =
      some (.send 0 ⟨0, lbl, 0⟩ ch false none) := by
    simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, ite_false,
      joinLabel, Nat.or_zero, authMsg, Option.some.injEq, reduceCtorEq]
  have hvis : visibleTo u.ref (some (.send 0 ⟨((u.ctl 0).atJoin (M.code p)).reg 0,
        joinLabel (joinLabel (joinLabel lbl (((u.ctl 0).atJoin (M.code p)).lab 0))
          (if false && ((u.ctl 0).atJoin (M.code p)).rel 0 then 0
            else ((u.ctl 0).atJoin (M.code p)).lab 0))
          (((u.ctl 0).atJoin (M.code p)).ctlLab),
        ((u.ctl 0).atJoin (M.code p)).reg 0⟩ ch
        (false && ((u.ctl 0).atJoin (M.code p)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (M.code p)) none))) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_f1_class hc hInstr hentry hout hqlab ⟨href, hpcInv, hpcOther, hctlInv⟩ hstep0).1, ?_⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 0).atJoin (M.code p)).pc + 1 = head + 1
  rw [haj.1, hpc]

/-- The jump step of context `0` from an invariant state just after the head: it is a step of
    machine A through control only, the successor keeps the invariant and stands at the head. -/
theorem f1_jump_step {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head + 1) :
    ∃ d cell w v, CStep (M.code p) (M.decl p) h u
        (some (.act 0 none false d cell w false)) v ∧
      f1AInv head qlab v ∧ (v.ctl 0).pc = head := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  have hinstr : (M.code p).instr (u.ctl 0).pc = some (.jump head) := by
    rw [hpc, hInstrF]
    simp only [show ¬ (head + 1 = head) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p))
      (h.dur (.jump head) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump head))) u.wallTimeline
      (.jump head) none { ((u.ctl 0).atJoin (M.code p)) with pc := head } :=
    Exec.jump head
  have hstep0 := CStep.act (f1_not_codeFinal hout ⟨href, hpcInv, hpcOther, hctlInv⟩)
    (hout 0) (f1_started_zero ⟨href, hpcInv, hpcOther, hctlInv⟩) (href.2.1 0)
    hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_f1_class hc hInstr hentry hout hqlab ⟨href, hpcInv, hpcOther, hctlInv⟩ hstep0).1, ?_⟩
  simp only [upd, ↓reduceIte]

/-- The receive step of context `0` exists in machine A at a family program from an invariant
    state, and keeps the address of context `0`. -/
theorem f1_recv_step {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) {m : Msg}
    (hl : m.label = qlab m.qid) (hp : m.payload < 2 ^ 64) :
    ∃ v, CStep (M.code p) (M.decl p) h u (some (.env (.recv 0 m))) v ∧
      f1AInv head qlab v ∧ (v.ctl 0).pc = (u.ctl 0).pc := by
  have houtStep : OutsideStep (M.decl p) h h.confined h.faults h.crashes u.ref
      (.recv 0 m) :=
    ⟨f1_started_zero hu, by rw [hqlab]; exact hl, hp⟩
  obtain ⟨v, hstep⟩ : ∃ v, CStep (M.code p) (M.decl p) h u
      (some (.env (.recv 0 m))) v :=
    ⟨_, CStep.env houtStep⟩
  refine ⟨v, hstep, (cstep_f1_class hc hInstr hentry hout hqlab hu hstep).1, ?_⟩
  cases hstep with
  | env _ =>
    rfl

/-- The crash step exists in machine A at a family program from an invariant state when the
    hardware crashes, and lands context `0` at its entry, the head. -/
theorem f1_crash_step {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false) (hcr : h.crashes = true)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) :
    ∃ v, CStep (M.code p) (M.decl p) h u (some (.env .crash)) v ∧
      f1AInv head qlab v ∧ (v.ctl 0).pc = head := by
  have houtStep : OutsideStep (M.decl p) h h.confined h.faults h.crashes u.ref .crash :=
    hcr
  obtain ⟨v, hstep⟩ : ∃ v, CStep (M.code p) (M.decl p) h u
      (some (.env .crash)) v :=
    ⟨_, CStep.env houtStep⟩
  refine ⟨v, hstep, (cstep_f1_class hc hInstr hentry hout hqlab hu hstep).1, ?_⟩
  cases hstep with
  | env _ =>
    simp only [afterOutside, Ctl.init, hentry]

/-- Reading a family allowed step does not depend on the state or on the events read so far. -/
theorem f1_readStep_eq_of_allowed {lbl ch : Nat} {qlab : Nat → Nat} {r : Step}
    (hr : f1AllowedStep lbl ch qlab r) (σ σ' : State) (evs evs' : List Ev) :
    AB.readStep σ evs r = AB.readStep σ' evs' r := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> rfl

/-- Reading a run of family allowed steps after events already read appends those events. -/
theorem f1_readRun_append_allowed {lbl ch : Nat} {qlab : Nat → Nat} {σ : State}
    {acc : List Ev} {rs : List Step}
    (hallow : ∀ st ∈ rs, f1AllowedStep lbl ch qlab st) :
    AB.readRun σ acc rs = acc ++ AB.readRun σ [] rs := by
  induction rs generalizing σ acc with
  | nil =>
    simp only [AB.readRun, List.append_nil]
  | cons r rs ih =>
    have hr : f1AllowedStep lbl ch qlab r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, f1AllowedStep lbl ch qlab st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    calc AB.readRun σ acc (r :: rs) =
          AB.readRun (r.apply σ) (acc ++ [AB.readStep σ acc r]) rs := rfl
      _ = (acc ++ [AB.readStep σ acc r]) ++ AB.readRun (r.apply σ) [] rs := ih htail
      _ = acc ++ ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) := by
          rw [f1_readStep_eq_of_allowed hr σ σ acc [], List.append_assoc]
      _ = acc ++ AB.readRun σ [] (r :: rs) := by
          simp only [AB.readRun, List.nil_append]
          rw [show AB.readRun (r.apply σ) [AB.readStep σ [] r] rs =
            [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs from ih htail]

/-- The surviving events of the reading of a run of family allowed steps are the surviving
    events of the steps, read one by one. -/
theorem f1_scSurvEvs_readRun {lbl ch : Nat} {qlab : Nat → Nat} {rs : List Step}
    (hallow : ∀ st ∈ rs, f1AllowedStep lbl ch qlab st) (σ : State) (c : Ctx) :
    scSurvEvs (AB.readRun σ [] rs) c =
      rs.filterMap (fun r => scSurvEv c (stepEv r)) := by
  induction rs generalizing σ with
  | nil =>
    rfl
  | cons r rs ih =>
    have hr : f1AllowedStep lbl ch qlab r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, f1AllowedStep lbl ch qlab st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    have h1 : AB.readRun σ [] (r :: rs) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs := by
      simp only [AB.readRun, List.nil_append]
      exact f1_readRun_append_allowed htail
    calc scSurvEvs (AB.readRun σ [] (r :: rs)) c
        = scSurvEvs ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) c := by
          rw [h1]
      _ = scSurvEvs [AB.readStep σ [] r] c ++
            scSurvEvs (AB.readRun (r.apply σ) [] rs) c := by
          simp only [scSurvEvs, List.filterMap_append]
      _ = scSurvEvs [stepEv r] c ++
            rs.filterMap (fun r => scSurvEv c (stepEv r)) := by
          rw [show AB.readStep σ [] r = stepEv r from
            f1_readStep_eq_of_allowed hr σ (M0.start p0) [] [], ih htail (r.apply σ)]
      _ = (r :: rs).filterMap (fun r => scSurvEv c (stepEv r)) := by
          cases h : scSurvEv c (stepEv r) with
          | none =>
            simp only [scSurvEvs, h, List.filterMap_cons, List.filterMap_nil,
              Option.toList_none, List.nil_append, List.append_nil]
          | some b =>
            simp only [scSurvEvs, h, List.filterMap_cons, List.filterMap_nil,
              Option.toList_some, List.append_nil, List.cons_append, List.nil_append]

/-- The send of context `0` at label `lbl` on channel `ch` contributes itself to its own
    filtered thread, nothing elsewhere. -/
theorem f1_scFilteredEv_send {lbl ch : Nat} {c : Ctx} :
    scFilteredEv c (.send 0 ⟨0, lbl, 0⟩ ch false none) =
      if c = 0 then [.send 0 ⟨0, lbl, 0⟩ ch false none] else [] := by
  by_cases hc : c = 0
  · subst hc
    have hsurv : scSurvEv 0 (.send 0 ⟨0, lbl, 0⟩ ch false none) =
        some (.send 0 ⟨0, lbl, 0⟩ ch false none) :=
      scSurvEv_of_cond ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    simp only [scFilteredEv, hsurv, Option.toList_some, List.filter_cons,
      Ev.quietTick, Bool.not_false, eq_self_iff_true, ↓reduceIte, List.filter_nil]
  · have hnone : scSurvEv c (.send 0 ⟨0, lbl, 0⟩ ch false none) = none := by
      apply scSurvEv_none_of_not
      rintro ⟨-, hdisj⟩
      rcases hdisj with hh | ⟨hctx, -⟩
      · cases hh
      · exact hc hctx.symm
    simp only [scFilteredEv, hnone, Option.toList_none, List.filter_nil, hc,
      ↓reduceIte]

/-- The reading of the family send step is the send event. -/
theorem f1_stepEv_send {lbl ch : Nat} :
    stepEv (.send 0 ⟨0, lbl, 0⟩ ch false none) = .send 0 ⟨0, lbl, 0⟩ ch false none := rfl

/-- A surviving event of a family execution in B for a context other than `0` is a crash. -/
theorem f1_crash_of_survForm {head lbl ch : Nat} {qlab : Nat → Nat} {c : Ctx} (hc : c ≠ 0)
    {e : Ev} (h : f1BEventForm head lbl ch qlab e)
    (htim : e.timing = false) (hdisj : e = .crash ∨ (e.ctx = c ∧ e.ofHw = false)) :
    e = .crash := by
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rcases hdisj with hh | ⟨hctx, -⟩
    · cases hh
    · exact absurd hctx.symm hc
  · rcases hdisj with hh | ⟨hctx, -⟩
    · cases hh
    · exact absurd hctx.symm hc
  · simp only [Ev.timing, Bool.true_eq_false] at htim
  · rcases hdisj with hh | ⟨hctx, -⟩
    · cases hh
    · exact absurd hctx.symm hc
  · rfl
  · simp only [Ev.timing, Bool.true_eq_false] at htim
  · rcases hdisj with hh | ⟨-, hof⟩
    · cases hh
    · simp only [Ev.ofHw, Bool.true_eq_false] at hof
  · simp only [Ev.timing, Bool.true_eq_false] at htim
  · simp only [Ev.timing, Bool.true_eq_false] at htim
  · simp only [Ev.timing, Bool.true_eq_false] at htim

/-- The surviving events of a family execution are those of its thread of context `0`. -/
theorem f1_scSurvListX_eq_filterMap {head lbl ch : Nat} {qlab : Nat → Nat} {x : Execution}
    (hx : x.WellFormed)
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e)
    {evs : List (Nat × Ev)} (hev : x.EventsOf 0 evs) (c : Ctx) :
    scSurvListX x c = evs.filterMap (fun p => scSurvEv c p.2) := by
  have hfilterEq : evs.filterMap (fun p => scSurvEv c p.2) =
      (evs.filter (fun p => (scSurvEv c p.2).isSome)).map
        (fun p => (scSurvEv c p.2).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  have hsortedIdx : (scIdxX x c).SortedLT :=
    ((List.sortedLT_range x.size).pairwise.filter _).sortedLT
  have hsortedPairs : ((evs.filter (fun p => (scSurvEv c p.2).isSome)).map
      Prod.fst).SortedLT := by
    have hpw : (evs.filter (fun p => (scSurvEv c p.2).isSome)).Pairwise
        (fun p q => p.1 < q.1) :=
      (hev.2.2.filter _).imp (fun {p q} hpq => hx.hbForward p.1 q.1 hpq)
    exact (hpw.map Prod.fst (fun {p q} hpq => hpq)).sortedLT
  have hidxEq : scIdxX x c =
      (evs.filter (fun p => (scSurvEv c p.2).isSome)).map Prod.fst := by
    apply List.SortedLT.eq_of_mem_iff hsortedIdx hsortedPairs
    · intro i
      constructor
      · intro hi
        obtain ⟨e, he, htim, hdisj⟩ := (mem_scIdxX hx).mp hi
        have hmem : (i, e) ∈ evs := by
          by_cases hcrash : e = .crash
          · exact hev.1 i e he (Or.inr hcrash)
          · have hctx : e.ctx = c ∧ e.ofHw = false := by
              rcases hdisj with hh | hh
              · exact absurd hh hcrash
              · exact hh
            by_cases hc0 : c = 0
            · subst hc0
              exact hev.1 i e he (Or.inl ⟨hctx.1, hctx.2⟩)
            · have hcrashE := f1_crash_of_survForm hc0 (hform i e he) htim hdisj
              exact hev.1 i e he (Or.inr hcrashE)
        have hsurv : (scSurvEv c e).isSome = true :=
          scSurvEv_isSome.mpr ⟨htim, hdisj⟩
        exact List.mem_map.mpr ⟨(i, e), List.mem_filter.mpr ⟨hmem, hsurv⟩, rfl⟩
      · intro hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        obtain ⟨hpEv, hpSurv⟩ := List.mem_filter.mp hp
        obtain ⟨hevEq, -⟩ := hev.2.1 p hpEv
        obtain ⟨htim, hdisj⟩ := scSurvEv_isSome.mp hpSurv
        exact (mem_scIdxX hx).mpr ⟨p.2, hevEq, htim, hdisj⟩
  have hsurvEq : scSurvListX x c = (scIdxX x c).map
      (fun i => ((x.event i).bind (scSurvEv c)).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  rw [hsurvEq, hfilterEq, hidxEq, List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨hevEq, -⟩ := hev.2.1 p (List.mem_filter.mp hp).1
  obtain ⟨htim, hdisj⟩ := scSurvEv_isSome.mp (List.mem_filter.mp hp).2
  simp only [Function.comp_def]
  rw [hevEq]
  simp only [Option.bind_some, scSurvEv_of_cond ⟨htim, hdisj⟩, Option.getD_some]

end Gabbro.Core.Goal.M1.FamB4
