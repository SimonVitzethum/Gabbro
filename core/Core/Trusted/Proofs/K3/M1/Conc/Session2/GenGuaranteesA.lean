module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.GenStepsExistA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.GuaranteesA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Per-step predicates and the A guarantees for the generalised session body
  (assignment K3-W5 r4): a per-step predicate proved at every event holds on
  the emitted run (`allSteps_reaches_sessGen`, over the shared `AllSteps`
  closures of `Session.AllStepsA`); question `0` is asked at most once
  unanswered, and at the head address nothing was asked in this start; every
  guarantee holds because every emitted step is allowed. The ask-first
  parameter can ask, the send-first parameter never asks: both satisfy the
  ask clauses at the head address, where nothing was asked in this start.
-/

/-- A per-step predicate proved at every event of a generalised session run
    holds on the emitted run. -/
theorem allSteps_reaches_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, SessGenInv outFirst u → CStep (M.code txt) (M.decl txt) h u e v →
      SessGenInv outFirst v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, SessGenInv outFirst s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    SessGenInv outFirst u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    exact ⟨hs, Session.allSteps_nil⟩
  | cons e hstep _ ih =>
    obtain ⟨hinv, hstepP⟩ := hP hs hstep
    obtain ⟨ihinv, ihall⟩ := ih hinv
    refine ⟨ihinv, ?_⟩
    have hafter := Session.ref_after_emit hstep
    rw [hafter] at ihall
    simp only [emitted, List.flatMap_cons]
    exact Session.allSteps_append hstepP ihall

/-- The question `0` is asked at most once unanswered in a generalised
    session run: the ask step stands at the head address, where nothing was
    asked in this start. -/
theorem askOnceRun_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) (M.init txt) es u) :
    AskOnceRun (M.start txt) (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_sessGen F hf hc
    (P := fun s r => match r with
      | .ask c q => s.askedBy.count (c, q) ≤
          s.received.countP (fun p => p.1 == c && p.2.qid == q)
      | _ => True)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_sessGen_class F hf hc hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, rfl, hpc, -⟩ | ⟨vv, d, cell, w, rfl, -, -, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨vv, d, cell, w, rfl, -, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) true d cell w false)) =
            [.ask 0 0, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        refine Session.allSteps_cons ?_ (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
        show u.ref.askedBy.count (0, 0) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 0)
        rw [(hu.2.2.2.2.1 hpc).1]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨0, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w true)) =
            [.tick 0 d true, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨0, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil)
    (sessGenInv_init F) hr).2
  exact hall

/-- Ask provenance in a generalised session run: an ask cites no answer, and
    the question was asked at most once unanswered when it is asked. -/
theorem askProvenance_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) (M.init txt) es u) :
    AskProvenance (M.start txt) (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_sessGen F hf hc
    (P := fun s r => askProvenanceAt s r)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_sessGen_class F hf hc hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, rfl, hpc, -⟩ | ⟨vv, d, cell, w, rfl, -, -, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨vv, d, cell, w, rfl, -, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) true d cell w false)) =
            [.ask 0 0, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        refine Session.allSteps_cons ?_ (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
        show u.ref.askedBy.count (0, 0) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 0)
        rw [(hu.2.2.2.2.1 hpc).1]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨0, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w true)) =
            [.tick 0 d true, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨0, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          (Session.allSteps_cons True.intro Session.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro (Session.allSteps_cons True.intro
          Session.allSteps_nil)
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact Session.allSteps_cons True.intro Session.allSteps_nil)
    (sessGenInv_init F) hr).2
  exact hall

/-- The A guarantees conjunct of `GabbroGoal` for the generalised session
    body: every run keeps every guarantee. -/
theorem k3m1_sessGenFam_aGuarantees {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step txt h) (M.init txt) es u → M.AGuarantees txt h es := by
  intro h _ hf hc es u hr
  have hproto := F.protocolF
  have hreach := F.reachF
  have hbudget := F.budgetF
  have hmem := F.memLimitF
  have hhold := F.holdLimitF
  have hrecover := F.recoverF
  obtain ⟨-, -, hallowed⟩ := a_class_sessGen F hf hc (sessGenInv_init F) hr
  have hask : AskOnceRun (M.start txt) (emitted CEv.emit es) :=
    askOnceRun_sessGen F hf hc hr
  have hdisj : DisjointRun (M.start txt) (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := Session.cells_none_after_sess (init := M.start txt) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := Session.cells_none_after_sess (init := M.start txt) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  refine ⟨?_, ⟨hdisj, ?_, ?_, hask, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | (show (0 : Nat) &&& 0 = 0; rfl)),
      ⟨Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (Session.allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (Session.allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (Session.allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      askProvenance_sessGen F hf hc hr,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (Session.allowed_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (Session.allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (Session.allowed_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (Session.allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, l, cw, vw, ew, hi, hj, -, -, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c, v, ev, a, d, hi, hj, -, -, -, -, -, -⟩ |
        ⟨c, v, ev, c', e, hi, hj, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c', e, hi, hj, -, -, -, -, -, -⟩)
      · exact Session.allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact Session.allowed_bind_capUsed_false hallowed hu
      · exact Session.allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact Session.allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact Session.allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact Session.allowed_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact Session.allowed_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact Session.allowed_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact Session.allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact Session.allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact Session.allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact Session.allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact Session.allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (Session.allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact Session.allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
  · intro i j c c' l r r' _ hi
    exact absurd rfl (Session.allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi)))
  · exact Session.allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact Session.allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact Session.allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact Session.allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact Session.allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact Session.allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact Session.allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> first | exact True.intro |
          exact fun rr hr' => by
            change (M.decl txt).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact Session.allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap),
          fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact Session.allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- The A guarantees conjunct of `GabbroGoal` at `p_sessC`, for a model
    elaborating by `elaborateText`. -/
theorem k3m1_sessC_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_sessC h) (M.init p_sessC) es u →
    M.AGuarantees p_sessC h es :=
  k3m1_sessGenFam_aGuarantees (sessGenFacts_p_sessC hE)

end Gabbro.Core.Goal.M1.Session2
