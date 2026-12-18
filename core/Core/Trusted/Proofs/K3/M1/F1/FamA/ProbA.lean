module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.ObsA
public import Core.Trusted.Proofs.K3.A.PortableA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistic pairing of traces over machine A for the F1 family (assignment K3-W1a):
  traces whose steps differ only in secret receipt payloads, with the same low
  observations.  This is the coupling behind probabilistic noninterference over A.
-/

/-- Two read events correspond for the probabilistic coupling when they are equal and not
    a receipt, or both receipts with the same context, question and label, the mate's
    payload equal whenever the label flows to `ℓ`, and a word payload. -/
def F1ProbEvCorr (ℓ : Nat) (ev ev' : Ev) : Prop :=
  (∃ c m mv, ev = .recv c (AB.toMessage m) ∧ ev' = .recv c (AB.toMessage mv) ∧
    mv.qid = m.qid ∧ mv.label = m.label ∧ (Flows m.label ℓ → mv.payload = m.payload) ∧
    mv.payload < 2 ^ 64) ∨
  (ev' = ev ∧ ∀ c (m : Msg), ev ≠ .recv c (AB.toMessage m))

/-- The optional-event version. -/
def F1ProbEvCorrOpt (ℓ : Nat) (e e' : Option CEv) : Prop :=
  (∃ c m mv, e = some (.env (.recv c m)) ∧ e' = some (.env (.recv c mv)) ∧
    mv.qid = m.qid ∧ mv.label = m.label ∧ (Flows m.label ℓ → mv.payload = m.payload) ∧
    mv.payload < 2 ^ 64) ∨
  (e' = e ∧ ∀ c (m : Msg), e ≠ some (.env (.recv c m)))

/-- Two reference steps correspond for the probabilistic coupling. -/
def F1ProbStepCorr (ℓ : Nat) (r r' : Step) : Prop :=
  (∃ c m mv, r = .recv c m ∧ r' = .recv c mv ∧ mv.qid = m.qid ∧ mv.label = m.label ∧
    (Flows m.label ℓ → mv.payload = m.payload) ∧ mv.payload < 2 ^ 64) ∨
  (∃ c pc n cell cell' w sc ds, r = .spec c pc n cell w sc ds ∧
    r' = .spec c pc n cell' w sc ds ∧ cell = cell') ∨
  (r' = r ∧ ∀ c (m : Msg), r ≠ .recv c m)

/-- A trace and its probabilistic mate. -/
inductive F1PairTraceProb (code : Code) (decl : Decl) (h : Hw) (K ℓ : Nat) :
    CSys → CSys → List (Option CEv × CSys) → List (Option CEv × CSys) → Prop where
  | nil {u v : CSys} (hp : F1Pair (F1ZeroMsg ℓ) decl K u v) :
      F1PairTraceProb code decl h K ℓ u v [] []
  | cons {u v : CSys} {e e' : Option CEv} {w w' : CSys} {tr tr' : List (Option CEv × CSys)}
      (hp : F1Pair (F1ZeroMsg ℓ) decl K u v)
      (hs : CStep code decl h u e w) (hs' : CStep code decl h v e' w')
      (he : F1ProbEvCorrOpt ℓ e e') (hp' : F1Pair (F1ZeroMsg ℓ) decl K w w')
      (ht : F1PairTraceProb code decl h K ℓ w w' tr tr') :
      F1PairTraceProb code decl h K ℓ u v ((e, w) :: tr) ((e', w') :: tr')

/-- The right trace of a probabilistically paired trace is a trace. -/
theorem F1PairTraceProb.trace_right {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') : Trace (CStep code decl h) v tr' := by
  induction hp with
  | nil => exact Trace.nil _
  | cons _ _ hs' _ _ _ ih => exact Trace.cons hs' ih

/-- The left trace of a probabilistically paired trace is a trace. -/
theorem F1PairTraceProb.trace_left {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') : Trace (CStep code decl h) u tr := by
  induction hp with
  | nil => exact Trace.nil _
  | cons _ hs _ _ _ _ ih => exact Trace.cons hs ih

/-- Appending probabilistically paired traces. -/
theorem F1PairTraceProb.append {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (h1 : F1PairTraceProb code decl h K ℓ u v tr tr') {suf suf' : List (Option CEv × CSys)}
    (h2 : F1PairTraceProb code decl h K ℓ (F1EndState u tr) (F1EndState v tr') suf suf') :
    F1PairTraceProb code decl h K ℓ u v (tr ++ suf) (tr' ++ suf') := by
  induction h1 with
  | nil => exact h2
  | cons hp hs hs' he hp' _ ih => exact F1PairTraceProb.cons hp hs hs' he hp' (ih h2)

/-- Probabilistic pairing of end states. -/
theorem F1PairTraceProb.end_pair {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') :
    F1Pair (F1ZeroMsg ℓ) decl K (F1EndState u tr) (F1EndState v tr') := by
  induction hp with
  | nil hp0 => exact hp0
  | cons _ _ _ _ _ _ ih => exact ih

/-- Probabilistically paired traces have the same length. -/
theorem F1PairTraceProb.length_eq {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') : tr.length = tr'.length := by
  induction hp with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

/-- Taking prefixes of probabilistically paired traces. -/
theorem F1PairTraceProb.take {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') (j : Nat) :
    F1PairTraceProb code decl h K ℓ u v (tr.take j) (tr'.take j) := by
  induction hp generalizing j with
  | nil hp0 =>
    cases j with
    | zero => exact F1PairTraceProb.nil hp0
    | succ j => exact F1PairTraceProb.nil hp0
  | cons hp0 hs hs' he hp' _ ih =>
    cases j with
    | zero => exact F1PairTraceProb.nil hp0
    | succ j => exact F1PairTraceProb.cons hp0 hs hs' he hp' (ih j)

/-- Corresponding events have the same tick, presence and context. -/
theorem f1ProbEvCorr_tickOf {ℓ : Nat} {ev ev' : Ev} (h : F1ProbEvCorr ℓ ev ev') :
    Ev.tickOf ev = Ev.tickOf ev' := by
  rcases h with ⟨c, m, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, -⟩ <;> rfl

theorem f1ProbEvCorr_hasTick {ℓ : Nat} {ev ev' : Ev} (h : F1ProbEvCorr ℓ ev ev') :
    Ev.hasTick ev = Ev.hasTick ev' := by
  rcases h with ⟨c, m, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, -⟩ <;> rfl

theorem f1ProbEvCorr_ctx {ℓ : Nat} {ev ev' : Ev} (h : F1ProbEvCorr ℓ ev ev') :
    Ev.ctx ev = Ev.ctx ev' := by
  rcases h with ⟨c, m, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- Lists of probabilistically corresponding events. -/
inductive F1ProbEvCorrList (ℓ : Nat) : List Ev → List Ev → Prop where
  | nil : F1ProbEvCorrList ℓ [] []
  | cons {a a' : Ev} {l l' : List Ev} (h : F1ProbEvCorr ℓ a a') (t : F1ProbEvCorrList ℓ l l') :
      F1ProbEvCorrList ℓ (a :: l) (a' :: l')

/-- Correspondence appends. -/
theorem F1ProbEvCorrList.append {ℓ : Nat} {l1 l1' l2 l2' : List Ev}
    (h1 : F1ProbEvCorrList ℓ l1 l1') (h2 : F1ProbEvCorrList ℓ l2 l2') :
    F1ProbEvCorrList ℓ (l1 ++ l2) (l1' ++ l2') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact F1ProbEvCorrList.cons h ih

/-- Corresponding event lists have the same length. -/
theorem F1ProbEvCorrList.length_eq {ℓ : Nat} {l l' : List Ev}
    (h : F1ProbEvCorrList ℓ l l') : l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- Corresponding events at an index correspond. -/
theorem F1ProbEvCorrList.getElem_corr {ℓ : Nat} {l l' : List Ev}
    (h : F1ProbEvCorrList ℓ l l') :
    ∀ (i : Nat) {a : Ev}, l[i]? = some a → ∃ a', l'[i]? = some a' ∧ F1ProbEvCorr ℓ a a' := by
  induction h with
  | nil =>
    intro i a hi
    simp only [List.getElem?_nil] at hi
    cases hi
  | cons hhead _ ih =>
    intro i a hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨_, rfl, hhead⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact ih j hi

/-- One step from a faulty state transforms to a step from its fault mate with the same
    event, or is deleted when it is a memory fault (the mate then stands against the
    faulted successor).  Adapted from `f1_step_transform` (`PairA`). -/
theorem f1_fault_step {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch)
    {h : Hw} (hc : h.cpuFaults = false) {u v : CSys} (hpair : F1FaultPair decl K u v)
    {e : Option CEv} {w : CSys} (hs : CStep code decl h u e w) :
    (∃ l vv, e = some (.env (.fault l vv)) ∧ F1FaultPair decl K w v) ∨
      (∃ e' w', CStep code decl h v e' w' ∧ e' = e ∧ F1FaultPair decl K w w' ∧
        ∀ st ∈ CEv.emit e, F1AllowedNF decl Ls Ch st) := by
  obtain ⟨huInv, hvInv, hpCtl, hpUarch, hpTimeline, hpState, huSec, huWri, hvSec, hvWri⟩ :=
    hpair
  obtain ⟨hpCells, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU, hpKeysO,
    hpLocks, hpAsked, hpMarked, hpDirty, hpPrompted, hpAskedBy, hpLockRank, hpSecretW,
    hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom, hpNextT, hpServing,
    hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner, hpForced, hpDurRegion,
    hpArchElapsed, hpReceived⟩ := hpState
  have hpCtl0 : (u.ctl 0) = (v.ctl 0) := congrFun hpCtl 0
  have hpDom0 : u.ref.dom 0 = v.ref.dom 0 := congrFun hpDom 0
  have hpWall : u.wallTimeline = v.wallTimeline := by
    simp only [CSys.wallTimeline, hpTimeline]
  obtain ⟨-, -, -, -, -, -, -, huAB, huPrompted, huDirty, -⟩ := huInv.1
  obtain ⟨-, -, -, -, -, -, -, hvAB, hvPrompted, hvDirty, -⟩ := hvInv.1
  cases hs with
  | act hfin hout' hstarted hended hinstr hexec =>
    have hc0 := f1_ctx_eq_zero huInv hstarted
    subst hc0
    obtain (⟨hpcU, rfl⟩ | ⟨hpcU, rfl⟩) := hF.cases _ _ hinstr
    · have hpcV : (v.ctl 0).pc = K := by
        rw [← hpCtl0]
        exact hpcU
      obtain ⟨d', cell', w', v', hstep', hinv', -⟩ := f1_send_step hF hc hvInv hpcV
      have hinvW : F1Inv decl K _ :=
        (cstep_f1_class hF.cases hF.entry hF.outside hc huInv
          (CStep.act hfin hout' hstarted hended hinstr hexec)).1
      cases hexec
      obtain ⟨e0, v0, hs0, he0e, hv0eq⟩ : ∃ e0 v0, CStep code decl h v e0 v0 ∧
          e0 = some (.act 0 (some (.send 0 ⟨0, Ls, 0⟩ Ch false none)) true d' cell' w' false) ∧
          v0 = v' := ⟨_, v', hstep', rfl, rfl⟩
      cases hs0 with
      | act hf' ho' hs' he' hi' hx' =>
        simp only [Option.some.injEq, CEv.act.injEq] at he0e
        obtain ⟨hcEq, -, -, -, -, -, -⟩ := he0e
        subst hcEq
        obtain (⟨-, rfl⟩ | ⟨hpcbad, -⟩) := hF.cases _ _ hi'
        · cases hx'
          rw [← hv0eq] at hinv'
          have hlEq : (((u.ctl 0).atJoin code).next) = (((v.ctl 0).atJoin code).next) :=
            congrArg (fun c : Ctl => (c.atJoin code).next) hpCtl0
          have hdEq : h.dur (.send 0 0 Ls Ch false none)
              (u.uarch (h.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.send 0 0 Ls Ch false none)) =
            h.dur (.send 0 0 Ls Ch false none)
              (v.uarch (h.timingCell (v.ref.dom 0)))
              (ctlView (v.ctl 0) (.send 0 0 Ls Ch false none)) := by
            rw [hpUarch, hpDom0, hpCtl0]
          refine Or.inr ⟨_, _, CStep.act hf' ho' hs' he' hi' (Exec.send 0 0 Ls Ch false none), ?_,
            ?_, ?_⟩
          · simp only [authMsg, ← hpCtl0, ← hpUarch, ← hpDom, visibleTo]
          · refine ⟨hinvW, hinv', ?_, ?_, ?_, ?_, huSec, huWri, hvSec, hvWri⟩
            · rw [hlEq, hpCtl]
            · have hcellEq : h.timingCell (u.ref.dom 0) = h.timingCell (v.ref.dom 0) := by
                rw [hpDom0]
              rw [hlEq, hpCtl0, hpUarch, hcellEq]
            · simp only [applyOpt, apply_send_eq]
              rw [hdEq, hpTimeline, hpDom0]
            · refine ⟨hpCells, hpHeld, hpDom, hpEnded, hpEvents, ?_, hpNonces, hpKeysU, hpKeysO,
                hpLocks, hpAsked, hpMarked, hpDirty, hpPrompted, hpAskedBy, hpLockRank,
                hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom,
                hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator,
                hpSpawner, hpForced, hpDurRegion, ?_, hpReceived⟩
              · simp only [Step.apply, applyOpt, apply_send_eq, State.charge]
                rw [hdEq, hpElapsed, hpDom]
              · simp only [Step.apply, applyOpt, apply_send_eq, State.charge]
                rw [hdEq, hpArchElapsed, hpDom]
          · intro st hst
            obtain ⟨hctlReg0, hctlLab0, -, -, -, -, -, -, hctl0⟩ := huInv.2.2.2 0 0
            have haj := ctl_atJoin_fields hctl0 code
            have hregA : ((u.ctl 0).atJoin code).reg 0 = 0 := (haj.2.1 0).trans hctlReg0
            have hlabA : ((u.ctl 0).atJoin code).lab 0 = 0 := (haj.2.2.1 0).trans hctlLab0
            have hctlLabA : ((u.ctl 0).atJoin code).ctlLab = 0 := by
              simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
            simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
              List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
            rcases hst with rfl | rfl | rfl
            · refine Or.inl ?_
              simp only [hregA, hlabA, hctlLabA, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                ite_false, joinLabel_zero_right, authMsg]
            · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · omega
      | env _ => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | spec _ _ _ _ _ _ _ => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | noise _ => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | glitch _ hcpu2 _ _ _ =>
        rw [hc] at hcpu2
        cases hcpu2
    · have hpcV : (v.ctl 0).pc = K + 1 := by
        rw [← hpCtl0]
        exact hpcU
      obtain ⟨d', cell', w', v', hstep', hinv', -⟩ := f1_jump_step hF hc hvInv hpcV
      have hinvW : F1Inv decl K _ :=
        (cstep_f1_class hF.cases hF.entry hF.outside hc huInv
          (CStep.act hfin hout' hstarted hended hinstr hexec)).1
      cases hexec
      obtain ⟨e0, v0, hs0, he0e, hv0eq⟩ : ∃ e0 v0, CStep code decl h v e0 v0 ∧
          e0 = some (.act 0 none false d' cell' w' false) ∧ v0 = v' := ⟨_, v', hstep', rfl, rfl⟩
      cases hs0 with
      | act hf' ho' hs' he' hi' hx' =>
        simp only [Option.some.injEq, CEv.act.injEq] at he0e
        obtain ⟨hcEq, -, -, -, -, -, -⟩ := he0e
        subst hcEq
        obtain (⟨hpcbad, -⟩ | ⟨-, rfl⟩) := hF.cases _ _ hi'
        · omega
        · cases hx'
          rw [← hv0eq] at hinv'
          have hlEq : ({ ((u.ctl 0).atJoin code) with pc := K }) =
              ({ ((v.ctl 0).atJoin code) with pc := K }) := by
            rw [hpCtl0]
          have hdEq : h.dur (.jump K) (u.uarch (h.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.jump K)) =
            h.dur (.jump K) (v.uarch (h.timingCell (v.ref.dom 0)))
              (ctlView (v.ctl 0) (.jump K)) := by
            rw [hpUarch, hpDom0, hpCtl0]
          refine Or.inr ⟨_, _, CStep.act hf' ho' hs' he' hi' (Exec.jump K), ?_, ?_, ?_⟩
          · simp only [← hpCtl0, ← hpUarch, ← hpDom, visibleTo]
          · refine ⟨hinvW, hinv', ?_, ?_, ?_, ?_, huSec, huWri, hvSec, hvWri⟩
            · rw [hlEq, hpCtl]
            · have hcellEq : h.timingCell (u.ref.dom 0) = h.timingCell (v.ref.dom 0) := by
                rw [hpDom0]
              rw [hlEq, hpCtl0, hpUarch, hcellEq]
            · simp only [applyOpt]
              rw [hdEq, hpTimeline, hpDom0]
            · refine ⟨hpCells, hpHeld, hpDom, hpEnded, hpEvents, ?_, hpNonces, hpKeysU, hpKeysO,
                hpLocks, hpAsked, hpMarked, hpDirty, hpPrompted, hpAskedBy, hpLockRank,
                hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom,
                hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator,
                hpSpawner, hpForced, hpDurRegion, ?_, hpReceived⟩
              · simp only [Step.apply, applyOpt, State.charge]
                rw [hdEq, hpElapsed, hpDom]
              · simp only [Step.apply, applyOpt, State.charge]
                rw [hdEq, hpArchElapsed, hpDom]
          · intro st hst
            simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
              List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
            rcases hst with rfl | rfl
            · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      | env _ => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | spec _ _ _ _ _ _ _ => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | noise _ => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | glitch _ hcpu2 _ _ _ =>
        rw [hc] at hcpu2
        cases hcpu2
  | env hout =>
    rcases outsideStep_f1_class hF.outside huInv.1 hout with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, vv, rfl, hv⟩)
    · subst hc0
      have hout' : OutsideStep decl h h.confined h.faults h.crashes v.ref (.recv 0 m) :=
        ⟨f1_started_zero hvInv, hl, hp⟩
      have hinvW : F1Inv decl K _ :=
        (cstep_f1_class hF.cases hF.entry hF.outside hc huInv (CStep.env hout)).1
      refine Or.inr ⟨_, _, CStep.env hout', ?_, ?_,
        ?_⟩
      · rfl
      · refine ⟨hinvW, ?_, ?_, hpUarch, hpTimeline, ?_, huSec, huWri, hvSec, hvWri⟩
        · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv
            (CStep.env hout') :
            F1Inv decl K ⟨Step.apply v.ref Step.crash,
              afterOutside code Step.crash v.ctl, v.uarch, v.timeline⟩).1
        · simp only [afterOutside, hpCtl]
        · refine ⟨hpCells, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU,
            hpKeysO, hpLocks, hpAsked, hpMarked, hpDirty, ?_, hpAskedBy, hpLockRank, hpSecretW,
            hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom, hpNextT, hpServing,
            hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner, hpForced, hpDurRegion,
            hpArchElapsed, ?_⟩
          · simp only [Step.apply, huAB, hvAB, List.not_mem_nil, ↓reduceIte, huPrompted,
              hvPrompted]
          · simp only [Step.apply, hpReceived]
      · intro st hst
        simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons,
          List.not_mem_nil, or_false] at hst
        subst hst
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
    · have hinvW : F1Inv decl K ⟨Step.apply u.ref Step.crash,
          afterOutside code Step.crash u.ctl, u.uarch, u.timeline⟩ :=
        (cstep_f1_class hF.cases hF.entry hF.outside hc huInv (CStep.env hout)).1
      have hout' : OutsideStep decl h h.confined h.faults h.crashes v.ref
          Step.crash := hout
      refine Or.inr ⟨_, _, CStep.env hout, ?_, ?_, ?_⟩
      · rfl
      · refine ⟨hinvW, ?_, rfl, hpUarch, hpTimeline, ?_, ?_, ?_, ?_, ?_⟩
        · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv
            (CStep.env hout') :
            F1Inv decl K ⟨Step.apply v.ref Step.crash,
              afterOutside code Step.crash v.ctl, v.uarch, v.timeline⟩).1
        · refine ⟨?_, rfl, hpStartDom, rfl, hpEvents, hpElapsed, hpNonces, hpKeysU, hpKeysO,
            rfl, rfl, rfl, rfl, rfl, rfl, hpLockRank, ?_, ?_, rfl, hpAcqAt, hpAcqDom, hpShared,
            hpStartDom, hpNextT, hpNextT, rfl, hpBypass, rfl, hpRevoked, hpCreator, rfl, rfl,
            hpDurRegion, hpArchElapsed, rfl⟩
          · simp only [Step.apply]
            rw [hpCells]
          · simp only [Step.apply, huSec, hvSec, List.filter_nil]
          · simp only [Step.apply, huWri, hvWri, List.filter_nil]
        · simp only [Step.apply, huSec, List.filter_nil]
        · simp only [Step.apply, huWri, List.filter_nil]
        · simp only [Step.apply, hvSec, List.filter_nil]
        · simp only [Step.apply, hvWri, List.filter_nil]
      · intro st hst
        simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons,
          List.not_mem_nil, or_false] at hst
        subst hst
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · have hinvW : F1Inv decl K _ :=
        (cstep_f1_class hF.cases hF.entry hF.outside hc huInv (CStep.env hout)).1
      have hout' : OutsideStep decl h h.confined h.faults h.crashes v.ref (.writeBack l) :=
        hout
      refine Or.inr ⟨_, _, CStep.env hout', ?_, ?_,
        ?_⟩
      · rfl
      · refine ⟨hinvW, ?_, ?_, hpUarch, hpTimeline, ?_, huSec, huWri, hvSec, hvWri⟩
        · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv
            (CStep.env hout') :
            F1Inv decl K ⟨Step.apply v.ref Step.crash,
              afterOutside code Step.crash v.ctl, v.uarch, v.timeline⟩).1
        · simp only [afterOutside, hpCtl]
        · refine ⟨hpCells, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU,
            hpKeysO, hpLocks, hpAsked, hpMarked, ?_, hpPrompted, hpAskedBy, hpLockRank,
            hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom, hpNextT,
            hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner, hpForced,
            hpDurRegion, hpArchElapsed, hpReceived⟩
          simp only [Step.apply]
          rw [hpDirty]
      · intro st hst
        simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons,
          List.not_mem_nil, or_false] at hst
        subst hst
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
    · refine Or.inl ⟨l, vv, rfl, ?_⟩
      have hinvW : F1Inv decl K _ :=
        (cstep_f1_class hF.cases hF.entry hF.outside hc huInv (CStep.env hout)).1
      refine ⟨hinvW, hvInv, ?_, hpUarch, hpTimeline, ?_, ?_, ?_, hvSec, hvWri⟩
      · exact hpCtl
      · refine ⟨hpCells, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU,
          hpKeysO, hpLocks, hpAsked, hpMarked, ?_, hpPrompted, hpAskedBy, hpLockRank, ?_, ?_,
          hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom, hpNextT, hpServing, hpTicket,
          hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner, hpForced, hpDurRegion,
          hpArchElapsed, hpReceived⟩
        · simp only [Step.apply, huDirty, hvDirty, List.filter_nil]
        · simp only [Step.apply, huSec, hvSec]
          split
          · simp only [List.filter_nil]
          · rfl
        · simp only [Step.apply, huWri, hvWri]
          split
          · simp only [List.filter_nil]
          · rfl
      · simp only [Step.apply, huSec]
        split
        · simp only [List.filter_nil]
        · rfl
      · simp only [Step.apply, huWri]
        split
        · simp only [List.filter_nil]
        · rfl
  | spec hfin hout' hstarted hended hpcEq hwin htrans =>
    rename_i pcS nS wS dsS scS
    have hc0 := f1_ctx_eq_zero huInv hstarted
    subst hc0
    have hpcV : (u.ctl 0).pc = (v.ctl 0).pc := by
      rw [hpCtl0]
    have htransV : Transient code h v.ref 0 v.wallTimeline [] []
        nS { (v.ctl 0) with pc := pcS }
        (v.uarch (h.timingCell (v.ref.dom 0))) wS dsS scS := by
      rw [← hpCtl0, ← hpUarch, ← hpDom, ← hpWall]
      exact f1_transient_transport hF htrans
    have hinvW : F1Inv decl K _ :=
      (cstep_f1_class hF.cases hF.entry hF.outside hc huInv
        (CStep.spec hfin hout' hstarted hended hpcEq hwin htrans)).1
    have hstepV := CStep.spec (f1_not_codeFinal hF.outside hvInv) (hF.outside 0)
      (f1_started_zero hvInv) (hvInv.1.2.1 0) (hpcEq.trans hpcV) hwin htransV
    refine Or.inr ⟨_, _, hstepV, ?_, ?_, ?_⟩
    · simp only [← hpDom]
    · refine ⟨hinvW, ?_, hpCtl, ?_, ?_, ?_, huSec, huWri, hvSec, hvWri⟩
      · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv hstepV).1
      · rw [hpUarch, hpDom0]
      · rw [hpTimeline, hpDom0]
      · refine ⟨hpCells, hpHeld, hpDom, hpEnded, hpEvents, ?_, hpNonces, hpKeysU, hpKeysO,
          hpLocks, hpAsked, hpMarked, hpDirty, hpPrompted, hpAskedBy, hpLockRank, hpSecretW,
          hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom, hpNextT, hpServing,
          hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner, hpForced, hpDurRegion,
          hpArchElapsed, hpReceived⟩
        simp only [Step.apply, State.charge]
        rw [hpElapsed, hpDom]
    · intro st hst
      simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons,
        List.not_mem_nil, or_false] at hst
      subst hst
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, _, wS, scS, dsS, rfl⟩))))))
  | noise htouches =>
    rename_i cellS wS
    have hinvW : F1Inv decl K _ :=
      (cstep_f1_class hF.cases hF.entry hF.outside hc huInv
        (CStep.noise (w := wS) htouches)).1
    have hstepV : CStep code decl h v (some (.noise cellS wS))
        ⟨v.ref, v.ctl, upd v.uarch cellS wS, v.timeline⟩ :=
      CStep.noise (w := wS) htouches
    refine Or.inr ⟨_, _, hstepV, rfl, ?_, ?_⟩
    · refine ⟨hinvW, ?_, hpCtl, ?_, hpTimeline, ⟨hpCells, hpHeld, hpDom, hpEnded, hpEvents,
        hpElapsed, hpNonces, hpKeysU, hpKeysO, hpLocks, hpAsked, hpMarked, hpDirty, hpPrompted,
        hpAskedBy, hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared,
        hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator,
        hpSpawner, hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩, huSec, huWri, hvSec,
        hvWri⟩
      · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv hstepV).1
      · rw [hpUarch]
    · intro st hst
      simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons,
        List.not_mem_nil, or_false] at hst
      subst hst
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cellS, wS, rfl⟩))))))
  | glitch hfin hcpu hout' hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1.FamA
