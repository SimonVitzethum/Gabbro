module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.ProgressA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The pairing of states used for secrecy over machine A for the F1 family (assignment
  K3-W1a): a state and its mate whose received answers have every secret payload (one not
  flowing to the observer level `ℓ`) replaced by `0`, and which agree on everything else.
  The step transformation sends every step of a run to the mate's run with secret receipts
  zeroed and every other step literally kept.  Transient runs are transported along the
  pairing: at the send and the jump, the only instructions of the family, a transient run
  depends on the starting state only through the receipt list, which it never reads.
-/

/-- A message with its payload zeroed when its label does not flow to `ℓ`. -/
def F1ZeroMsg (ℓ : Nat) (m : Msg) : Msg :=
  if Flows m.label ℓ then m else { m with payload := 0 }

/-- An event with every receipt payload mapped by `φ`. -/
def F1ZeroEv (φ : Msg → Msg) : CEv → CEv
  | .env (.recv c m) => .env (.recv c (φ m))
  | .env r => .env r
  | .act c r vv d cell w rd => .act c r vv d cell w rd
  | .spec c pc n cell w sc ds => .spec c pc n cell w sc ds
  | .noise cell w => .noise cell w
  | .glitch c pc r vv cap => .glitch c pc r vv cap

/-- The optional-event version of the payload map. -/
def F1ZeroEvOpt (φ : Msg → Msg) (e : Option CEv) : Option CEv :=
  e.map (F1ZeroEv φ)

/-- A reference step with its receipt payload zeroed when secret; the identity elsewhere
    is stated as a relation in `F1StepCorr`. -/
def F1StepCorr (φ : Msg → Msg) (r r' : Step) : Prop :=
  (∃ c m, r = .recv c m ∧ r' = .recv c (φ m)) ∨
  (r' = r ∧ ∀ c m, r ≠ .recv c m)

/-- Two reference states agree on every field except the receipts, which agree after
    mapping every payload by `ψ`. -/
def F1PairState (ψ : Msg → Msg) (s t : State) : Prop :=
  s.cells = t.cells ∧ s.word = t.word ∧ s.held = t.held ∧ s.dom = t.dom ∧
  s.ended = t.ended ∧ s.events = t.events ∧ s.elapsed = t.elapsed ∧
  s.noncesSeen = t.noncesSeen ∧ s.keysUsed = t.keysUsed ∧ s.keysOnce = t.keysOnce ∧
  s.locks = t.locks ∧ s.asked = t.asked ∧ s.marked = t.marked ∧ s.durable = t.durable ∧
  s.dirty = t.dirty ∧ s.prompted = t.prompted ∧ s.askedBy = t.askedBy ∧
  s.lockRank = t.lockRank ∧ s.secretWrites = t.secretWrites ∧ s.written = t.written ∧
  s.started = t.started ∧ s.acquiredAt = t.acquiredAt ∧ s.acquiredDom = t.acquiredDom ∧
  s.sharedCells = t.sharedCells ∧ s.startDom = t.startDom ∧ s.nextTicket = t.nextTicket ∧
  s.serving = t.serving ∧ s.ticket = t.ticket ∧ s.bypass = t.bypass ∧
  s.sinceStart = t.sinceStart ∧ s.revoked = t.revoked ∧ s.creator = t.creator ∧
  s.spawner = t.spawner ∧ s.forced = t.forced ∧ s.durRegion = t.durRegion ∧
  s.archElapsed = t.archElapsed ∧
  s.received.map (fun p => (p.1, ψ p.2)) = t.received.map (fun p => (p.1, ψ p.2))

/-- Two code states are paired at level `ℓ`: both keep the F1 invariant, and they agree on
    control, timing cells, timeline and (up to secret receipt payloads) reference state. -/
def F1Pair (ψ : Msg → Msg) (decl : Decl) (K : Nat) (u v : CSys) : Prop :=
  F1Inv decl K u ∧ F1Inv decl K v ∧ u.ctl = v.ctl ∧ u.uarch = v.uarch ∧
  u.timeline = v.timeline ∧ F1PairState ψ u.ref v.ref

/-- Zeroing a message keeps its question and label. -/
theorem f1ZeroMsg_qid {ℓ : Nat} {m : Msg} : (F1ZeroMsg ℓ m).qid = m.qid := by
  simp only [F1ZeroMsg]
  split
  · rfl
  · rfl

theorem f1ZeroMsg_label {ℓ : Nat} {m : Msg} : (F1ZeroMsg ℓ m).label = m.label := by
  simp only [F1ZeroMsg]
  split
  · rfl
  · rfl

theorem f1ZeroMsg_payload_lt {ℓ : Nat} {m : Msg} (hp : m.payload < 2 ^ 64) :
    (F1ZeroMsg ℓ m).payload < 2 ^ 64 := by
  simp only [F1ZeroMsg]
  split
  · exact hp
  · exact pow_pos (show (0 : Nat) < 2 by omega) 64

/-- Choices fit where the run stands exactly when they fit at a mate state: fitting reads
    the instruction at the address and, for a stale load, the bypass, and no load stands in
    the family body. -/
theorem f1_fits_equiv {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch)
    {h : Hw} {s s' : State} {c : Ctx} {fw : List (Loc × Nat)} {l : Ctl} {ch : TChoice} :
    ch.Fits code h s c fw l ↔ ch.Fits code h s' c fw l := by
  have key : ∀ {a b : State}, ch.Fits code h a c fw l → ch.Fits code h b c fw l := by
    intro a b hf
    cases ch with
    | step =>
      obtain ⟨i, hi1, hi2, hi3⟩ := hf
      exact ⟨i, hi1, hi2, hi3⟩
    | stale idx =>
      obtain ⟨r, k, off, order, ty, width, c', a', v, f, hinstr, -, -⟩ := hf
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases l.pc _ hinstr <;> cases hc
    | redirect pc' =>
      exact hf
    | forward idx =>
      obtain ⟨r, k, off, order, ty, width, a', v, hinstr, -, -⟩ := hf
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases l.pc _ hinstr <;> cases hc
    | pass =>
      obtain ⟨i, hi1, hi2⟩ := hf
      exact ⟨i, hi1, hi2⟩
    | alloc base =>
      rcases hf with ⟨k, size, label, kind, purpose, layout, exec, hinstr⟩ |
        ⟨k, st, size, label, kind, purpose, layout, exec, hinstr⟩ | ⟨k, st, pages, label, purpose, hinstr⟩ <;>
      (obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases l.pc _ hinstr <;> cases hc)
    | current a =>
      obtain ⟨⟨r, k, off, order, ty, width, hinstr⟩, -⟩ := hf
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases l.pc _ hinstr <;> cases hc
  exact ⟨key, key⟩

/-- A transient run at the family body transports to any mate reference state: at the send
    and the jump, the only instructions it can meet, the run reads the control only (the
    receipt list differs, and transient execution never reads it). -/
theorem f1_transient_transport {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} {s s' : State} :
    ∀ {c : Ctx} {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl}
      {w w' ds : Nat} {sc : List TChoice},
      Transient code h s c tl done fw n l w w' ds sc →
      Transient code h s' c tl done fw n l w w' ds sc := by
  intro c tl done fw n l w w' ds sc htr
  induction htr with
  | stop => exact Transient.stop
  | step hinstr htrans hpass hnotclock hexec htail ih =>
    obtain (⟨-, rfl⟩ | ⟨-, rfl⟩) := hF.cases _ _ hinstr
    · cases hexec
      exact Transient.step hinstr htrans hpass hnotclock (Exec.send 0 0 Ls Ch false none) ih
    · cases hexec
      exact Transient.step hinstr htrans hpass hnotclock (Exec.jump K) ih
  | clock hinstr _ _ _ _ =>
    obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | stale idx hinstr _ _ _ _ =>
    obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | redirect pc' hcond htail ih =>
    exact Transient.redirect pc' hcond ih
  | forward idx hinstr _ _ _ _ =>
    obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | pass hinstr hpass _ _ =>
    obtain (⟨-, rfl⟩ | ⟨-, rfl⟩) := hF.cases _ _ hinstr <;>
      simp only [Instr.passable, Bool.false_eq_true] at hpass
  | alloc base hinstr _ _ =>
    obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | allocS base hinstr _ _ =>
    obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | allocP base hinstr _ _ =>
    obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | squash hnotfits =>
    exact Transient.squash (fun hf' => hnotfits ((f1_fits_equiv hF).2 hf'))
  | current a hinstr _ _ _ =>
    obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc

/-- The step transformation: a step of machine A at F1 from a state transforms to a step
    from the mate state, with secret receipt payloads zeroed and every other step kept;
    the successors are again mates. -/
theorem f1_step_transform {code : Code} {decl : Decl} {K Ls Ch : Nat} {ψ φ : Msg → Msg}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hψφ : ∀ m, ψ (φ m) = ψ m) (hφlabel : ∀ m, (φ m).label = m.label)
    (hφqid : ∀ m, (φ m).qid = m.qid)
    (hφpay : ∀ m, m.payload < 2 ^ 64 → (φ m).payload < 2 ^ 64)
    {u v : CSys} (hpair : F1Pair ψ decl K u v) {e : Option CEv} {w : CSys}
    (hs : CStep code decl h u e w) :
    ∃ e' w', CStep code decl h v e' w' ∧ F1Pair ψ decl K w w' ∧ e' = F1ZeroEvOpt φ e := by
  obtain ⟨huInv, hvInv, hpCtl, hpUarch, hpTimeline, hpState⟩ := hpair
  obtain ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU,
    hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy,
    hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom,
    hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner,
    hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩ := hpState
  have hpCtl0 : (u.ctl 0) = (v.ctl 0) := congrFun hpCtl 0
  have hpDom0 : u.ref.dom 0 = v.ref.dom 0 := congrFun hpDom 0
  have hpWall : u.wallTimeline = v.wallTimeline := by
    simp only [CSys.wallTimeline, hpTimeline]
  obtain ⟨-, -, -, -, -, -, -, huAB, huPrompted, -, -⟩ := huInv.1
  obtain ⟨-, -, -, -, -, -, -, hvAB, hvPrompted, -, -⟩ := hvInv.1
  cases hs with
  | act hfin hout' hstarted hended hinstr hexec =>
    have hc0 := f1_ctx_eq_zero huInv hstarted
    subst hc0
    obtain (⟨hpcU, rfl⟩ | ⟨hpcU, rfl⟩) := hF.cases _ _ hinstr
    · -- send
      have hpcV : (v.ctl 0).pc = K := by
        rw [← hpCtl0]
        exact hpcU
      obtain ⟨d', cell', w', v', hstep', hinv', hpc'⟩ := f1_send_step hF hc hvInv hpcV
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
          refine ⟨_, _, CStep.act hf' ho' hs' he' hi' (Exec.send 0 0 Ls Ch false none), ?_, ?_⟩
          · refine ⟨hinvW, hinv', ?_, ?_, ?_, ?_⟩
            · rw [hlEq, hpCtl]
            · have hcellEq : h.timingCell (u.ref.dom 0) = h.timingCell (v.ref.dom 0) := by
                rw [hpDom0]
              have hwEq : h.touch (u.uarch (h.timingCell (u.ref.dom 0)))
                  (.send 0 0 Ls Ch false none)
                  (touchOf (u.ctl 0) (((u.ctl 0).atJoin code).next) (.send 0 0 Ls Ch false none)) =
                h.touch (v.uarch (h.timingCell (v.ref.dom 0)))
                  (.send 0 0 Ls Ch false none)
                  (touchOf (v.ctl 0) (((v.ctl 0).atJoin code).next) (.send 0 0 Ls Ch false none)) := by
                rw [hlEq, hpUarch, hpDom0, hpCtl0]
              rw [hlEq, hpCtl0, hpUarch, hcellEq]
            · simp only [applyOpt, apply_send_eq]
              rw [hdEq, hpTimeline, hpDom0]
            · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, ?_, hpNonces, hpKeysU,
                hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy,
                hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared,
                hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator,
                hpSpawner, hpForced, hpDurRegion, ?_, hpReceived⟩
              · simp only [Step.apply, applyOpt, apply_send_eq, State.charge]
                rw [hdEq, hpElapsed, hpDom]
              · simp only [Step.apply, applyOpt, apply_send_eq, State.charge]
                rw [hdEq, hpArchElapsed, hpDom]
          · simp only [F1ZeroEvOpt, F1ZeroEv, Option.map_some, authMsg, ← hpCtl0, ← hpUarch,
              ← hpDom]
            simp only [visibleTo]
        · omega
      | env hfin2 hout2 => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | spec hfin2 hout2 hs2 he2 hpc2 hwin2 htr2 =>
        simp only [Option.some.injEq, reduceCtorEq] at he0e
      | noise hfin2 ht2 => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | glitch hfin2 hcpu2 hout2 hs2 he2 =>
        simp only [Option.some.injEq, reduceCtorEq] at he0e
    · -- jump
      have hpcV : (v.ctl 0).pc = K + 1 := by
        rw [← hpCtl0]
        exact hpcU
      obtain ⟨d', cell', w', v', hstep', hinv', hpc'⟩ := f1_jump_step hF hc hvInv hpcV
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
          refine ⟨_, _, CStep.act hf' ho' hs' he' hi' (Exec.jump K), ?_, ?_⟩
          · refine ⟨hinvW, hinv', ?_, ?_, ?_, ?_⟩
            · rw [hlEq, hpCtl]
            · have hcellEq : h.timingCell (u.ref.dom 0) = h.timingCell (v.ref.dom 0) := by
                rw [hpDom0]
              have hwEq : h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump K)
                  (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin code) with pc := K }) (.jump K)) =
                h.touch (v.uarch (h.timingCell (v.ref.dom 0))) (.jump K)
                  (touchOf (v.ctl 0) ({ ((v.ctl 0).atJoin code) with pc := K }) (.jump K)) := by
                rw [hlEq, hpUarch, hpDom0, hpCtl0]
              rw [hlEq, hpCtl0, hpUarch, hcellEq]
            · simp only [applyOpt]
              rw [hdEq, hpTimeline, hpDom0]
            · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, ?_, hpNonces, hpKeysU,
                hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy,
                hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared,
                hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator,
                hpSpawner, hpForced, hpDurRegion, ?_, hpReceived⟩
              · simp only [Step.apply, applyOpt, State.charge]
                rw [hdEq, hpElapsed, hpDom]
              · simp only [Step.apply, applyOpt, State.charge]
                rw [hdEq, hpArchElapsed, hpDom]
          · simp only [F1ZeroEvOpt, F1ZeroEv, Option.map_some, ← hpCtl0, ← hpUarch, ← hpDom,
              visibleTo]
      | env hfin2 hout2 => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | spec hfin2 hout2 hs2 he2 hpc2 hwin2 htr2 =>
        simp only [Option.some.injEq, reduceCtorEq] at he0e
      | noise hfin2 ht2 => simp only [Option.some.injEq, reduceCtorEq] at he0e
      | glitch hfin2 hcpu2 hout2 hs2 he2 =>
        simp only [Option.some.injEq, reduceCtorEq] at he0e
  | env hfin hout =>
    rcases outsideStep_f1_class hF.outside huInv.1 hout with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, vv, rfl, hv⟩)
    · subst hc0
      have hout' : OutsideStep decl h h.confined h.faults h.crashes v.ref
          (.recv 0 (φ m)) :=
        ⟨(hvInv.1.1 0).trans rfl, by
          rw [hφlabel, hφqid]
          exact hl, hφpay m hp⟩
      have hinvW : F1Inv decl K _ :=
        (cstep_f1_class hF.cases hF.entry hF.outside hc huInv (CStep.env hfin hout)).1
      refine ⟨some (.env (.recv 0 (φ m))), _,
        CStep.env (Or.inl (f1_not_codeFinal hF.outside hvInv)) hout', ?_, rfl⟩
      refine ⟨hinvW, ?_, ?_, hpUarch, hpTimeline, ?_⟩
      · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv
          (CStep.env (Or.inl (f1_not_codeFinal hF.outside hvInv)) hout')).1
      · simp only [afterOutside, hpCtl]
      · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU,
          hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, ?_, hpAskedBy, hpLockRank,
          hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom, hpNextT,
          hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner, hpForced,
          hpDurRegion, hpArchElapsed, ?_⟩
        · simp only [Step.apply, huAB, hvAB, List.not_mem_nil, ↓reduceIte, huPrompted,
            hvPrompted]
        · simp only [Step.apply, List.map_append, List.map_cons, List.map_nil, hpReceived, hψφ]
    · -- crash
      have hinvW : F1Inv decl K _ :=
        (cstep_f1_class hF.cases hF.entry hF.outside hc huInv (CStep.env hfin hout)).1
      refine ⟨some (.env .crash), _, CStep.env (Or.inr (Or.inl rfl)) hout, ?_, rfl⟩
      refine ⟨hinvW, ?_, rfl, hpUarch, hpTimeline, ?_⟩
      · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv
          (CStep.env (Or.inr (Or.inl rfl)) hout)).1
      · refine ⟨?_, hpDurable, rfl, hpStartDom, rfl, hpEvents, hpElapsed, hpNonces, hpKeysU,
          hpKeysO, rfl, rfl, rfl, hpDurable, rfl, rfl, rfl, hpLockRank, ?_, ?_, rfl, hpAcqAt,
          hpAcqDom, hpShared, hpStartDom, hpNextT, hpNextT, rfl, hpBypass, rfl, hpRevoked,
          hpCreator, rfl, rfl, hpDurRegion, hpArchElapsed, rfl⟩
        · simp only [Step.apply]
          rw [hpCells]
        · simp only [Step.apply, State.inDurable, hpDurRegion]
          rw [hpSecretW]
        · simp only [Step.apply, State.inDurable, hpDurRegion]
          rw [hpWritten]
    · -- writeBack
      have hinvW : F1Inv decl K _ :=
        (cstep_f1_class hF.cases hF.entry hF.outside hc huInv (CStep.env hfin hout)).1
      have hout' : OutsideStep decl h h.confined h.faults h.crashes v.ref (.writeBack l) := hout
      refine ⟨some (.env (.writeBack l)), _,
        CStep.env (Or.inl (f1_not_codeFinal hF.outside hvInv)) hout', ?_, rfl⟩
      refine ⟨hinvW, ?_, ?_, hpUarch, hpTimeline, ?_⟩
      · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv
          (CStep.env (Or.inl (f1_not_codeFinal hF.outside hvInv)) hout')).1
      · simp only [afterOutside, hpCtl]
      · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU,
          hpKeysO, hpLocks, hpAsked, hpMarked, ?_, ?_, hpPrompted, hpAskedBy, hpLockRank,
          hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom, hpNextT,
          hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner, hpForced,
          hpDurRegion, hpArchElapsed, hpReceived⟩
        · simp only [Step.apply]
          rw [hpDurable, hpWord]
        · simp only [Step.apply]
          rw [hpDirty]
    · have hftrue : h.faults = true := by
        simp only [OutsideStep] at hout
        exact hout.1
      have hcontra : (false : Bool) = true := hf.symm.trans hftrue
      cases hcontra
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
    refine ⟨_, _, CStep.spec (f1_not_codeFinal hF.outside hvInv) (hF.outside 0)
      ((hvInv.1.1 0).trans rfl) (hvInv.1.2.1 0) (hpcEq.trans hpcV) hwin htransV, ?_, ?_⟩
    · refine ⟨hinvW, ?_, hpCtl, ?_, ?_, ?_⟩
      · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv
          (CStep.spec (f1_not_codeFinal hF.outside hvInv) (hF.outside 0)
            ((hvInv.1.1 0).trans rfl) (hvInv.1.2.1 0) (hpcEq.trans hpcV) hwin htransV)).1
      · rw [hpUarch, hpDom0]
      · rw [hpTimeline, hpDom0]
      · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, ?_, hpNonces, hpKeysU,
          hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy,
          hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom,
          hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner,
          hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩
        simp only [Step.apply, State.charge]
        rw [hpElapsed, hpDom]
    · simp only [F1ZeroEvOpt, F1ZeroEv, Option.map_some, ← hpDom]
  | noise hfin htouches =>
    rename_i cellS wS
    have hinvW : F1Inv decl K _ :=
      (cstep_f1_class hF.cases hF.entry hF.outside hc huInv (CStep.noise (w := wS) hfin htouches)).1
    refine ⟨some (.noise cellS wS), ⟨v.ref, v.ctl, upd v.uarch cellS wS, v.timeline⟩, CStep.noise (w := wS) (f1_not_codeFinal hF.outside hvInv) htouches, ?_, rfl⟩
    refine ⟨hinvW, ?_, hpCtl, ?_, hpTimeline, hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents,
      hpElapsed, hpNonces, hpKeysU, hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty,
      hpPrompted, hpAskedBy, hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom,
      hpShared, hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked,
      hpCreator, hpSpawner, hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩
    · exact (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv
        (CStep.noise (w := wS) (f1_not_codeFinal hF.outside hvInv) htouches)).1
    · rw [hpUarch]
  | glitch hfin hcpu hout' hstarted hended =>
    rw [hc] at hcpu
    cases hcpu


/-- Pairing is symmetric. -/
theorem f1Pair_symm {ψ : Msg → Msg} {decl : Decl} {K : Nat} {u v : CSys}
    (h : F1Pair ψ decl K u v) : F1Pair ψ decl K v u := by
  obtain ⟨hu, hv, hctl, huarch, htimeline, hpstate⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37⟩ := hpstate
  exact ⟨hv, hu, hctl.symm, huarch.symm, htimeline.symm, h1.symm, h2.symm, h3.symm, h4.symm,
    h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm, h11.symm, h12.symm, h13.symm, h14.symm,
    h15.symm, h16.symm, h17.symm, h18.symm, h19.symm, h20.symm, h21.symm, h22.symm, h23.symm,
    h24.symm, h25.symm, h26.symm, h27.symm, h28.symm, h29.symm, h30.symm, h31.symm, h32.symm,
    h33.symm, h34.symm, h35.symm, h36.symm, h37.symm⟩

end Gabbro.Core.Goal.M1.FamA
