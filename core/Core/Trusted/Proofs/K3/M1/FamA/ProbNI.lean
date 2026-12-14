module

public import Core.Trusted.Proofs.K3.M1.FamA.SecureA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistic noninterference over machine A for the F1 family (assignment K3-W1a):
  two valid adversaries that pick alike at level `ℓ` on a common history pick
  alike up to secret receipt payloads, their successor states are paired, and nothing
  draws, so the expectations over the low observations agree at every depth.
-/

/-- No choice draws at F1: no question is random. -/
theorem f1_randomDraw_none {decl : Decl} (hrandom : ∀ q, decl.random q = [])
    (ch : Choice) : randomDraw decl ch.1 = none := by
  obtain ⟨eopt, st⟩ := ch
  cases eopt with
  | none => rfl
  | some e =>
      cases e with
      | act c r v d cell w => rfl
      | env r =>
          cases r <;> first
            | rfl
            | simp only [randomDraw, hrandom, ↓reduceIte]
      | spec c pc n cell w sc ds => rfl
      | noise cell w => rfl
      | glitch c pc r v cap => rfl

/-- The step taken when a draw is filled is the adversary's pick, since nothing draws. -/
theorem f1_withDraw {decl : Decl} (hrandom : ∀ q, decl.random q = [])
    (u : CSys) (ch : Choice) (d : Nat) :
    withDraw decl u ch d = ch := by
  simp only [withDraw, f1_randomDraw_none hrandom ch, Option.map_none]

theorem f1_reached_inv {M : CodeModel} {p : String} {K Ls : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    (hrandom : ∀ q, (M.decl p).random q = [])
    {h : Hw} (hc : h.cpuFaults = false) {A : Adversary}
    (hvalid : A.Valid (M.code p) (M.decl p) h (M.init p)) :
    ∀ {hist : List Choice}, Reached (M.decl p) (M.init p) A hist →
      F1Inv (M.decl p) K (lastState (M.init p) hist) := by
  intro hist hreach
  induction hreach with
  | nil => exact f1Inv_init hF.entry hdom hdur
  | step d hd hreach ih =>
    rename_i hist0
    have hd0 : Drawable ((randomDraw (M.decl p) (A hist0).1).map fun r => r.2.2) d := by
      rw [f1_randomDraw_none hrandom]
      intro ws hws
      cases hws
    have hstep := hvalid hist0 d hreach hd0
    rw [f1_withDraw hrandom] at hstep
    have hlast : lastState (M.init p) (hist0 ++ [A hist0]) = (A hist0).2 := by
      simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.map_some, Option.getD_some]
    simp only [f1_randomDraw_none hrandom, Option.map_none]
    rw [hlast]
    rcases hstep with hstep | ⟨-, hstate⟩
    · exact (cstep_f1_class hF.cases hF.entry hF.outside hc ih hstep).1
    · rw [hstate]
      exact ih

/-- Every step of F1 shows in its pick at every level. -/
theorem f1_pickOf_ne_none {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u : CSys} (hu : F1Inv decl K u) {e : Option CEv} {v : CSys}
    (hs : CStep code decl h u e v) (ℓ : Nat) :
    pickOf ℓ (e, v) ≠ none := by
  obtain ⟨-, hev, -⟩ := cstep_f1_class hF.cases hF.entry hF.outside hc hu hs
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨l, rfl⟩ | ⟨l, v, rfl, -, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    intro hcontra <;>
    simp only [pickOf] at hcontra <;>
    (try split at hcontra) <;>
    cases hcontra

/-- A transient run of F1 is determined by its script, from either of two states: the only
    instructions it can meet are the send and the jump. -/
theorem f1_transient_det {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} {s s' : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)} :
    ∀ {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient code h s c tl done fw n l w w' ds sc →
      ∀ {n2 w2' ds2 : Nat},
        Transient code h s' c tl done fw n2 l w w2' ds2 sc →
        n = n2 ∧ w' = w2' ∧ ds = ds2 := by
  intro n l w w' ds sc h1
  induction h1 with
  | stop =>
      intro n2 w2' ds2 h2
      cases h2
      exact ⟨rfl, rfl, rfl⟩
  | step hinstr htrans hpass hnotclock hexec htail ih =>
      intro n2 w2' ds2 h2
      cases h2 with
      | step hinstr2 _ _ _ hexec2 htail2 =>
          obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) := hF.cases _ _ hinstr
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hinstr2
            · cases hexec <;> cases hexec2
              obtain ⟨hn, hw, hd⟩ := ih htail2
              exact ⟨by rw [hn], hw, by rw [hd]⟩
            · omega
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hinstr2
            · omega
            · cases hexec <;> cases hexec2
              obtain ⟨hn, hw, hd⟩ := ih htail2
              exact ⟨by rw [hn], hw, by rw [hd]⟩
      | clock hinstr2 _ _ _ _ =>
          exact (hnotclock _ (Option.some.inj (hinstr.symm.trans hinstr2))).elim
      | squash hnotfits =>
          exact (hnotfits ⟨_, hinstr, htrans, hpass⟩).elim
  | clock hinstr _ _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | stale idx hinstr _ _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | redirect pc' hcond htail ih =>
      intro n2 w2' ds2 h2
      cases h2 with
      | redirect _ _ htail2 => exact ih htail2
      | squash hnotfits2 => exact (hnotfits2 hcond).elim
  | forward idx hinstr _ _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | pass hinstr hpass _ _ =>
      obtain (⟨-, rfl⟩ | ⟨-, rfl⟩) := hF.cases _ _ hinstr <;>
        simp only [Instr.passable, Bool.false_eq_true] at hpass
  | alloc base hinstr _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | allocS base hinstr _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | squash hnotfits =>
      intro n2 w2' ds2 h2
      cases h2 with
      | squash => exact ⟨rfl, rfl, rfl⟩
      | step hinstr2 htrans2 hpass2 _ _ _ => exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | clock hinstr2 _ _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | stale idx2 hinstr2 _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | redirect pc2 hcond2 _ => exact (hnotfits hcond2).elim
      | forward idx2 hinstr2 _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | pass hinstr2 hpass2 _ => exact (hnotfits ⟨_, hinstr2, hpass2⟩).elim
      | alloc base2 hinstr2 _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | allocS base2 hinstr2 _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | current a2 hinstr2 _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
  | current a hinstr _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc

/-- Two choices from paired states that pick alike at `ℓ` correspond probabilistically,
    and their successors are paired. -/
theorem f1_choice_corrProb {code : Code} {decl : Decl} {K Ls ℓ : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    {u u' : CSys} (hpair : F1Pair (F1ZeroMsg ℓ) decl K u u') {a a' : Choice}
    (ha : CStepOrWait code decl h u a.1 a.2) (ha' : CStepOrWait code decl h u' a'.1 a'.2)
    (hpm : PickMatch ℓ a a') :
    F1ProbEvCorrOpt ℓ a.1 a'.1 ∧ F1Pair (F1ZeroMsg ℓ) decl K a.2 a'.2 := by
  obtain ⟨ea, wa⟩ := a
  obtain ⟨ea', wa'⟩ := a'
  obtain ⟨huInv, hvInv, hpCtl, hpUarch, hpTimeline, hpState⟩ := hpair
  obtain ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU,
    hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy,
    hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom,
    hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner,
    hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩ := hpState
  have hpCtl0 : (u.ctl 0) = (u'.ctl 0) := congrFun hpCtl 0
  have hpDom0 : u.ref.dom 0 = u'.ref.dom 0 := congrFun hpDom 0
  have hpWall : u.wallTimeline = u'.wallTimeline := by
    simp only [CSys.wallTimeline, hpTimeline]
  obtain ⟨-, -, -, -, -, -, -, huAB, huPrompted, -, -⟩ := huInv.1
  obtain ⟨-, -, -, -, -, -, -, hvAB, hvPrompted, -, -⟩ := hvInv.1
  obtain ⟨hact, -, hglitch, hpick⟩ := hpm
  rcases ha with hs | ⟨hea, hwa⟩
  · rcases ha' with hs' | ⟨hea', hwa'⟩
    · have hinvW := (cstep_f1_class hF.cases hF.entry hF.outside hc huInv hs).1
      have hinvW' := (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv hs').1
      obtain ⟨e'', w'', hstep'', hpair'', he''⟩ :=
        f1_step_transform hF hc hf (ψ := F1ZeroMsg ℓ) (φ := F1ZeroMsg ℓ) (f1_zeroMsg_idem ℓ)
          (fun m => f1ZeroMsg_label (ℓ := ℓ) (m := m)) (fun m => f1ZeroMsg_qid (ℓ := ℓ) (m := m))
          (fun m hp => f1ZeroMsg_payload_lt (ℓ := ℓ) (m := m) hp) hpair hs
      cases hs with
      | act hf1 ho1 hs1 he1 hi1 hx1 =>
        have hc1 := f1_ctx_eq_zero huInv hs1
        subst hc1
        cases hs' with
        | act hf2 ho2 hs2 he2 hi2 hx2 =>
          have hc2 := f1_ctx_eq_zero hvInv hs2
          subst hc2
          obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) := hF.cases _ _ hi1
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hi2
            · obtain ⟨e0, v0, hs0, he0, hv0⟩ : ∃ e0 v0, CStep code decl h u' e0 v0 ∧
                  e0 = some (.act 0 (some (.send 0 ⟨0, Ls, 0⟩ 0 false none)) true _ _ _ false) ∧
                  v0 = w'' := ⟨_, w'', hstep'', rfl, rfl⟩
              cases hs0 with
              | act hf3 ho3 hs3 he3 hi3 hx3 =>
                have hc3 := f1_ctx_eq_zero hvInv hs3
                subst hc3
                obtain (⟨hpc3, rfl⟩ | ⟨hpc3, rfl⟩) := hF.cases _ _ hi3
                · cases hx1
                  cases hx2
                  cases hx3
                  have hea'eq : ea' = e'' := rfl
                  refine ⟨?_, ?_⟩
                  · refine Or.inr ⟨?_, ?_⟩
                    · exact hea'eq.trans he''
                    · intro c m hcontra
                      cases hcontra
                  · rw [← hv0]
                    exact hpair''
                · have hpcEq : (u'.ctl 0).pc = K := by rw [← hpCtl0]; exact hpc1
                  omega
            · have hpcEq : (u'.ctl 0).pc = K + 1 := by rw [← hpCtl0]; exact hpc1
              omega
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hi2
            · have hpcEq : (u.ctl 0).pc = K := by rw [hpCtl0]; exact hpc2
              omega
            · obtain ⟨e0, v0, hs0, he0, hv0⟩ : ∃ e0 v0, CStep code decl h u' e0 v0 ∧
                  e0 = some (.act 0 none false _ _ _ false) ∧ v0 = w'' :=
                ⟨_, w'', hstep'', rfl, rfl⟩
              cases hs0 with
              | act hf3 ho3 hs3 he3 hi3 hx3 =>
                have hc3 := f1_ctx_eq_zero hvInv hs3
                subst hc3
                obtain (⟨hpc3, rfl⟩ | ⟨hpc3, rfl⟩) := hF.cases _ _ hi3
                · have hpcEq : (u'.ctl 0).pc = K := by rw [← hpCtl0]; exact hpc1
                  omega
                · cases hx1
                  cases hx2
                  cases hx3
                  have hea'eq : ea' = e'' := rfl
                  refine ⟨?_, ?_⟩
                  · refine Or.inr ⟨?_, ?_⟩
                    · exact hea'eq.trans he''
                    · intro c m hcontra
                      cases hcontra
                  · rw [← hv0]
                    exact hpair''
        | env hf2 hout2 =>
          simp only [actOf] at hact
          cases hact
        | spec hf2 ho2 hs2 he2 hpc2 hwin2 htrans2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          simp only [Option.some.injEq, CEv.spec.injEq] at hpick2
          obtain ⟨hcEq, -, -, -, -, hscEq, -⟩ := hpick2
          subst hcEq
          subst hscEq
          have htrans2' : Transient code h u.ref 0 u.wallTimeline [] []
              _ {(u.ctl 0) with pc := _} (u.uarch (h.timingCell (u.ref.dom 0))) _ _ _ := by
            rw [show ({(u'.ctl 0) with pc := _} : Ctl) = {(u.ctl 0) with pc := _} from by
              rw [← hpCtl0, hpc2, ← hpCtl0, ← hpc1]] at htrans2
            rw [← hpCtl0, ← hpUarch, ← hpDom, ← hpWall] at htrans2
            exact htrans2
          obtain ⟨hnEq, hwEq, hdsEq⟩ := f1_transient_det hF htrans1 htrans2'
          subst hnEq
          subst hwEq
          subst hdsEq
          have hcellEq : h.timingCell (u.ref.dom 0) = h.timingCell (u'.ref.dom 0) := by
            rw [hpDom0]
          refine ⟨?_, ?_⟩
          · refine Or.inr ⟨?_, ?_⟩
            · rw [hpc2, ← hpCtl0, ← hpc1, hcellEq]
            · intro c m hcontra
              cases hcontra
          · refine ⟨hinvW, hinvW', hpCtl, ?_, ?_, ?_⟩
            · rw [hpUarch, hcellEq]
            · rw [hpTimeline, hpDom0]
            · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, ?_, hpNonces, hpKeysU,
                hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy,
                hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared,
                hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked,
                hpCreator, hpSpawner, hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩
              simp only [Step.apply, State.charge]
              rw [hpElapsed, hpDom]
        | noise hf2 ht2 =>
          simp only [actOf] at hact
          cases hact
        | glitch hf2 hcpu2 ho2 hs2 he2 =>
          rw [hc] at hcpu2
          cases hcpu2
      | env hf1 hout1 =>
        cases hs' with
        | act hf2 ho2 hs2 he2 hi2 hx2 =>
          simp only [actOf] at hact
          cases hact
        | env hf2 hout2 =>
          rcases outsideStep_f1_class hF.outside huInv.1 hout1 with
            (⟨c, m, rfl, hc1, hl1, hp1⟩ | rfl | ⟨l, rfl⟩ | ⟨l, vv, rfl, hv1⟩)
          · subst hc1
            rcases outsideStep_f1_class hF.outside hvInv.1 hout2 with
              (⟨c', mv, rfl, hc2, hl2, hp2⟩ | rfl | ⟨l', rfl⟩ | ⟨l', vv, rfl, hv2⟩)
            · subst hc2
              have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              split_ifs at hpick2 with hf1 hf2
              · simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpick2
                obtain ⟨rfl, rfl, rfl⟩ := hpick2
                refine ⟨Or.inl ⟨0, m, mv, rfl, rfl, rfl, rfl, fun _ => rfl, hp2⟩, ?_⟩
                refine ⟨hinvW, hinvW', ?_, hpUarch, hpTimeline, ?_⟩
                · simp only [afterOutside, hpCtl]
                · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces,
                    hpKeysU, hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, ?_,
                    hpAskedBy, hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom,
                    hpShared, hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince,
                    hpRevoked, hpCreator, hpSpawner, hpForced, hpDurRegion, hpArchElapsed, ?_⟩
                  · simp only [Step.apply, huAB, hvAB, List.not_mem_nil, ↓reduceIte, huPrompted,
                      hvPrompted]
                  · simp only [Step.apply, List.map_append, List.map_cons, List.map_nil,
                      hpReceived]
              · simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpick2
                obtain ⟨rfl, hlabel2, -⟩ := hpick2
                have hpos : Flows mv.label ℓ := by
                  rw [← hlabel2]
                  exact hf1
                exact absurd hpos hf2
              · simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpick2
                obtain ⟨rfl, hlabel2, -⟩ := hpick2
                have hpos : Flows m.label ℓ := by
                  rw [hlabel2]
                  exact hf2
                exact absurd hpos hf1
              · simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpick2
                obtain ⟨rfl, hqid2, hlabel2⟩ := hpick2
                refine ⟨Or.inl ⟨0, m, mv, rfl, rfl, hqid2, hlabel2, fun hf => absurd hf hf1,
                  hp2⟩, ?_⟩
                have hz : F1ZeroMsg ℓ mv = F1ZeroMsg ℓ m := by
                  have hnot1 : ¬ Flows mv.label ℓ := by
                    rw [hlabel2]
                    exact hf1
                  simp only [F1ZeroMsg, if_neg hf1, if_neg hnot1]
                  cases mv with
                  | mk q1 l1 p1 =>
                    cases m with
                    | mk q2 l2 p2 =>
                      simp only [] at hqid2 hlabel2 ⊢
                      rw [hqid2, hlabel2]
                refine ⟨hinvW, hinvW', ?_, hpUarch, hpTimeline, ?_⟩
                · simp only [afterOutside, hpCtl]
                · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces,
                    hpKeysU, hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, ?_,
                    hpAskedBy, hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom,
                    hpShared, hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince,
                    hpRevoked, hpCreator, hpSpawner, hpForced, hpDurRegion, hpArchElapsed, ?_⟩
                  · simp only [Step.apply, huAB, hvAB, List.not_mem_nil, ↓reduceIte, huPrompted,
                      hvPrompted]
                  · simp only [Step.apply, List.map_append, List.map_cons, List.map_nil,
                      hpReceived, hz]
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · have hftrue : h.faults = true := by
                simp only [OutsideStep] at hout2
                exact hout2.1
              have hcontra : (false : Bool) = true := hf.symm.trans hftrue
              cases hcontra
          · rcases outsideStep_f1_class hF.outside hvInv.1 hout2 with
              (⟨c', mv, rfl, hc2, hl2, hp2⟩ | rfl | ⟨l', rfl⟩ | ⟨l', vv, rfl, hv2⟩)
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · obtain ⟨e0, v0, hs0, he0, hv0⟩ : ∃ e0 v0, CStep code decl h u' e0 v0 ∧
                  e0 = some (.env .crash) ∧ v0 = w'' := ⟨_, w'', hstep'', rfl, rfl⟩
              cases hs0 with
              | env hf3 hout3 =>
                refine ⟨?_, ?_⟩
                · refine Or.inr ⟨?_, ?_⟩
                  · rfl
                  · intro c m hcontra
                    cases hcontra
                · rw [hv0]
                  exact hpair''
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · have hftrue : h.faults = true := by
                simp only [OutsideStep] at hout2
                exact hout2.1
              have hcontra : (false : Bool) = true := hf.symm.trans hftrue
              cases hcontra
          · rcases outsideStep_f1_class hF.outside hvInv.1 hout2 with
              (⟨c', mv, rfl, hc2, hl2, hp2⟩ | rfl | ⟨l', rfl⟩ | ⟨l', vv, rfl, hv2⟩)
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · obtain ⟨e0, v0, hs0, he0, hv0⟩ : ∃ e0 v0, CStep code decl h u' e0 v0 ∧
                  e0 = some (.env (.writeBack l)) ∧ v0 = w'' := ⟨_, w'', hstep'', rfl, rfl⟩
              cases hs0 with
              | env hf3 hout3 =>
                have hpick2 := hpick rfl rfl
                simp only [pickOf] at hpick2
                simp only [Option.some.injEq, CEv.env.injEq, Step.writeBack.injEq] at hpick2
                subst hpick2
                refine ⟨?_, ?_⟩
                · refine Or.inr ⟨?_, ?_⟩
                  · rfl
                  · intro c m hcontra
                    cases hcontra
                · rw [hv0]
                  exact hpair''
            · have hftrue : h.faults = true := by
                simp only [OutsideStep] at hout2
                exact hout2.1
              have hcontra : (false : Bool) = true := hf.symm.trans hftrue
              cases hcontra
          · have hftrue : h.faults = true := by
              simp only [OutsideStep] at hout1
              exact hout1.1
            have hcontra : (false : Bool) = true := hf.symm.trans hftrue
            cases hcontra
        | spec hf2 ho2 hs2 he2 hpc2 hwin2 htrans2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          cases r <;> simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
        | noise hf2 ht2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          cases r <;> simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
        | glitch hf2 hcpu2 ho2 hs2 he2 =>
          rw [hc] at hcpu2
          cases hcpu2
      | spec hf1 ho1 hs1 he1 hpc1 hwin1 htrans1 =>
        have hc1 := f1_ctx_eq_zero huInv hs1
        subst hc1
        cases hs' with
        | act hf2 ho2 hs2 he2 hi2 hx2 =>
          simp only [actOf] at hact
          cases hact
        | env hf2 hout2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          cases r <;> simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
        | spec hf2 ho2 hs2 he2 hpc2 hwin2 htrans2 =>
          have hc2 := f1_ctx_eq_zero hvInv hs2
          subst hc2
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          simp only [Option.some.injEq, CEv.spec.injEq] at hpick2
          obtain ⟨rfl, -, -, -, -, hscEq, -⟩ := hpick2
          have htrans2' : Transient code h u.ref 0 u.wallTimeline [] []
              _ {(u.ctl 0) with pc := _} (u.uarch (h.timingCell (u.ref.dom 0))) _ _ _ := by
            rw [show ({(u'.ctl 0) with pc := _} : Ctl) = {(u.ctl 0) with pc := _} from by
              rw [← hpCtl0, hpc2, ← hpCtl0, ← hpc1]] at htrans2
            rw [← hpCtl0, ← hpUarch, ← hpDom, ← hpWall] at htrans2
            exact htrans2
          obtain ⟨hnEq, hwEq, hdsEq⟩ := f1_transient_det hF htrans1 htrans2'
          subst hnEq
          subst hwEq
          subst hdsEq
          have hcellEq : h.timingCell (u.ref.dom 0) = h.timingCell (u'.ref.dom 0) := by
            rw [hpDom0]
          have hpcEq : _ = _ := by rw [hpc2, hpc1, hpCtl0]
          subst hpcEq
          refine ⟨?_, ?_⟩
          · refine Or.inr ⟨?_, ?_⟩
            · rw [hcellEq]
            · intro c m hcontra
              cases hcontra
          · refine ⟨hinvW, hinvW', hpCtl, ?_, ?_, ?_⟩
            · rw [hpUarch, hcellEq]
            · rw [hpTimeline, hpDom0]
            · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, ?_, hpNonces, hpKeysU,
                hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy,
                hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared,
                hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked,
                hpCreator, hpSpawner, hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩
              simp only [Step.apply, State.charge]
              rw [hpElapsed, hpDom]
        | noise hf2 ht2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          cases hact
        | glitch hf2 hcpu2 ho2 hs2 he2 =>
          rw [hc] at hcpu2
          cases hcpu2
      | noise hf1 ht1 =>
        cases hs' with
        | act hf2 ho2 hs2 he2 hi2 hx2 =>
          simp only [actOf] at hact
          cases hact
        | env hf2 hout2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          cases r <;> simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
        | spec hf2 ho2 hs2 he2 hpc2 hwin2 htrans2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          cases hact
        | noise hf2 ht2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          simp only [Option.some.injEq, CEv.noise.injEq] at hpick2
          obtain ⟨hcell, hw_eq⟩ := hpick2
          subst hcell
          subst hw_eq
          refine ⟨?_, ?_⟩
          · refine Or.inr ⟨rfl, ?_⟩
            intro c m hcontra
            cases hcontra
          · refine ⟨hinvW, hinvW', hpCtl, ?_, hpTimeline, hpState⟩
            rw [hpUarch]
        | glitch hf2 hcpu2 ho2 hs2 he2 =>
          rw [hc] at hcpu2
          cases hcpu2
      | glitch hf1 hcpu1 ho1 hs1 he1 =>
        rw [hc] at hcpu1
        cases hcpu1
  · subst hea
    subst hwa
    rcases ha' with hs' | ⟨hea', hwa'⟩
    · have hpe := hpick rfl rfl
      exact (f1_pickOf_ne_none hF hc hvInv hs' ℓ hpe.symm).elim
    · subst hea'
      subst hwa'
      exact ⟨Or.inr ⟨rfl, fun c m hcontra => by cases hcontra⟩, hpair⟩

/-- Probabilistic noninterference over A for an F1 program. -/
theorem f1_probNoninterferent {M : CodeModel} {p : String} {K Ls : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    (hrandom : ∀ q, (M.decl p).random q = [])
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbNoninterferent (M.code p) (M.decl p) h (M.init p) ℓ (M.lowObs p h ℓ) := by
  intro A A' hvalid hvalid' _ _ hsame k T
  have key : ∀ (n : Nat) (hist hist' : List Choice),
      Reached (M.decl p) (M.init p) A hist → Reached (M.decl p) (M.init p) A' hist' →
      F1PairTraceProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p) hist hist' →
      expOfG (fun _ ch => (randomDraw (M.decl p) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl p) (lastState (M.init p) hist) ch d) A
          (fun hh => if T (M.lowObs p h ℓ hh) then 1 else 0) n hist =
        expOfG (fun _ ch => (randomDraw (M.decl p) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl p) (lastState (M.init p) hist) ch d) A'
          (fun hh => if T (M.lowObs p h ℓ hh) then 1 else 0) n hist' := by
    intro n
    induction n with
    | zero =>
        intro hist hist' _ _ _
        rfl
    | succ n ih =>
        intro hist hist' hr hr' hp'
        have hpair_end : F1Pair (F1ZeroMsg ℓ) (M.decl p) K
            (lastState (M.init p) hist) (lastState (M.init p) hist') := by
          rw [f1_lastState_endState, f1_lastState_endState]
          exact F1PairTraceProb.end_pair hp'
        have hObs : M.lowObs p h ℓ hist = M.lowObs p h ℓ hist' :=
          f1_pairTraceProb_lowObs hF hdom hdur hc hp'
        have hpm := hsame hist hist' hr hr' hObs
        have hd : Drawable ((randomDraw (M.decl p) (A hist).1).map fun r => r.2.2) 0 := by
          rw [f1_randomDraw_none hrandom]
          intro ws hws
          cases hws
        have hd' : Drawable ((randomDraw (M.decl p) (A' hist').1).map fun r => r.2.2) 0 := by
          rw [f1_randomDraw_none hrandom]
          intro ws hws
          cases hws
        have hs1 := hvalid hist 0 hr hd
        have hs2 := hvalid' hist' 0 hr' hd'
        rw [f1_withDraw hrandom] at hs1 hs2
        obtain ⟨hprobEv, hpair2⟩ := f1_choice_corrProb hF hc hf hpair_end hs1 hs2 hpm
        have hp'2 : F1PairTraceProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p)
            (hist ++ [A hist]) (hist' ++ [A' hist']) := by
          have hcons : F1PairTraceProb (M.code p) (M.decl p) h K ℓ
              (F1EndState (M.init p) hist) (F1EndState (M.init p) hist')
              [(A hist).1, (A hist).2] [(A' hist').1, (A' hist').2] := by
            rw [← f1_lastState_endState, ← f1_lastState_endState] at hpair_end
            exact F1PairTraceProb.cons hpair_end hs1 hs2 hprobEv hpair2
              (F1PairTraceProb.nil hpair2)
          exact hp'.append hcons
        have hrnd : (randomDraw (M.decl p) (A hist).1).map (fun r => r.2.2) = none := by
          rw [f1_randomDraw_none hrandom]
          rfl
        have hrnd' : (randomDraw (M.decl p) (A' hist').1).map (fun r => r.2.2) = none := by
          rw [f1_randomDraw_none hrandom]
          rfl
        have hstep_reach : Reached (M.decl p) (M.init p) A (hist ++ [A hist]) := by
          have h1 : (hist ++ [match (randomDraw (M.decl p) (A hist).1).map (fun r => r.2.2) with
              | some _ => withDraw (M.decl p) (lastState (M.init p) hist) (A hist) 0
              | none => A hist]) = hist ++ [A hist] := by
            rw [hrnd]
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl p) (A hist).1).map fun r => r.2.2) 0
            rw [hrnd]
            intro ws hws
            cases hws) hr
        have hstep_reach' : Reached (M.decl p) (M.init p) A' (hist' ++ [A' hist']) := by
          have h1 : (hist' ++ [match (randomDraw (M.decl p) (A' hist').1).map (fun r => r.2.2) with
              | some _ => withDraw (M.decl p) (lastState (M.init p) hist') (A' hist') 0
              | none => A' hist']) = hist' ++ [A' hist'] := by
            rw [hrnd']
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl p) (A' hist').1).map fun r => r.2.2) 0
            rw [hrnd']
            intro ws hws
            cases hws) hr'
        simp only [expOfG, hrnd, hrnd', f1_withDraw hrandom]
        exact ih _ _ hstep_reach hstep_reach' hp'2
  exact key k [] [] ReachedG.nil ReachedG.nil
    (F1PairTraceProb.nil (f1Pair_self (f1Inv_init hF.entry hdom hdur)))

/-- The ProbNoninterferent leg for `p_det`. -/
theorem k3m1_p_det_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_det h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_det) (M.decl p_det) h (M.init p_det) ℓ (M.lowObs p_det h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    pDet_domains pDet_text.2.2.2.2 pDet_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ

/-- The ProbNoninterferent leg for `p_fault`. -/
theorem k3m1_p_fault_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_fault h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_fault) (M.decl p_fault) h (M.init p_fault) ℓ
      (M.lowObs p_fault h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pFault_devices pFault_instr pFault_entry
    pFault_declFacts.1) pFault_domains pFault_text.2.2.2.2
    pFault_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ

/-- The ProbNoninterferent leg for `p_share`. -/
theorem k3m1_p_share_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_share h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_share) (M.decl p_share) h (M.init p_share) ℓ
      (M.lowObs p_share h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pShare_devices pShare_instr pShare_entry
    pShare_declFacts.1) pShare_domains pShare_text.2.2.2.2
    pShare_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ

/-- The ProbNoninterferent leg for `p_secret`. -/
theorem k3m1_p_secret_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_secret h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_secret) (M.decl p_secret) h (M.init p_secret) ℓ
      (M.lowObs p_secret h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry
    pSecret_declFacts.1) pSecret_domains pSecret_text.2.2.2.2
    pSecret_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ

/-- The ProbNoninterferent leg for `p_blind`. -/
theorem k3m1_p_blind_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_blind h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_blind) (M.decl p_blind) h (M.init p_blind) ℓ
      (M.lowObs p_blind h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry
    pBlind_declFacts.1) pBlind_domains pBlind_text.2.2.2.2
    pBlind_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ


end Gabbro.Core.Goal.M1.FamA
