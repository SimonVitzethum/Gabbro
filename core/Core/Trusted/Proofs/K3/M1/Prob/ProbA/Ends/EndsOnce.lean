module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Ends.EndsAdv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Once-per-ask for the target adversary at `p_ends`: along its histories the
  reachable invariant holds at the last state, no choice is by hardware, no
  answer arrived while none is newest, and the ask happened at the take, so
  the one due receive meets fewer answers than asks.
-/

/-- Along a history whose hardware segment is itself nothing is by
    hardware. -/
theorem noByHardware_of_beforeHw_eq {h : List Choice} (hseg : beforeHw h = h) :
    ∀ ch ∈ h, ¬ ch.byHardware := by
  intro ch hch hchby
  have hmem : ch ∈ beforeHw h := by
    rw [hseg]; exact hch
  have hpos := pos_of_mem_takeWhile hmem
  rw [hchby] at hpos
  cases hpos

/-- An acting choice at `p_ends` is not by hardware. -/
theorem actChoice_not_byHardware_ends {hw : Hw} {u : CSys}
    (hi : ∃ i, (elaborateText p_ends).instr (u.ctl 0).pc = some i) :
    ¬ (actChoice (elaborateText p_ends) hw u 0).byHardware := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨r, vv, dd, cell, w, rd, hev⟩ := actChoice_event_some hi
  have hev2 : actChoice (elaborateText p_ends) hw u 0 =
      (some (.act 0 r vv dd cell w rd), (actChoice (elaborateText p_ends) hw u 0).2) :=
    Prod.ext hev rfl
  rw [hev2]
  simp only [Choice.byHardware, Bool.false_eq_true, not_false_eq_true]

/-- Along histories of the target adversary at `p_ends`: the reachable
    invariant holds at the last state, no choice is by hardware, no answer
    arrived while none is newest, and the ask happened at the take. -/
theorem endsAdv_inv_counts {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) {h : List Choice}
    (hr : ReachedF true (M.decl p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends)) h) :
    InvEnds (lastState (M.init p_ends) h) ∧ beforeHw h = h ∧
      (newestReceived (lastState (M.init p_ends) h).ref 0 0 = none →
        recvsBy 0 0 h = 0) ∧
      (((lastState (M.init p_ends) h).ctl 0).pc = 7 → 1 ≤ asksBy 0 0 h) := by
  induction hr with
  | nil =>
    have hpc0 := ends_pc_init hE
    have hlast0 : lastState (M.init p_ends) ([] : List Choice) = M.init p_ends := by
      simp only [lastState, List.getLast?_nil, Option.map_none, Option.getD_none]
    refine ⟨?_, rfl, ?_, ?_⟩
    · rw [hlast0]; exact invEnds_init hE
    · intro _
      simp only [recvsBy, List.flatMap_nil, List.countP_nil]
    · intro hpc
      rw [hlast0] at hpc
      exact absurd (hpc0.symm.trans hpc) (by omega)
  | @step h0 d hd hr ih =>
    obtain ⟨hinv0, hseg0, hnew0, hpc0⟩ := ih
    have hnone : ∀ ch ∈ h0, ¬ ch.byHardware := noByHardware_of_beforeHw_eq hseg0
    cases hrnd : randomDraw (M.decl p_ends) (endsAdv hw (M.init p_ends) h0).1 with
    | none =>
      simp only [Gabbro.Core.Goal.M1.ProbFresh.rndF_true, hrnd, Option.map_none]
      by_cases hcond : (lastState (M.init p_ends) h0).ref.started 0 = true ∧
          (lastState (M.init p_ends) h0).ref.ended 0 = false
      · cases hrecvAt : recvAtEnds (lastState (M.init p_ends) h0) with
        | none =>
          have hAdv : endsAdv hw (M.init p_ends) h0 =
              actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h0) 0 :=
            schedAdv_act hcond hrecvAt
          have hstepInv := ends_actChoice_step hf hc hinv0 hcond.2
          have hclass := ends_class hf hc hinv0 hstepInv.1
          obtain ⟨i, hi⟩ := ends_instr_exists_of_invEnds hinv0
          obtain ⟨r, vv, dd, cell, w, rd, hev⟩ := actChoice_event_some hi
          have hstep1 : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw
              (lastState (M.init p_ends) h0) (some (.act 0 r vv dd cell w rd))
              (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h0) 0).2 := by
            rw [← hev]; exact hstepInv.1
          have hfacts := ends_act_facts hinv0 hstep1
          have hnewSucc : newestReceived
              (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h0) 0).2.ref 0 0 =
              newestReceived (lastState (M.init p_ends) h0).ref 0 0 :=
            (hclass.2.1 r vv dd cell w rd hev).1
          have hlast : lastState (M.init p_ends)
              (h0 ++ [actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h0) 0]) =
              (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h0) 0).2 := by
            simp only [lastState, List.getLast?_append, List.getLast?_singleton,
              Option.some_or, Option.map_some, Option.getD_some]
          have hrecvsEq : recvsBy 0 0
              (h0 ++ [actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h0) 0]) =
              recvsBy 0 0 h0 := by
            rw [recvsBy_append, hev]
            rcases hfacts.1 with rfl | ⟨q, rfl⟩ | ⟨m, ch', rel', au, rfl⟩ | rfl <;>
              simp only [CEv.emit, List.nil_append, List.countP_cons, List.countP_nil,
                ↓reduceIte, Bool.false_eq_true, add_zero, Option.toList_none,
                Option.toList_some, List.cons_append, List.append_nil]
          rw [hAdv]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hlast]; exact hstepInv.2
          · rw [beforeHw_append_of_none hnone
              (actChoice_not_byHardware_ends ⟨i, hi⟩), hseg0]
          · intro hnew1
            rw [hlast, hnewSucc] at hnew1
            rw [hrecvsEq]
            exact hnew0 hnew1
          · intro hpc3
            rw [hlast] at hpc3
            have hreg0 : ((lastState (M.init p_ends) h0).ctl 0).reg 0 = 0 :=
              hinv0.2.2.2.1
            obtain ⟨-, -, -, -, -, hphase0⟩ := hinv0
            rcases hphase0 with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
              ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
              ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩
            · obtain ⟨q, hrq, hqeq⟩ := (hfacts.2.1 hpc).2
              have hq0 : q = 0 := by rw [hqeq]; exact hreg0
              have hasksEq : asksBy 0 0
                  (h0 ++ [actChoice (elaborateText p_ends) hw
                    (lastState (M.init p_ends) h0) 0]) = asksBy 0 0 h0 + 1 := by
                rw [asksBy_append, hev]
                simp only [CEv.emit, hrq, hq0, Bool.false_eq_true, List.cons_append,
                  List.append_nil, Option.toList_some, List.nil_append, List.countP_cons,
                  List.countP_nil, ↓reduceIte]
                rfl
              rw [hasksEq]; omega
            · have h4 := hfacts.2.2.1 hpc
              omega
            · have h5 := hfacts.2.2.2.1 hpc
              omega
            · by_cases hr0 : ((lastState (M.init p_ends) h0).ctl 0).reg 2 = 0
              · have h6 := (hfacts.2.2.2.2.1 hpc).1 hr0
                omega
              · have h7 := (hfacts.2.2.2.2.1 hpc).2 hr0
                omega
            · have h6 := (hfacts.2.2.2.2.2.1 hpc).1
              omega
            · have h8 := hfacts.2.2.2.2.2.2.1 hpc
              omega
            · have h9 := hfacts.2.2.2.2.2.2.2.1 hpc
              omega
            · have h7 := hfacts.2.2.2.2.2.2.2.2.1 hpc
              omega
            · have h6 := (hfacts.2.2.2.2.2.1 hpc).1
              omega
        | some m =>
          have hAdv : endsAdv hw (M.init p_ends) h0 =
              recvChoice (lastState (M.init p_ends) h0) 0 m :=
            schedAdv_recv hcond hrecvAt
          have hrnd2 : randomDraw (Decl.ofText p_ends)
              (endsAdv hw (M.init p_ends) h0).1 = some (0, m, [1, 1]) := by
            obtain ⟨-, -, rfl⟩ := recvAtEnds_eq_some hrecvAt
            rw [hAdv]
            exact ends_randomDraw_recvTemplate
          have hrnd3 : randomDraw (M.decl p_ends) (endsAdv hw (M.init p_ends) h0).1 =
              some (0, m, [1, 1]) := hrnd2
          rw [hrnd3] at hrnd
          cases hrnd
      · have hAdv : endsAdv hw (M.init p_ends) h0 =
            (none, lastState (M.init p_ends) h0) :=
          schedAdv_wait hcond
        have hlast : lastState (M.init p_ends)
            (h0 ++ [(none, lastState (M.init p_ends) h0)]) =
            lastState (M.init p_ends) h0 := by
          simp only [lastState, List.getLast?_append, List.getLast?_singleton,
            Option.some_or, Option.map_some, Option.getD_some]
        rw [hAdv]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hlast]; exact hinv0
        · have hnb : ¬ Choice.byHardware (none, lastState (M.init p_ends) h0) := by
            simp only [Choice.byHardware, Bool.false_eq_true, not_false_eq_true]
          rw [beforeHw_append_of_none hnone hnb, hseg0]
        · intro hnew1
          rw [hlast] at hnew1
          have hrecEq : recvsBy 0 0 (h0 ++ [(none, lastState (M.init p_ends) h0)]) =
              recvsBy 0 0 h0 := by
            rw [recvsBy_append]
            simp only [CEv.emit, Option.toList_none, List.countP_nil, add_zero]
          rw [hrecEq]
          exact hnew0 hnew1
        · intro hpc3
          rw [hlast] at hpc3
          have haskEq : asksBy 0 0 (h0 ++ [(none, lastState (M.init p_ends) h0)]) =
              asksBy 0 0 h0 := by
            rw [asksBy_append]
            simp only [CEv.emit, Option.toList_none, List.countP_nil, add_zero]
          rw [haskEq]
          exact hpc0 hpc3
    | some ws =>
      have hex : ∃ m, recvAtEnds (lastState (M.init p_ends) h0) = some m ∧
          (lastState (M.init p_ends) h0).ref.started 0 = true ∧
          (lastState (M.init p_ends) h0).ref.ended 0 = false := by
        by_cases hcond : (lastState (M.init p_ends) h0).ref.started 0 = true ∧
            (lastState (M.init p_ends) h0).ref.ended 0 = false
        · cases hrecvAt : recvAtEnds (lastState (M.init p_ends) h0) with
          | none =>
            have hAdv : endsAdv hw (M.init p_ends) h0 =
                actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h0) 0 :=
              schedAdv_act hcond hrecvAt
            have hrndM : randomDraw (M.decl p_ends) (endsAdv hw (M.init p_ends) h0).1 =
                none := by
              have h1 : randomDraw (Decl.ofText p_ends)
                  (endsAdv hw (M.init p_ends) h0).1 = none := by
                rw [hAdv]
                exact randomDraw_actChoice _ _ _ _ _
              exact h1
            rw [hrndM] at hrnd
            cases hrnd
          | some m => exact ⟨m, rfl, hcond.1, hcond.2⟩
        · have hAdv : endsAdv hw (M.init p_ends) h0 =
              (none, lastState (M.init p_ends) h0) :=
            schedAdv_wait hcond
          rw [hAdv] at hrnd
          cases hrnd
      obtain ⟨m, hm, hst, hend⟩ := hex
      obtain ⟨-, -, rfl⟩ := recvAtEnds_eq_some hm
      have hAdv : endsAdv hw (M.init p_ends) h0 =
          recvChoice (lastState (M.init p_ends) h0) 0 (endsMsg 0) :=
        schedAdv_recv ⟨hst, hend⟩ hm
      have hd2 : Drawable ((randomDraw (Decl.ofText p_ends)
          (recvChoice (lastState (M.init p_ends) h0) 0 (endsMsg 0)).1).map
          (fun r => r.2.2)) d := by
        have hd3 : Drawable ((randomDraw (Decl.ofText p_ends)
            (endsAdv hw (M.init p_ends) h0).1).map (fun r => r.2.2)) d := hd
        rwa [hAdv] at hd3
      have hfacts := ends_recv_facts hf hc hinv0 hst hm hd2
      have hrndEq : ((randomDraw (M.decl p_ends) (endsAdv hw (M.init p_ends) h0).1).map
          (fun r => r.2.2)) = some [1, 1] := by
        have h1 : randomDraw (Decl.ofText p_ends) (endsAdv hw (M.init p_ends) h0).1 =
            some (0, endsMsg 0, [1, 1]) := by
          rw [hAdv]; exact ends_randomDraw_recvTemplate
        have h2 : randomDraw (M.decl p_ends) (endsAdv hw (M.init p_ends) h0).1 =
            some (0, endsMsg 0, [1, 1]) := h1
        rw [h2]; rfl
      have hrndEqD : ((randomDraw (Decl.ofText p_ends) (endsAdv hw (M.init p_ends) h0).1).map
          (fun r => r.2.2)) = some [1, 1] := hrndEq
      simp only [CodeModel.decl, Gabbro.Core.Goal.M1.ProbFresh.rndF_true, hrndEqD, Option.map_some,
        Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true]
      have hlast : lastState (M.init p_ends)
          (h0 ++ [withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0)
            (endsAdv hw (M.init p_ends) h0) d]) =
          (withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0)
            (endsAdv hw (M.init p_ends) h0) d).2 := by
        simp only [lastState, List.getLast?_append, List.getLast?_singleton,
          Option.some_or, Option.map_some, Option.getD_some]
      have hwdEq2 : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0)
          (endsAdv hw (M.init p_ends) h0) d =
          withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0)
            (recvChoice (lastState (M.init p_ends) h0) 0 (endsMsg 0)) d := by
        rw [hAdv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hlast, hwdEq2]
        exact hfacts.2.1
      · have hnb : ¬ Choice.byHardware
            (withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0)
              (recvChoice (lastState (M.init p_ends) h0) 0 (endsMsg 0)) d) := by
          have hr : (Decl.ofText p_ends).random (endsMsg 0).qid = [1, 1] := pEnds_decl.2
          have hrne : (Decl.ofText p_ends).random (endsMsg 0).qid ≠ [] := by
            rw [hr]; exact List.cons_ne_nil _ _
          have hwdeq : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0)
              (recvChoice (lastState (M.init p_ends) h0) 0 (endsMsg 0)) d =
              recvChoice (lastState (M.init p_ends) h0) 0 (endsMsg d) :=
            withDraw_recvChoice (Decl.ofText p_ends) _ 0 (endsMsg 0) d hrne
          rw [hwdeq]
          simp only [recvChoice, Choice.byHardware, Bool.false_eq_true,
            not_false_eq_true]
        rw [hwdEq2, beforeHw_append_of_none hnone hnb, hseg0]
      · intro hnew1
        rw [hlast, hwdEq2, hfacts.2.2.1] at hnew1
        cases hnew1
      · intro hpc3
        rw [hlast, hwdEq2, hfacts.2.2.2] at hpc3
        have haskEq : asksBy 0 0
            (h0 ++ [withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0)
              (recvChoice (lastState (M.init p_ends) h0) 0 (endsMsg 0)) d]) =
            asksBy 0 0 h0 := by
          have hr : (Decl.ofText p_ends).random (endsMsg 0).qid = [1, 1] := pEnds_decl.2
          have hrne : (Decl.ofText p_ends).random (endsMsg 0).qid ≠ [] := by
            rw [hr]; exact List.cons_ne_nil _ _
          have hwdeq : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0)
              (recvChoice (lastState (M.init p_ends) h0) 0 (endsMsg 0)) d =
              recvChoice (lastState (M.init p_ends) h0) 0 (endsMsg d) :=
            withDraw_recvChoice (Decl.ofText p_ends) _ 0 (endsMsg 0) d hrne
          rw [hwdeq, asksBy_append]
          simp only [recvChoice, CEv.emit, List.countP_cons, List.countP_nil,
            ↓reduceIte, Bool.false_eq_true, add_zero]
        rw [hwdEq2, haskEq]
        exact hpc0 hpc3

/-- The target adversary at `p_ends` lets each random answer arrive once per
    ask. -/
theorem endsAdv_once {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    Adversary.OncePerAskF true (M.decl p_ends) (M.init p_ends)
      (endsAdv hw (M.init p_ends)) := by
  show Adversary.OncePerAskF true (Decl.ofText p_ends) (M.init p_ends)
    (schedAdv (elaborateText p_ends) hw (M.init p_ends) 0 recvAtEnds)
  apply schedAdv_once
  · intro u m hm
    obtain ⟨-, -, rfl⟩ := recvAtEnds_eq_some hm
    have hr : (Decl.ofText p_ends).random (endsMsg 0).qid = [1, 1] := pEnds_decl.2
    rw [hr]; exact List.cons_ne_nil _ _
  · intro h hr m hm
    obtain ⟨hpc, hnew, rfl⟩ := recvAtEnds_eq_some hm
    have hinv := endsAdv_inv_counts hE hf hc hr
    have hrec : recvsBy 0 0 h = 0 := hinv.2.2.1 hnew
    have hask : 1 ≤ asksBy 0 0 h := hinv.2.2.2 hpc
    show recvsBy 0 0 h < asksBy 0 0 h
    omega
