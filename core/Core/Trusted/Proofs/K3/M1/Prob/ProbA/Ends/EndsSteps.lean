module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Ends.EndsOnce

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The first steps of the target adversary at `p_ends` (ask, drawn receive),
  and small facts about acting choices there: the state after an append,
  non-ending at the ask, drawability of the coin, the register read off at
  the branch address, and that no non-stop acting choice ends the context.
-/

/-- The last state after one appended choice. -/
theorem lastState_append_singleton {u0 : CSys} {h : List Choice} {ch : Choice} :
    lastState u0 (h ++ [ch]) = ch.2 := by
  simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.map_some, Option.getD_some]

/-- Context `0` has not ended at the ask in an invariant state of `p_ends`. -/
theorem ends_ended_false_of_pc2 {u : CSys} (hu : InvEnds u) (hpc : (u.ctl 0).pc = pEndsD.length) :
    u.ref.ended 0 = false := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc0, -, -, hend0, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ |
    ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ |
    ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩
  · exact hend0
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)

/-- The draws of the fair coin at `p_ends` are `0` and `1`. -/
theorem ends_drawable {u : CSys} {d : Nat} (hd : d < 2) :
    Drawable ((randomDraw (Decl.ofText p_ends) (recvChoice u 0 (endsMsg 0)).1).map
      (fun r => r.2.2)) d := by
  intro ws hws
  rw [ends_randomDraw_recvTemplate] at hws
  simp only [Option.map_some, Option.some.injEq] at hws
  subst hws
  refine ⟨hd, ?_⟩
  have hd01 : d = 0 ∨ d = 1 := by omega
  rcases hd01 with rfl | rfl <;> exact Nat.zero_lt_one

/-- At the branch address of `p_ends`, register `2` is the payload of the
    message register. -/
theorem ends_reg2_of_pc5 {u : CSys} {m : Msg} (hu : InvEnds u) (hpc : (u.ctl 0).pc = pEndsD.length + 3)
    (hmsg : (u.ctl 0).msg 1 = some m) : (u.ctl 0).reg 2 = m.payload := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ |
    ⟨hpc0, hreg2, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ |
    ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · rw [hmsg] at hreg2
    exact hreg2
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)

/-- An acting choice away from the stop does not end the context. -/
theorem ends_actChoice_ne_endCtx {hw : Hw} {u : CSys} (hu : InvEnds u)
    (hpc : (u.ctl 0).pc = pEndsD.length + 1 ∨ (u.ctl 0).pc = pEndsD.length + 2 ∨ (u.ctl 0).pc = pEndsD.length + 3 ∨
      (u.ctl 0).pc = pEndsD.length + 5 ∨ (u.ctl 0).pc = pEndsD.length + 6 ∨ (u.ctl 0).pc = pEndsD.length + 7) :
    ∀ vv dd cell w rd, (actChoice (elaborateText p_ends) hw u 0).1 ≠
      some (.act 0 (some (.endCtx 0)) vv dd cell w rd) := by
  have hex := ends_instr_exists_of_invEnds hu
  obtain ⟨i, hi⟩ := hex
  have hev : (actChoice (elaborateText p_ends) hw u 0).1 =
      some (.act 0 (execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_ends)) i)
        (visibleTo u.ref (execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_ends)) i))
        (actDur hw u 0 i) (hw.timingCell (u.ref.dom 0))
        (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) i
          (touchOf (u.ctl 0) (execCtlOf u.ref ((u.ctl 0).atJoin (elaborateText p_ends)) i) i))
        i.readsArrival) := by
    simp only [actChoice, hi]
  intro vv dd cell w rd hcon
  rw [hev] at hcon
  simp only [Option.some.injEq, CEv.act.injEq] at hcon
  obtain ⟨-, hstepEq, -⟩ := hcon
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ |
    ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ |
    ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩
  · rcases hpc with h1 | h1 | h1 | h1 | h1 | h1 <;> exact absurd (hpc0.symm.trans h1) (by omega)
  · rw [hpc0, ends_instr_elab] at hi
    simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte, Option.some.injEq] at hi
    subst hi
    simp only [execStepOf] at hstepEq
    cases hstepEq
  · rw [hpc0, ends_instr_elab] at hi
    simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
      show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega,
      ↓reduceIte, Option.some.injEq] at hi
    subst hi
    simp only [execStepOf] at hstepEq
    cases hstepEq
  · rw [hpc0, ends_instr_elab] at hi
    simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
      show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
      show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte, Option.some.injEq] at hi
    subst hi
    simp only [execStepOf] at hstepEq
    cases hstepEq
  · rcases hpc with h1 | h1 | h1 | h1 | h1 | h1 <;> exact absurd (hpc0.symm.trans h1) (by omega)
  · rw [hpc0, ends_instr_elab] at hi
    simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
      show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
      show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
      show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte, Option.some.injEq] at hi
    subst hi
    simp only [execStepOf] at hstepEq
    cases hstepEq
  · rw [hpc0, ends_instr_elab] at hi
    simp only [show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
      show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
      show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
      show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega, ↓reduceIte, Option.some.injEq,
      show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega] at hi
    subst hi
    simp only [execStepOf] at hstepEq
    cases hstepEq
  · rw [hpc0, ends_instr_elab] at hi
    simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
      show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
      show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
      show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
      show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte, Option.some.injEq] at hi
    subst hi
    simp only [execStepOf] at hstepEq
    cases hstepEq
  · rcases hpc with h1 | h1 | h1 | h1 | h1 | h1 <;> exact absurd (hpc0.symm.trans h1) (by omega)

/-- The first choice of the target adversary at `p_ends` is the ask. -/
theorem endsAdv_first {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    endsAdv hw (M.init p_ends) [] =
        actChoice (elaborateText p_ends) hw (M.init p_ends) 0 ∧
      InvEnds (actChoice (elaborateText p_ends) hw (M.init p_ends) 0).2 ∧
      ((actChoice (elaborateText p_ends) hw (M.init p_ends) 0).2.ctl 0).pc = pEndsD.length + 1 ∧
      newestReceived (actChoice (elaborateText p_ends) hw (M.init p_ends) 0).2.ref 0 0 =
        none ∧
      (actChoice (elaborateText p_ends) hw (M.init p_ends) 0).2.ref.ended 0 = false ∧
      actsCount 0 [actChoice (elaborateText p_ends) hw (M.init p_ends) 0] = 1 ∧
      randomDraw (Decl.ofText p_ends) (endsAdv hw (M.init p_ends) []).1 = none := by
  have hinv0 := invEnds_init hE
  have hpc0 := ends_pc_init hE
  have hend0 : (M.init p_ends).ref.ended 0 = false :=
    ends_ended_false_of_pc2 hinv0 hpc0
  have hlast0 : lastState (M.init p_ends) ([] : List Choice) = M.init p_ends := by
    simp only [lastState, List.getLast?_nil, Option.map_none, Option.getD_none]
  have hAdv : endsAdv hw (M.init p_ends) [] =
      actChoice (elaborateText p_ends) hw (M.init p_ends) 0 := by
    have h1 : endsAdv hw (M.init p_ends) [] =
        actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) []) 0 :=
      schedAdv_act (by rw [hlast0]; exact ⟨ends_started0 hinv0, hend0⟩)
        (by rw [hlast0]; exact recvAtEnds_none_of_pc_ne (by omega))
    rwa [hlast0] at h1
  have hstepInv := ends_actChoice_step hf hc hinv0 hend0
  have hclass := ends_class hf hc hinv0 hstepInv.1
  obtain ⟨i, hi⟩ := ends_instr_exists_of_invEnds hinv0
  obtain ⟨r, vv, dd, cell, w, rd, hev⟩ := actChoice_event_some hi
  have hstep1 : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends)
      (some (.act 0 r vv dd cell w rd))
      (actChoice (elaborateText p_ends) hw (M.init p_ends) 0).2 := by
    rw [← hev]; exact hstepInv.1
  have hfacts := ends_act_facts hinv0 hstep1
  have hpc3 : ((actChoice (elaborateText p_ends) hw (M.init p_ends) 0).2.ctl 0).pc = pEndsD.length + 1 :=
    (hfacts.2.1 hpc0).1
  have hnew : newestReceived (actChoice (elaborateText p_ends) hw (M.init p_ends) 0).2.ref 0 0 =
      newestReceived (M.init p_ends).ref 0 0 :=
    (hclass.2.1 r vv dd cell w rd hev).1
  have hacts : actsCount 0 [actChoice (elaborateText p_ends) hw (M.init p_ends) 0] = 1 := by
    have h1 : actsCount 0 ([] ++ [actChoice (elaborateText p_ends) hw (M.init p_ends) 0]) =
        actsCount 0 ([] : List Choice) + 1 := by
      rw [actsCount_append, hev]
      rfl
    exact h1
  refine ⟨hAdv, hstepInv.2, hpc3, ?_, ?_, hacts, ?_⟩
  · rw [hnew]; exact ends_newest_init hE
  · exact ends_ended_false_of_pc3 hstepInv.2 hpc3
  · rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _

/-- The second choice at `p_ends` lets the drawn answer arrive. -/
theorem endsAdv_second {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) {d : Nat} (hd : d < 2) :
    endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []] =
        recvChoice (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0
          (endsMsg 0) ∧
      InvEnds (withDraw (Decl.ofText p_ends)
        (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
        (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) d).2 ∧
      newestReceived (withDraw (Decl.ofText p_ends)
        (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
        (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) d).2.ref 0 0 =
        some (endsMsg d) ∧
      ((lastState (M.init p_ends)
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) d])).ctl 0).pc = pEndsD.length + 1 ∧
      (lastState (M.init p_ends)
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) d])).ref.ended 0 =
        false ∧
      beforeHw ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) d]) =
        [endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) d] ∧
      actsCount 0 ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) d]) = 1 := by
  have hfirst := endsAdv_first hE hf hc
  set h1 : List Choice := [endsAdv hw (M.init p_ends) []] with hh1
  have hlast1 : lastState (M.init p_ends) h1 =
      (actChoice (elaborateText p_ends) hw (M.init p_ends) 0).2 := by
    rw [hh1]
    simp only [lastState, List.getLast?_singleton, Option.map_some, Option.getD_some,
      hfirst.1]
  have hinv1 : InvEnds (lastState (M.init p_ends) h1) := by
    rw [hlast1]; exact hfirst.2.1
  have hpc3 : ((lastState (M.init p_ends) h1).ctl 0).pc = pEndsD.length + 1 := by
    rw [hlast1]; exact hfirst.2.2.1
  have hnew1 : newestReceived (lastState (M.init p_ends) h1).ref 0 0 = none := by
    rw [hlast1]; exact hfirst.2.2.2.1
  have hend1 : (lastState (M.init p_ends) h1).ref.ended 0 = false := by
    rw [hlast1]; exact hfirst.2.2.2.2.1
  have hrecvAt : recvAtEnds (lastState (M.init p_ends) h1) = some (endsMsg 0) :=
    recvAtEnds_some_of hpc3 hnew1
  have hAdv : endsAdv hw (M.init p_ends) h1 =
      recvChoice (lastState (M.init p_ends) h1) 0 (endsMsg 0) :=
    schedAdv_recv ⟨ends_started0 hinv1, hend1⟩ hrecvAt
  have hfacts := ends_recv_facts hf hc hinv1 (ends_started0 hinv1) hrecvAt
    (ends_drawable (u := lastState (M.init p_ends) h1) hd)
  have hwdEq : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h1)
      (endsAdv hw (M.init p_ends) h1) d =
      withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h1)
        (recvChoice (lastState (M.init p_ends) h1) 0 (endsMsg 0)) d := by
    rw [hAdv]
  have hlast2 : lastState (M.init p_ends)
      (h1 ++ [withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h1)
        (endsAdv hw (M.init p_ends) h1) d]) =
      (withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h1)
        (recvChoice (lastState (M.init p_ends) h1) 0 (endsMsg 0)) d).2 := by
    rw [lastState_append_singleton, hwdEq]
  have hseg1 : beforeHw h1 = h1 := by
    have hnb : ¬ (actChoice (elaborateText p_ends) hw (M.init p_ends) 0).byHardware :=
      actChoice_not_byHardware_ends (ends_instr_exists_of_invEnds (invEnds_init hE))
    have h1eq : h1 = [actChoice (elaborateText p_ends) hw (M.init p_ends) 0] := by
      rw [hh1, hfirst.1]
    rw [h1eq]
    exact beforeHw_eq_of_none (by
      intro ch hch
      simp only [List.mem_singleton] at hch
      subst hch
      exact hnb)
  have hnb2 : ¬ Choice.byHardware
      (withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h1)
        (recvChoice (lastState (M.init p_ends) h1) 0 (endsMsg 0)) d) := by
    have hr : (Decl.ofText p_ends).random (endsMsg 0).qid = [1, 1] := pEnds_decl.2
    have hrne : (Decl.ofText p_ends).random (endsMsg 0).qid ≠ [] := by
      rw [hr]; exact List.cons_ne_nil _ _
    have hwdeq : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h1)
        (recvChoice (lastState (M.init p_ends) h1) 0 (endsMsg 0)) d =
        recvChoice (lastState (M.init p_ends) h1) 0 (endsMsg d) :=
      withDraw_recvChoice (Decl.ofText p_ends) _ 0 (endsMsg 0) d hrne
    rw [hwdeq]
    simp only [recvChoice, Choice.byHardware, Bool.false_eq_true, not_false_eq_true]
  have hacts2 : actsCount 0
      (h1 ++ [withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h1)
        (endsAdv hw (M.init p_ends) h1) d]) = 1 := by
    have hr : (Decl.ofText p_ends).random (endsMsg 0).qid = [1, 1] := pEnds_decl.2
    have hrne : (Decl.ofText p_ends).random (endsMsg 0).qid ≠ [] := by
      rw [hr]; exact List.cons_ne_nil _ _
    have hwdeq : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h1)
        (endsAdv hw (M.init p_ends) h1) d =
        recvChoice (lastState (M.init p_ends) h1) 0 (endsMsg d) := by
      rw [hAdv]
      exact withDraw_recvChoice (Decl.ofText p_ends) _ 0 (endsMsg 0) d hrne
    have hacts1 : actsCount 0 h1 = 1 := by
      have h1eq : h1 = [actChoice (elaborateText p_ends) hw (M.init p_ends) 0] := by
        rw [hh1, hfirst.1]
      rw [h1eq]; exact hfirst.2.2.2.2.2.1
    rw [hwdeq, actsCount_append, hacts1]
    simp only [recvChoice, ↓reduceIte, add_zero]
  refine ⟨hAdv, ?_, ?_, ?_, ?_, ?_, hacts2⟩
  · rw [hwdEq]
    exact hfacts.2.1
  · rw [hwdEq]
    exact hfacts.2.2.1
  · rw [hlast2, hfacts.2.2.2, hpc3]
  · rw [hlast2]
    exact ends_ended_false_of_pc3 hfacts.2.1 (hfacts.2.2.2.trans hpc3)
  · rw [hwdEq, beforeHw_append_of_none (noByHardware_of_beforeHw_eq hseg1) hnb2, hseg1]
