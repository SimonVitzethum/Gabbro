module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Ends.EndsSteps

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  History predicates for the two paths of the target adversary at `p_ends`
  after the drawn answer arrived: on the long path the context walks the
  take/payload/branch addresses into its loop and never ends; on the short
  path it walks to the stop and ends there. Each is preserved by one step
  of the adversary.
-/

/-- The long-path history predicate at `p_ends`: the drawn payload is `1`,
    context `0` is before the branch or in the loop, has not ended, no
    choice ended it, and the message register carries the drawn answer
    from the take on. -/
def EndsHist1 (u0 : CSys) (h : List Choice) : Prop :=
  InvEnds (lastState u0 h) ∧
  newestReceived (lastState u0 h).ref 0 0 = some (endsMsg 1) ∧
  beforeHw h = h ∧
  (lastState u0 h).ref.ended 0 = false ∧
  (((lastState u0 h).ctl 0).pc = pEndsD.length + 1 ∨ ((lastState u0 h).ctl 0).pc = pEndsD.length + 2 ∨
    ((lastState u0 h).ctl 0).pc = pEndsD.length + 3 ∨ ((lastState u0 h).ctl 0).pc = pEndsD.length + 5 ∨
    ((lastState u0 h).ctl 0).pc = pEndsD.length + 6 ∨ ((lastState u0 h).ctl 0).pc = pEndsD.length + 7) ∧
  ((((lastState u0 h).ctl 0).pc = pEndsD.length + 2 ∨ ((lastState u0 h).ctl 0).pc = pEndsD.length + 3 ∨
      ((lastState u0 h).ctl 0).pc = pEndsD.length + 5 ∨ ((lastState u0 h).ctl 0).pc = pEndsD.length + 6 ∨
      ((lastState u0 h).ctl 0).pc = pEndsD.length + 7) →
    ((lastState u0 h).ctl 0).msg 1 = some (endsMsg 1)) ∧
  (((lastState u0 h).ctl 0).pc = pEndsD.length + 3 → ((lastState u0 h).ctl 0).reg 2 = 1) ∧
  (∀ ch ∈ h, ∀ vv dd cell w rd, ch.1 ≠
    some (.act 0 (some (.endCtx 0)) vv dd cell w rd))

/-- The short-path history predicate at `p_ends`: the drawn payload is `0`,
    context `0` walks to the stop, and once ended an ending choice is in
    the history. -/
def EndsHist0 (u0 : CSys) (h : List Choice) : Prop :=
  InvEnds (lastState u0 h) ∧
  newestReceived (lastState u0 h).ref 0 0 = some (endsMsg 0) ∧
  beforeHw h = h ∧
  (((lastState u0 h).ctl 0).pc = pEndsD.length + 1 ∨ ((lastState u0 h).ctl 0).pc = pEndsD.length + 2 ∨
    ((lastState u0 h).ctl 0).pc = pEndsD.length + 3 ∨ ((lastState u0 h).ctl 0).pc = pEndsD.length + 4) ∧
  ((((lastState u0 h).ctl 0).pc = pEndsD.length + 2 ∨ ((lastState u0 h).ctl 0).pc = pEndsD.length + 3 ∨
      ((lastState u0 h).ctl 0).pc = pEndsD.length + 4) →
    ((lastState u0 h).ctl 0).msg 1 = some (endsMsg 0)) ∧
  (((lastState u0 h).ctl 0).pc = pEndsD.length + 3 → ((lastState u0 h).ctl 0).reg 2 = 0) ∧
  (((lastState u0 h).ref.ended 0 = true → ((lastState u0 h).ctl 0).pc = pEndsD.length + 4) ∧
  ((lastState u0 h).ref.ended 0 = true →
    ∃ ch ∈ h, ∃ vv dd cell w rd, ch.1 =
      some (.act 0 (some (.endCtx 0)) vv dd cell w rd)))

/-- Steps to the stop on the short path, by address. -/
def endsDist0 (u : CSys) : Nat :=
  if u.ref.ended 0 = true then 0
  else if (u.ctl 0).pc = pEndsD.length + 1 then 4
  else if (u.ctl 0).pc = pEndsD.length + 2 then 3
  else if (u.ctl 0).pc = pEndsD.length + 3 then 2
  else if (u.ctl 0).pc = pEndsD.length + 4 then 1
  else 0

/-- One step of the target adversary on the long path at `p_ends` draws
    nothing, keeps the long-path predicate, and adds one acting step. -/
theorem endsHist1_step {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) {h : List Choice}
    (hP : EndsHist1 (M.init p_ends) h) :
    randomDraw (Decl.ofText p_ends) (endsAdv hw (M.init p_ends) h).1 = none ∧
      EndsHist1 (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h]) ∧
      actsCount 0 (h ++ [endsAdv hw (M.init p_ends) h]) = actsCount 0 h + 1 := by
  obtain ⟨hinv, hnew, hseg, hended, hpcases, hmsg, hreg5, hnoend⟩ := hP
  have hAdv : endsAdv hw (M.init p_ends) h =
      actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0 :=
    schedAdv_act ⟨ends_started0 hinv, hended⟩ (recvAtEnds_none_of_newest_some hnew)
  have hstepInv := ends_actChoice_step hf hc hinv hended
  have hclass := ends_class hf hc hinv hstepInv.1
  obtain ⟨i, hi⟩ := ends_instr_exists_of_invEnds hinv
  obtain ⟨r, vv, dd, cell, w, rd, hev⟩ := actChoice_event_some hi
  have hstep1 : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw
      (lastState (M.init p_ends) h) (some (.act 0 r vv dd cell w rd))
      (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2 := by
    rw [← hev]; exact hstepInv.1
  have hfacts := ends_act_facts hinv hstep1
  have hactClause := hclass.2.1 r vv dd cell w rd hev
  have hnewSucc : newestReceived
      (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ref 0 0 =
      newestReceived (lastState (M.init p_ends) h).ref 0 0 := hactClause.1
  have hmsgDisj : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
        ((lastState (M.init p_ends) h).ctl 0).msg 1 ∨
      ((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 1 ∨
      ((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 5 := hactClause.2.2.2
  have hpcSuccCases :
      ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 2 ∨
      ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 3 ∨
      ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 5 ∨
      ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 6 ∨
      ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 7 := by
    rcases hpcases with hpc | hpc | hpc | hpc | hpc | hpc
    · exact Or.inl (hfacts.2.2.1 hpc)
    · exact Or.inr (Or.inl (hfacts.2.2.2.1 hpc))
    · have hr1 := hreg5 hpc
      have hrne : ((lastState (M.init p_ends) h).ctl 0).reg 2 ≠ 0 := by omega
      exact Or.inr (Or.inr (Or.inl ((hfacts.2.2.2.2.1 hpc).2 hrne)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hfacts.2.2.2.2.2.2.1 hpc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hfacts.2.2.2.2.2.2.2.1 hpc))))
    · exact Or.inr (Or.inr (Or.inl (hfacts.2.2.2.2.2.2.2.2.1 hpc)))
  have hmsgSucc : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
      some (endsMsg 1) := by
    rcases hpcases with hpc | hpc | hpc | hpc | hpc | hpc
    · have hm := (hfacts.2.2.2.2.2.2.2.2.2 (Or.inl hpc))
      rw [hm]; exact hnew
    · have hm : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
          ((lastState (M.init p_ends) h).ctl 0).msg 1 := by
        rcases hmsgDisj with h1 | h1 | h1
        · exact h1
        · omega
        · omega
      rw [hm]
      exact hmsg (Or.inl hpc)
    · have hm : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
          ((lastState (M.init p_ends) h).ctl 0).msg 1 := by
        rcases hmsgDisj with h1 | h1 | h1
        · exact h1
        · omega
        · omega
      rw [hm]
      exact hmsg (Or.inr (Or.inl hpc))
    · have hm := (hfacts.2.2.2.2.2.2.2.2.2 (Or.inr hpc))
      rw [hm]; exact hnew
    · have hm : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
          ((lastState (M.init p_ends) h).ctl 0).msg 1 := by
        rcases hmsgDisj with h1 | h1 | h1
        · exact h1
        · omega
        · omega
      rw [hm]
      exact hmsg (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
    · have hm : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
          ((lastState (M.init p_ends) h).ctl 0).msg 1 := by
        rcases hmsgDisj with h1 | h1 | h1
        · exact h1
        · omega
        · omega
      rw [hm]
      exact hmsg (Or.inr (Or.inr (Or.inr (Or.inr hpc))))
  have hregSucc :
      (((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc =
        pEndsD.length + 3 →
      ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).reg 2 = 1) := by
    intro hpc5
    have hreg := ends_reg2_of_pc5 hstepInv.2 hpc5 hmsgSucc
    exact hreg
  have hendSucc : (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ref.ended 0 =
      (lastState (M.init p_ends) h).ref.ended 0 := by
    apply ends_act_ended hinv hstep1
    intro hpc6
    rcases hpcases with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  have hlast : lastState (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h]) =
      (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2 := by
    rw [lastState_append_singleton, hAdv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlast]; exact hstepInv.2
    · rw [hlast, hnewSucc]; exact hnew
    · have hnone : ∀ ch ∈ h, ¬ ch.byHardware := noByHardware_of_beforeHw_eq hseg
      rw [hAdv, beforeHw_append_of_none hnone
        (actChoice_not_byHardware_ends ⟨i, hi⟩), hseg]
    · rw [hlast, hendSucc]; exact hended
    · rw [hlast]; exact Or.inr hpcSuccCases
    · intro _
      rw [hlast]; exact hmsgSucc
    · intro hpc5
      rw [hlast] at hpc5 ⊢
      exact hregSucc hpc5
    · intro ch hmem vv dd cell w rd
      have hch : ch = endsAdv hw (M.init p_ends) h ∨
          ch ∈ h := by
        have hmem2 := hmem
        rw [List.mem_append] at hmem2
        rcases hmem2 with h1 | h1
        · exact Or.inr h1
        · simp only [List.mem_singleton] at h1
          exact Or.inl h1
      rcases hch with rfl | h1
      · rw [hAdv]
        exact ends_actChoice_ne_endCtx hinv hpcases vv dd cell w rd
      · exact hnoend ch h1 vv dd cell w rd
  · rw [hAdv, actsCount_append, hev]
    rfl

/-- One step of the target adversary on the short path at `p_ends` draws
    nothing, keeps the short-path predicate, keeps endedness when already
    ended, and otherwise moves one step closer to the stop. -/
theorem endsHist0_step {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) {h : List Choice}
    (hP : EndsHist0 (M.init p_ends) h) :
    randomDraw (Decl.ofText p_ends) (endsAdv hw (M.init p_ends) h).1 = none ∧
      EndsHist0 (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h]) ∧
      ((lastState (M.init p_ends) h).ref.ended 0 = true →
        (lastState (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h])).ref.ended 0 = true) ∧
      ((lastState (M.init p_ends) h).ref.ended 0 = false →
        endsDist0 (lastState (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h])) + 1 =
          endsDist0 (lastState (M.init p_ends) h)) := by
  obtain ⟨hinv, hnew, hseg, hpcases, hmsg, hreg5, hendedPc, hendedMem⟩ := hP
  by_cases hendT : (lastState (M.init p_ends) h).ref.ended 0 = true
  · have hAdv : endsAdv hw (M.init p_ends) h =
        (none, lastState (M.init p_ends) h) :=
      schedAdv_wait (fun hcon => by rw [hendT] at hcon; cases hcon.2)
    have hlast : lastState (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h]) =
        lastState (M.init p_ends) h := by
      rw [lastState_append_singleton, hAdv]
    have hnone : ∀ ch ∈ h, ¬ ch.byHardware := noByHardware_of_beforeHw_eq hseg
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAdv]; rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlast]; exact hinv
      · rw [hlast]; exact hnew
      · have hnb : ¬ Choice.byHardware (none, lastState (M.init p_ends) h) := by
          simp only [Choice.byHardware, Bool.false_eq_true, not_false_eq_true]
        rw [hAdv, beforeHw_append_of_none hnone hnb, hseg]
      · rw [hlast]; exact hpcases
      · intro hpc
        rw [hlast] at hpc ⊢
        exact hmsg hpc
      · intro hpc
        rw [hlast] at hpc ⊢
        exact hreg5 hpc
      · intro hend
        rw [hlast] at hend ⊢
        exact hendedPc hend
      · intro hend
        rw [hlast] at hend
        obtain ⟨ch, hch, vv, dd, cell, w, rd, hform⟩ := hendedMem hend
        exact ⟨ch, List.mem_append_left _ hch, vv, dd, cell, w, rd, hform⟩
    · intro _
      rw [hlast]; exact hendT
    · intro hfalse
      rw [hendT] at hfalse
      cases hfalse
  · have hendF : (lastState (M.init p_ends) h).ref.ended 0 = false := by
      cases hb : (lastState (M.init p_ends) h).ref.ended 0 with
      | false => rfl
      | true => exact absurd hb hendT
    have hAdv : endsAdv hw (M.init p_ends) h =
        actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0 :=
      schedAdv_act ⟨ends_started0 hinv, hendF⟩ (recvAtEnds_none_of_newest_some hnew)
    have hstepInv := ends_actChoice_step hf hc hinv hendF
    have hclass := ends_class hf hc hinv hstepInv.1
    obtain ⟨i, hi⟩ := ends_instr_exists_of_invEnds hinv
    obtain ⟨r, vv, dd, cell, w, rd, hev⟩ := actChoice_event_some hi
    have hstep1 : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw
        (lastState (M.init p_ends) h) (some (.act 0 r vv dd cell w rd))
        (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2 := by
      rw [← hev]; exact hstepInv.1
    have hfacts := ends_act_facts hinv hstep1
    have hactClause := hclass.2.1 r vv dd cell w rd hev
    have hnewSucc : newestReceived
        (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ref 0 0 =
        newestReceived (lastState (M.init p_ends) h).ref 0 0 := hactClause.1
    have hmsgDisj : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
          ((lastState (M.init p_ends) h).ctl 0).msg 1 ∨
        ((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 1 ∨
        ((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 5 := hactClause.2.2.2
    have hmsgSucc : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
        some (endsMsg 0) := by
      rcases hpcases with hpc | hpc | hpc | hpc
      · have hm := (hfacts.2.2.2.2.2.2.2.2.2 (Or.inl hpc))
        rw [hm]; exact hnew
      · have hm : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
            ((lastState (M.init p_ends) h).ctl 0).msg 1 := by
          rcases hmsgDisj with h1 | h1 | h1
          · exact h1
          · omega
          · omega
        rw [hm]
        exact hmsg (Or.inl hpc)
      · have hm : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
            ((lastState (M.init p_ends) h).ctl 0).msg 1 := by
          rcases hmsgDisj with h1 | h1 | h1
          · exact h1
          · omega
          · omega
        rw [hm]
        exact hmsg (Or.inr (Or.inl hpc))
      · have hm : ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).msg 1 =
            ((lastState (M.init p_ends) h).ctl 0).msg 1 := by
          rcases hmsgDisj with h1 | h1 | h1
          · exact h1
          · omega
          · omega
        rw [hm]
        exact hmsg (Or.inr (Or.inr hpc))
    have hpcSuccCases :
        ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 2 ∨
        ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 3 ∨
        ((actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 4 := by
      rcases hpcases with hpc | hpc | hpc | hpc
      · exact Or.inl (hfacts.2.2.1 hpc)
      · exact Or.inr (Or.inl (hfacts.2.2.2.1 hpc))
      · have hr0 := hreg5 hpc
        exact Or.inr (Or.inr ((hfacts.2.2.2.2.1 hpc).1 hr0))
      · exact Or.inr (Or.inr ((hfacts.2.2.2.2.2.1 hpc).1))
    have hendSuccOfPc6 : ((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 4 →
        (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ref.ended 0 =
          true := by
      intro hpc6
      have hi6 : (elaborateText p_ends).instr ((lastState (M.init p_ends) h).ctl 0).pc =
          some .stop := by
        rw [hpc6, ends_instr_elab]
        simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte]
      simp only [actChoice, hi6, execStepOf]
      show upd (lastState (M.init p_ends) h).ref.ended 0 true 0 = true
      exact updAtSelf _ _ _
    have hendSuccFalse : ((lastState (M.init p_ends) h).ctl 0).pc ≠ pEndsD.length + 4 →
        (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ref.ended 0 =
          false := by
      intro hpcne
      have h1 := ends_act_ended hinv hstep1 hpcne
      rw [h1]; exact hendF
    have hlast : lastState (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h]) =
        (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2 := by
      rw [lastState_append_singleton, hAdv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAdv]
      exact randomDraw_actChoice _ _ _ _ _
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlast]; exact hstepInv.2
      · rw [hlast, hnewSucc]; exact hnew
      · have hnone : ∀ ch ∈ h, ¬ ch.byHardware := noByHardware_of_beforeHw_eq hseg
        rw [hAdv, beforeHw_append_of_none hnone
          (actChoice_not_byHardware_ends ⟨i, hi⟩), hseg]
      · rw [hlast]; exact Or.inr hpcSuccCases
      · intro _
        rw [hlast]; exact hmsgSucc
      · intro hpc5
        rw [hlast] at hpc5 ⊢
        have hreg := ends_reg2_of_pc5 hstepInv.2 hpc5 hmsgSucc
        exact hreg
      · intro hendSuccT
        rw [hlast] at hendSuccT ⊢
        rcases hpcases with hpc | hpc | hpc | hpc
        · have h1 := hendSuccFalse (by omega)
          rw [h1] at hendSuccT
          cases hendSuccT
        · have h1 := hendSuccFalse (by omega)
          rw [h1] at hendSuccT
          cases hendSuccT
        · have h1 := hendSuccFalse (by omega)
          rw [h1] at hendSuccT
          cases hendSuccT
        · exact (hfacts.2.2.2.2.2.1 hpc).1
      · intro hendSuccT
        rw [hlast] at hendSuccT
        rcases hpcases with hpc | hpc | hpc | hpc
        · have h1 := hendSuccFalse (by omega)
          rw [h1] at hendSuccT
          cases hendSuccT
        · have h1 := hendSuccFalse (by omega)
          rw [h1] at hendSuccT
          cases hendSuccT
        · have h1 := hendSuccFalse (by omega)
          rw [h1] at hendSuccT
          cases hendSuccT
        · have hr6 : r = some (.endCtx 0) := (hfacts.2.2.2.2.2.1 hpc).2
          rw [hAdv]
          refine ⟨actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0,
            List.mem_append_right _ (List.mem_singleton_self _), vv, dd, cell, w, rd, ?_⟩
          rw [hev, hr6]
    · intro hcon
      rw [hendF] at hcon
      cases hcon
    · intro _
      rw [hlast]
      have hneTrue : ¬ ((lastState (M.init p_ends) h).ref.ended 0 = true) := hendT
      rcases hpcases with hpc | hpc | hpc | hpc
      · have hdPred : endsDist0 (lastState (M.init p_ends) h) = 4 := by
          simp only [endsDist0, if_neg hneTrue, if_pos hpc]
        have hdSucc : endsDist0
            (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2 = 3 := by
          have hpc4 : ((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 2 := hfacts.2.2.1 hpc
          have hend4 := hendSuccFalse (by omega)
          have hne4 : ¬ ((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ref.ended 0 = true) := by
            rw [hend4]
            intro hcon
            cases hcon
          simp only [endsDist0, if_neg hne4, if_neg (show ¬(((actChoice
              (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 1) by omega),
            if_pos hpc4]
        omega
      · have hdPred : endsDist0 (lastState (M.init p_ends) h) = 3 := by
          simp only [endsDist0, if_neg hneTrue, if_neg (show ¬(((lastState
              (M.init p_ends) h).ctl 0).pc = pEndsD.length + 1) by omega), if_pos hpc]
        have hdSucc : endsDist0
            (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2 = 2 := by
          have hpc5 : ((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 3 := hfacts.2.2.2.1 hpc
          have hend5 := hendSuccFalse (by omega)
          have hne5 : ¬ ((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ref.ended 0 = true) := by
            rw [hend5]
            intro hcon
            cases hcon
          simp only [endsDist0, if_neg hne5,
            if_neg (show ¬(((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 1) by omega),
            if_neg (show ¬(((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 2) by omega),
            if_pos hpc5]
        omega
      · have hdPred : endsDist0 (lastState (M.init p_ends) h) = 2 := by
          simp only [endsDist0, if_neg hneTrue,
            if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 1) by omega),
            if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 2) by omega),
            if_pos hpc]
        have hdSucc : endsDist0
            (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2 = 1 := by
          have hr0 := hreg5 hpc
          have hpc6 : ((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 4 :=
            (hfacts.2.2.2.2.1 hpc).1 hr0
          have hend6 := hendSuccFalse (by omega)
          have hne6 : ¬ ((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ref.ended 0 = true) := by
            rw [hend6]
            intro hcon
            cases hcon
          simp only [endsDist0, if_neg hne6,
            if_neg (show ¬(((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 1) by omega),
            if_neg (show ¬(((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 2) by omega),
            if_neg (show ¬(((actChoice (elaborateText p_ends) hw
              (lastState (M.init p_ends) h) 0).2.ctl 0).pc = pEndsD.length + 3) by omega),
            if_pos hpc6]
        omega
      · have hdPred : endsDist0 (lastState (M.init p_ends) h) = 1 := by
          simp only [endsDist0, if_neg hneTrue,
            if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 1) by omega),
            if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 2) by omega),
            if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 3) by omega),
            if_pos hpc]
        have hdSucc : endsDist0
            (actChoice (elaborateText p_ends) hw (lastState (M.init p_ends) h) 0).2 = 0 := by
          have hend6 := hendSuccOfPc6 hpc
          simp only [endsDist0, if_pos hend6]
        omega
