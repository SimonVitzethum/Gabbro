module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsClass

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Progress and the probabilistic guarantee of `p_ends`: from every invariant
  state context `0` reaches a synchronising step (ask, send or stop) by acting
  steps alone, within a fuel given by the address and the taken payload; and
  the declared ending bound `1/2` holds for every adversary, since not ending
  within `100` steps needs the long loop, which only the drawn payload `1`
  (probability `1/2`) enters.
-/

/-- Context `0` has started in an invariant state of `p_ends`. -/
theorem ends_started0 {u : CSys} (hu : InvEnds u) : u.ref.started 0 = true := by
  have h := hu.1.1 0
  rw [h]
  rfl

/-- The acting choice at an invariant, not ended state of `p_ends` is a step
    of machine A and keeps the invariant. -/
theorem ends_actChoice_step {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvEnds u) (hend : u.ref.ended 0 = false) :
    CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u (actChoice (elaborateText p_ends) hw u 0).1
      (actChoice (elaborateText p_ends) hw u 0).2 ∧ InvEnds (actChoice (elaborateText p_ends) hw u 0).2 := by
  have hu' : InvEnds u := hu
  obtain ⟨hcore, -, -, -, -, hphase⟩ := hu
  have hfin : ¬ CodeFinal (Decl.ofText p_ends) u :=
    not_codeFinal_core (ends_started0 hu') hend (ends_decl_outside 0)
  rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend8, -⟩
  · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.ask 0) := by
      rw [hpc, ends_instr_elab]
      rfl
    have hs := actChoice_cstep' hfin (ends_decl_outside 0) (ends_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 0)
    exact ⟨hs, (ends_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.take 1 0) := by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (ends_decl_outside 0) (ends_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 0)
    exact ⟨hs, (ends_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (ends_decl_outside 0) (ends_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 2 1)
    exact ⟨hs, (ends_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.branch 2 (pEndsD.length + 5)) := by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (ends_decl_outside 0) (ends_started0 hu') hend hi
      (execOf_branch hw u.ref 0 _ _ _ 2 11)
    exact ⟨hs, (ends_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some .stop := by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (ends_decl_outside 0) (ends_started0 hu') hend hi
      (execOf_stop hw u.ref _ _ _)
    exact ⟨hs, (ends_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.take 1 0) := by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (ends_decl_outside 0) (ends_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 0)
    exact ⟨hs, (ends_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.send 0 0 0 0 false none) := by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (ends_decl_outside 0) (ends_started0 hu') hend hi
      (execOf_send hw u.ref 0 _ _ _ 0 0 0 0 false none)
    exact ⟨hs, (ends_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.jump (pEndsD.length + 5)) := by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (ends_decl_outside 0) (ends_started0 hu') hend hi
      (execOf_jump hw u.ref 0 _ _ _ 11)
    exact ⟨hs, (ends_class hf hc hu' hs).1⟩
  · rw [hend8] at hend
    cases hend

/-- The event of an acting choice is an acting event. -/
theorem actChoice_event_some {code : Code} {hw : Hw} {u : CSys} {i : Instr}
    (hi : code.instr (u.ctl 0).pc = some i) :
    ∃ r vv d cell w rd, (actChoice code hw u 0).1 = some (.act 0 r vv d cell w rd) := by
  simp only [actChoice, hi]
  exact ⟨_, _, _, _, _, _, rfl⟩

/-- An acting choice event is neither a crash, a fault nor a glitch. -/
theorem actChoice_event_ne {code : Code} {hw : Hw} {u : CSys} {i : Instr}
    (hi : code.instr (u.ctl 0).pc = some i) (e : Option CEv)
    (he : e = (actChoice code hw u 0).1) :
    e ≠ some (.env .crash) ∧ (∀ l v, e ≠ some (.env (.fault l v))) ∧
      ∀ c pc r v cap, e ≠ some (.glitch c pc r v cap) := by
  obtain ⟨r, vv, d, cell, w, rd, hev⟩ := actChoice_event_some hi
  rw [he, hev]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases h
  · intro l v h
    cases h
  · intro c pc r v cap h
    cases h

/-- The event of the acting choice at an ask. -/
theorem actChoice_ask_event {code : Code} {hw : Hw} {u : CSys} {q : Reg}
    (hi : code.instr (u.ctl 0).pc = some (.ask q)) :
    ∃ vv d cell w rd, (actChoice code hw u 0).1 =
      some (.act 0 (some (.ask 0 ((u.ctl 0).reg q))) vv d cell w rd) := by
  simp only [actChoice, hi, execStepOf]
  exact ⟨_, _, _, _, _, rfl⟩

/-- The event of the acting choice at a send. -/
theorem actChoice_send_event {code : Code} {hw : Hw} {u : CSys}
    {q pl : Reg} {lb ch : Nat} {rel : Bool} {au : Option Reg}
    (hi : code.instr (u.ctl 0).pc = some (.send q pl lb ch rel au)) :
    ∃ m ch' rel' a vv d cell w rd, (actChoice code hw u 0).1 =
      some (.act 0 (some (.send 0 m ch' rel' a)) vv d cell w rd) := by
  simp only [actChoice, hi, execStepOf]
  exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

/-- The event of the acting choice at a stop. -/
theorem actChoice_stop_event {code : Code} {hw : Hw} {u : CSys}
    (hi : code.instr (u.ctl 0).pc = some .stop) :
    ∃ vv d cell w rd, (actChoice code hw u 0).1 =
      some (.act 0 (some (.endCtx 0)) vv d cell w rd) := by
  simp only [actChoice, hi, execStepOf]
  exact ⟨_, _, _, _, _, rfl⟩

/-- The address after an acting choice. -/
theorem actChoice_succ_pc {code : Code} {hw : Hw} {u : CSys} {i : Instr}
    (hi : code.instr (u.ctl 0).pc = some i) :
    ((actChoice code hw u 0).2.ctl 0).pc =
      (execCtlOf u.ref ((u.ctl 0).atJoin code) i).pc := by
  simp only [actChoice, hi, upd, ↓reduceIte]

/-- The fuel of an invariant state of `p_ends`: acting steps to a synchronising
    step, by address and, at the message payload and branch addresses, by the
    taken payload. -/
def endsFuel (u : CSys) : Nat :=
  if (u.ctl 0).pc = pEndsD.length then 0
  else if (u.ctl 0).pc = pEndsD.length + 1 then 4
  else if (u.ctl 0).pc = pEndsD.length + 2 then
    (if ((u.ctl 0).msg 1).elim 0 Msg.payload = 0 then 2 else 3)
  else if (u.ctl 0).pc = pEndsD.length + 3 then
    (if (u.ctl 0).reg 2 = 0 then 1 else 2)
  else if (u.ctl 0).pc = pEndsD.length + 4 then 0
  else if (u.ctl 0).pc = pEndsD.length + 5 then 1
  else if (u.ctl 0).pc = pEndsD.length + 6 then 0
  else if (u.ctl 0).pc = pEndsD.length + 7 then 2
  else 0

theorem endsFuel_pc2 {u : CSys} (hpc : (u.ctl 0).pc = pEndsD.length) : endsFuel u = 0 := by
  simp only [endsFuel, hpc, ↓reduceIte]

theorem endsFuel_pc3 {u : CSys} (hpc : (u.ctl 0).pc = pEndsD.length + 1) : endsFuel u = 4 := by
  simp only [endsFuel, hpc, show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte]

theorem endsFuel_pc4 {u : CSys} (hpc : (u.ctl 0).pc = pEndsD.length + 2) :
    endsFuel u = if ((u.ctl 0).msg 1).elim 0 Msg.payload = 0 then 2 else 3 := by
  simp only [endsFuel, hpc,
    show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
    show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega, ↓reduceIte]

theorem endsFuel_pc5 {u : CSys} (hpc : (u.ctl 0).pc = pEndsD.length + 3) :
    endsFuel u = if (u.ctl 0).reg 2 = 0 then 1 else 2 := by
  simp only [endsFuel, hpc,
    show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
    show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
    show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte]

theorem endsFuel_pc6 {u : CSys} (hpc : (u.ctl 0).pc = pEndsD.length + 4) : endsFuel u = 0 := by
  simp only [endsFuel, hpc,
    show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
    show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
    show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
    show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte]

theorem endsFuel_pc7 {u : CSys} (hpc : (u.ctl 0).pc = pEndsD.length + 5) : endsFuel u = 1 := by
  simp only [endsFuel, hpc,
    show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
    show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
    show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega,
    show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
    show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte]

theorem endsFuel_pc8 {u : CSys} (hpc : (u.ctl 0).pc = pEndsD.length + 6) : endsFuel u = 0 := by
  simp only [endsFuel, hpc,
    show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
    show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
    show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega,
    show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
    show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega,
    show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega, ↓reduceIte]

theorem endsFuel_pc9 {u : CSys} (hpc : (u.ctl 0).pc = pEndsD.length + 7) : endsFuel u = 2 := by
  simp only [endsFuel, hpc,
    show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
    show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
    show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega,
    show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
    show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega,
    show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
    show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte]

/-- From an invariant, not ended state of `p_ends`, context `0` reaches a
    synchronising step by acting steps alone. -/
theorem ends_progressEnabled {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    ∀ (k : Nat) (u : CSys), InvEnds u → u.ref.ended 0 = false → endsFuel u ≤ k →
      ProgressEnabled (elaborateText p_ends) (Decl.ofText p_ends) hw u 0 := by
  intro k
  induction k with
  | zero =>
    intro u hu hend hfuel
    have hu' : InvEnds u := hu
    obtain ⟨hcore, -, -, -, -, hphase⟩ := hu
    rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend8, -⟩
    · -- ask
      have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.ask 0) := by
        rw [hpc, ends_instr_elab]
        rfl
      obtain ⟨hstep, -⟩ := ends_actChoice_step hf hc hu' hend
      obtain ⟨vv, d, cell, w, rd, hev⟩ := actChoice_ask_event hi
      rw [hev] at hstep
      refine ⟨[], _, _, vv, d, cell, w, rd, _, ReachesBy.refl _, ?_, hstep, rfl,
        True.intro⟩
      intro e he
      cases he
    · simp only [endsFuel_pc3 hpc] at hfuel
      omega
    · simp only [endsFuel_pc4 hpc] at hfuel
      by_cases h0 : ((u.ctl 0).msg 1).elim 0 Msg.payload = 0
      · rw [if_pos h0] at hfuel
        omega
      · rw [if_neg h0] at hfuel
        omega
    · simp only [endsFuel_pc5 hpc] at hfuel
      by_cases h0 : (u.ctl 0).reg 2 = 0
      · rw [if_pos h0] at hfuel
        omega
      · rw [if_neg h0] at hfuel
        omega
    · -- stop
      have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some .stop := by
        rw [hpc, ends_instr_elab]
        simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte]
      obtain ⟨hstep, -⟩ := ends_actChoice_step hf hc hu' hend
      obtain ⟨vv, d, cell, w, rd, hev⟩ := actChoice_stop_event hi
      rw [hev] at hstep
      refine ⟨[], _, _, vv, d, cell, w, rd, _, ReachesBy.refl _, ?_, hstep, rfl,
        True.intro⟩
      intro e he
      cases he
    · simp only [endsFuel_pc7 hpc] at hfuel
      omega
    · -- send
      have hi : (elaborateText p_ends).instr (u.ctl 0).pc =
          some (.send 0 0 0 0 false none) := by
        rw [hpc, ends_instr_elab]
        simp only [show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
          show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
          show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega,
          show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
          show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega,
          show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega, ↓reduceIte]
      obtain ⟨hstep, -⟩ := ends_actChoice_step hf hc hu' hend
      obtain ⟨m, ch', rel', a, vv, d, cell, w, rd, hev⟩ := actChoice_send_event hi
      rw [hev] at hstep
      refine ⟨[], _, _, vv, d, cell, w, rd, _, ReachesBy.refl _, ?_, hstep, rfl,
        True.intro⟩
      intro e he
      cases he
    · simp only [endsFuel_pc9 hpc] at hfuel
      omega
    · rw [hend8] at hend
      cases hend
  | succ k ih =>
    intro u hu hend hfuel
    have hu' : InvEnds u := hu
    obtain ⟨hcore, -, -, hreg0, -, hphase⟩ := hu
    by_cases hle : endsFuel u ≤ k
    · exact ih u hu' hend hle
    have hfuelpos : 0 < endsFuel u := by omega
    -- one acting step, then the induction hypothesis at the successor
    obtain ⟨hstep, hinv⟩ := ends_actChoice_step hf hc hu' hend
    set u1 := (actChoice (elaborateText p_ends) hw u 0).2 with hu1def
    have hend1 : u1.ref.ended 0 = false := by
      rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend8, -⟩
      · exact absurd hfuelpos (by simp only [endsFuel_pc2 hpc]; omega)
      · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.take 1 0) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega,
            ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.branch 2 (pEndsD.length + 5)) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · exact absurd hfuelpos (by simp only [endsFuel_pc6 hpc]; omega)
      · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.take 1 0) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · exact absurd hfuelpos (by simp only [endsFuel_pc8 hpc]; omega)
      · have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.jump (pEndsD.length + 5)) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte]
        rw [hu1def]
        simp only [actChoice, hi, execStepOf]
        exact hend
      · rw [hend8] at hend
        cases hend
    have hfuel1 : endsFuel u1 < endsFuel u := by
      obtain ⟨-, -, -, -, -, hphase1⟩ := hinv
      rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, hreg2, hmsg, -, -⟩ |
        ⟨hpc, hreg2, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend8, -⟩
      · -- ask: fuel `0`, contradictory to `hfuelpos`
        simp only [endsFuel_pc2 hpc] at hfuelpos
        omega
      · -- take `7 → 8`: fuel `4` to at most `3`
        have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.take 1 0) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_ends)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pEndsD.length + 2 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = pEndsD.length + 2
          rw [hpcA, hpc]
        simp only [endsFuel_pc4 hpc1, endsFuel_pc3 hpc]
        by_cases h0 : ((u1.ctl 0).msg 1).elim 0 Msg.payload = 0
        · rw [if_pos h0]
          omega
        · rw [if_neg h0]
          omega
      · -- message payload `4 → 5`
        have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega,
            ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_ends)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pEndsD.length + 3 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = pEndsD.length + 3
          rw [hpcA, hpc]
        have hreg1 : (u1.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload := by
          have hclass := ends_class hf hc hu' hstep
          obtain ⟨r', vv', d', cell', w', rd', hev⟩ := actChoice_event_some hi
          have hmsg1eq : (u1.ctl 0).msg 1 = (u.ctl 0).msg 1 := by
            have h4 := hclass.2.1 r' vv' d' cell' w' rd' hev
            rcases h4.2.2.2 with h | h | h
            · exact h
            · exact absurd (hpc.symm.trans h) (by omega)
            · exact absurd (hpc.symm.trans h) (by omega)
          rcases hclass.1.2.2.2.2.2 with ⟨hpcE, -, -, -, -⟩ | ⟨hpcE, -, -, -, -⟩ |
            ⟨hpcE, -, -, -, -⟩ | ⟨hpcE, hreg2E, -, -, -⟩ | ⟨hpcE, -, -, -, -⟩ |
            ⟨hpcE, -, -, -, -⟩ | ⟨hpcE, -, -, -, -⟩ | ⟨hpcE, -, -, -, -⟩ |
            ⟨hpcE, -, -, -, -⟩
          · exact absurd (hpcE.symm.trans hpc1) (by omega)
          · exact absurd (hpcE.symm.trans hpc1) (by omega)
          · exact absurd (hpcE.symm.trans hpc1) (by omega)
          · exact hreg2E.trans (congrArg (fun x => x.elim 0 Msg.payload) hmsg1eq)
          · exact absurd (hpcE.symm.trans hpc1) (by omega)
          · exact absurd (hpcE.symm.trans hpc1) (by omega)
          · exact absurd (hpcE.symm.trans hpc1) (by omega)
          · exact absurd (hpcE.symm.trans hpc1) (by omega)
          · exact absurd (hpcE.symm.trans hpc1) (by omega)
        simp only [endsFuel_pc5 hpc1, endsFuel_pc4 hpc, hreg1]
        by_cases h0 : ((u.ctl 0).msg 1).elim 0 Msg.payload = 0
        · rw [if_pos h0, if_pos h0]
          omega
        · rw [if_neg h0, if_neg h0]
          omega
      · -- branch `5 → 6` or `7`
        have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.branch 2 (pEndsD.length + 5)) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte]
        have hregA : ((u.ctl 0).atJoin (elaborateText p_ends)).reg 2 = (u.ctl 0).reg 2 := rfl
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_ends)).pc = (u.ctl 0).pc := rfl
        by_cases h0 : (u.ctl 0).reg 2 = 0
        · have hpc1 : (u1.ctl 0).pc = pEndsD.length + 4 := by
            rw [hu1def, actChoice_succ_pc hi]
            simp only [execCtlOf, hregA, h0, ↓reduceIte, Ctl.branched, hpcA, hpc]
          simp only [endsFuel_pc6 hpc1, endsFuel_pc5 hpc, h0, ↓reduceIte]
          omega
        · have hpc1 : (u1.ctl 0).pc = pEndsD.length + 5 := by
            rw [hu1def, actChoice_succ_pc hi]
            simp only [execCtlOf, hregA, h0, ↓reduceIte, Ctl.branched, hpcA, hpc]
          simp only [endsFuel_pc7 hpc1, endsFuel_pc5 hpc, h0, ↓reduceIte]
          omega
      · simp only [endsFuel_pc6 hpc] at hfuelpos
        omega
      · -- loop take `7 → 8`
        have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.take 1 0) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte]
        have hpcA : ((u.ctl 0).atJoin (elaborateText p_ends)).pc = (u.ctl 0).pc := rfl
        have hpc1 : (u1.ctl 0).pc = pEndsD.length + 6 := by
          rw [hu1def, actChoice_succ_pc hi]
          show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = pEndsD.length + 6
          rw [hpcA, hpc]
        simp only [endsFuel_pc8 hpc1, endsFuel_pc7 hpc]
        omega
      · simp only [endsFuel_pc8 hpc] at hfuelpos
        omega
      · -- jump `9 → 7`
        have hi : (elaborateText p_ends).instr (u.ctl 0).pc = some (.jump (pEndsD.length + 5)) := by
          rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte]
        have hpc1 : (u1.ctl 0).pc = pEndsD.length + 5 := by
          rw [hu1def, actChoice_succ_pc hi]
          show (execCtlOf u.ref ((u.ctl 0).atJoin (elaborateText p_ends))
            (.jump (pEndsD.length + 5))).pc = pEndsD.length + 5
          rfl
        simp only [endsFuel_pc7 hpc1, endsFuel_pc9 hpc]
        omega
      · rw [hend8] at hend
        cases hend
    obtain ⟨es, u', st, vv, d, cell, w, rd, t, hreach, hcond, hfinal, hsync, hfresh⟩ :=
      ih u1 hinv hend1 (by omega)
    refine ⟨(actChoice (elaborateText p_ends) hw u 0).1 :: es, u', st, vv, d, cell, w, rd, t,
      ReachesBy.cons _ hstep hreach, ?_, hfinal, hsync, hfresh⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · have hi : (elaborateText p_ends).instr (u.ctl 0).pc ≠ none := by
        obtain ⟨-, -, -, -, -, hphase2⟩ := hu'
        rcases hphase2 with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend8, -⟩
        · rw [hpc, ends_instr_elab]
          simp only [↓reduceIte, Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte,
            Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega,
            ↓reduceIte, Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte, Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
            show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte,
            Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
            show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte, Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega,
            show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
            show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega,
            show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega, ↓reduceIte,
            Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hpc, ends_instr_elab]
          simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
            show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte, Option.some_ne_none, not_false_eq_true]
          intro hcon; cases hcon
        · rw [hend8] at hend
          cases hend
      obtain ⟨i, hi2⟩ := Option.ne_none_iff_exists'.mp hi
      exact actChoice_event_ne hi2 _ rfl
    · exact hcond e he

end Gabbro.Core.Goal.M1
