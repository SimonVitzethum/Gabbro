module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivNV
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivGuaranteesRest
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsSeg
public import Core.Trusted.Proofs.AB.Run.Sim

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  History facts at `p_priv` under the privacy adversary: the invariant, the
  address and ended flag as functions of the acting count, the newest
  answers read off the adversary's view, the form of the history's choices,
  and the asks already made at each take. From these: the adversary answers
  each ask once, and the view determines its next choice (blindness).
-/

/-- A tick preserves the ended flag. -/
theorem ended_tick_apply (s : State) (c d : Nat) (rd : Bool) (x : Ctx) :
    (Step.apply s (.tick c d rd)).ended x = s.ended x := by
  refine Gabbro.Core.AB.apply_ended_noend s (.tick c d rd) x ?_ ?_ ?_
  · intro c' h
    cases h
  · intro h
    cases h
  · intro c₀ h
    cases h

/-- At an invariant, not ended state of `p_priv` the address holds an instruction. -/
theorem priv_instr_exists_of_inv {hw : Hw} (hf : hw.faults = false)
    (hc : hw.cpuFaults = false) {u : CSys} (hu : InvPriv u)
    (hend : u.ref.ended 0 = false) :
    ∃ i, (elaborateText p_priv).instr (u.ctl 0).pc = some i := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩
  · exact ⟨.const 7 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 8 1, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 9 2, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.ask 7, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.take 1 7, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.msgPayload 2 1, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.ask 8, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.take 1 8, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.msgPayload 3 1, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.ask 9, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.take 1 9, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.msgPayload 4 1, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.arith .land 5 2 8, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.arith .lor 5 5 4, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.arith .land 6 3 5, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 0 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 1 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 5 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 2 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 3 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 4 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 7 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 8 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.const 9 0, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.send 0 6 0 0 false none, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.stop, by rw [hpc, priv_instr_elab]; exact rfl⟩
  · exact ⟨.stop, by rw [hpc, priv_instr_elab]; exact rfl⟩

/-- The acting choice at an address holding an instruction, in general form. -/
theorem actChoice_form_gen {code : Code} {hw : Hw} {u : CSys} {i : Instr}
    (hi : code.instr (u.ctl 0).pc = some i) :
    (actChoice code hw u 0).1 =
      some (.act 0 (execStepOf 0 u.ref ((u.ctl 0).atJoin code) i)
        (visibleTo u.ref (execStepOf 0 u.ref ((u.ctl 0).atJoin code) i))
        (actDur hw u 0 i) (hw.timingCell (u.ref.dom 0))
        (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) i
          (touchOf (u.ctl 0) (execCtlOf u.ref ((u.ctl 0).atJoin code) i) i))
        i.readsArrival) := by
  simp only [actChoice, hi]

/-- The ended flag after the stop acting choice, in general form. -/
theorem actChoice_ended_stop_gen {code : Code} {hw : Hw} {u : CSys} {i : Instr}
    (hi : code.instr (u.ctl 0).pc = some i) (hstop : i = .stop) :
    (actChoice code hw u 0).2.ref.ended 0 = true := by
  subst hstop
  have htick : (actChoice code hw u 0).2.ref.ended 0 =
      (applyOpt u.ref (execStepOf 0 u.ref ((u.ctl 0).atJoin code) .stop)).ended 0 := by
    simp only [actChoice, hi]
    exact ended_tick_apply _ _ _ _ _
  rw [htick]
  simp only [execStepOf, applyOpt, Step.apply, upd, ↓reduceIte]

/-- The ended flag after a non-stop acting choice, in general form. -/
theorem actChoice_ended_ne_gen {code : Code} {hw : Hw} {u : CSys} {i : Instr}
    (hi : code.instr (u.ctl 0).pc = some i) (hstop : i ≠ .stop) :
    (actChoice code hw u 0).2.ref.ended 0 = u.ref.ended 0 := by
  have htick : (actChoice code hw u 0).2.ref.ended 0 =
      (applyOpt u.ref (execStepOf 0 u.ref ((u.ctl 0).atJoin code) i)).ended 0 := by
    simp only [actChoice, hi]
    exact ended_tick_apply _ _ _ _ _
  rw [htick]
  cases i <;> simp only [execStepOf, applyOpt, Step.apply, upd, ↓reduceIte] <;>
    try (exact absurd rfl hstop)

/-- An acting choice does not change the received answers, in general form. -/
theorem actChoice_received_gen {code : Code} {hw : Hw} {u : CSys} {i : Instr}
    (hi : code.instr (u.ctl 0).pc = some i) :
    (actChoice code hw u 0).2.ref.received = u.ref.received := by
  cases i <;> simp only [actChoice, hi, execStepOf, applyOpt, Step.apply, State.charge]

/-- The acting choice at an ask, in general form. -/
theorem actChoice_ask_gen {code : Code} {hw : Hw} {u : CSys} {r : Reg}
    (hi : code.instr (u.ctl 0).pc = some (.ask r)) :
    (actChoice code hw u 0).1 =
      some (.act 0 (some (.ask 0 (((u.ctl 0).atJoin code).reg r)))
        (visibleTo u.ref (some (.ask 0 (((u.ctl 0).atJoin code).reg r))))
        (actDur hw u 0 (.ask r)) (hw.timingCell (u.ref.dom 0))
        (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (.ask r)
          (touchOf (u.ctl 0) (execCtlOf u.ref ((u.ctl 0).atJoin code) (.ask r)) (.ask r)))
        ((Instr.ask r).readsArrival)) := by
  simp only [actChoice, hi, execStepOf]

/-- The acting choice at an address holding an instruction is an acting step
    of context `0`, with the reference step `execStepOf` gives. -/
theorem priv_actChoice_form {hw : Hw} {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) :
    ∃ r vv d cell w rd, r =
        execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) i ∧
      (actChoice (elaborateText p_priv) hw u 0).1 =
        some (.act 0 r vv d cell w rd) := by
  exact ⟨execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) i,
    visibleTo u.ref (execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) i),
    actDur hw u 0 i, hw.timingCell (u.ref.dom 0),
    hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) i
      (touchOf (u.ctl 0) (execCtlOf u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) i) i),
    i.readsArrival, rfl, actChoice_form_gen hi⟩

/-- The ended flag after the stop acting choice is true. -/
theorem priv_actChoice_ended_stop {hw : Hw} {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) (hstop : i = .stop) :
    (actChoice (elaborateText p_priv) hw u 0).2.ref.ended 0 = true := by
  exact actChoice_ended_stop_gen hi hstop

/-- The ended flag after an acting choice at a non-stop instruction is unchanged. -/
theorem priv_actChoice_ended_ne {hw : Hw} {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) (hstop : i ≠ .stop) :
    (actChoice (elaborateText p_priv) hw u 0).2.ref.ended 0 = u.ref.ended 0 := by
  exact actChoice_ended_ne_gen hi hstop

/-- An acting choice does not change the received answers. -/
theorem priv_actChoice_received {hw : Hw} {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) :
    (actChoice (elaborateText p_priv) hw u 0).2.ref.received = u.ref.received := by
  exact actChoice_received_gen hi

/-- The address in an invariant state of `p_priv` is at most `29`. -/
theorem priv_pc_le_29 {u : CSys} (hu : InvPriv u) : (u.ctl 0).pc ≤ 35 := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ <;> omega

/-- Register `7` of `p_priv` holds `0` at the first ask. -/
theorem priv_reg7_of_pc7 {u : CSys} (hu : InvPriv u) (hpc : (u.ctl 0).pc = 13) :
    (u.ctl 0).reg 7 = 0 := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, hreg, -, -, -, -, -⟩ <;> omega

/-- Register `8` of `p_priv` holds `1` at the second ask. -/
theorem priv_reg8_of_pc10 {u : CSys} (hu : InvPriv u) (hpc : (u.ctl 0).pc = 16) :
    (u.ctl 0).reg 8 = 1 := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ <;> omega

/-- Register `9` of `p_priv` holds `2` at the third ask. -/
theorem priv_reg9_of_pc13 {u : CSys} (hu : InvPriv u) (hpc : (u.ctl 0).pc = 19) :
    (u.ctl 0).reg 9 = 2 := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ <;> omega

/-- The start context of `p_priv` stands at the first const. -/
theorem priv_pc_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((M.init p_priv).ctl 0).pc = 10 := by
  have h1 : (M.init p_priv).ctl 0 = Ctl.init (elaborateText p_priv) 0 := by
    simp only [CodeModel.init, priv_code_eq hE, codeInit]
  rw [h1]
  show (Ctl.init (elaborateText p_priv) 0).pc = 10
  simp only [Ctl.init, priv_entry_elab]

/-- The view-receive count over an appended choice. -/
theorem recvEvCount_append (decl : Decl) (c q : Nat) (h : List Choice) (ch : Choice) :
    recvEvCount decl c q (h ++ [ch]) =
      recvEvCount decl c q h + ([viewOf decl ch].filter (recvPred c q)).length := by
  simp only [recvEvCount, List.map_append, List.map_cons, List.map_nil, List.filter_append,
    List.length_append]


/-- The instruction at the first ask of `p_priv`. -/
theorem priv_instr_ask7 : (elaborateText p_priv).instr 13 = some (.ask 7) := by
  rw [priv_instr_elab]
  simp only [show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega,
    show ¬((13 : Nat) = 12) by omega, ↓reduceIte]

/-- The instruction at the second ask of `p_priv`. -/
theorem priv_instr_ask8 : (elaborateText p_priv).instr 16 = some (.ask 8) := by
  rw [priv_instr_elab]
  simp only [show ¬((16 : Nat) = 10) by omega, show ¬((16 : Nat) = 11) by omega,
    show ¬((16 : Nat) = 12) by omega, show ¬((16 : Nat) = 13) by omega,
    show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega, ↓reduceIte]

/-- The instruction at the third ask of `p_priv`. -/
theorem priv_instr_ask9 : (elaborateText p_priv).instr 19 = some (.ask 9) := by
  rw [priv_instr_elab]
  simp only [show ¬((19 : Nat) = 10) by omega, show ¬((19 : Nat) = 11) by omega,
    show ¬((19 : Nat) = 12) by omega, show ¬((19 : Nat) = 13) by omega,
    show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega,
    show ¬((19 : Nat) = 16) by omega, show ¬((19 : Nat) = 17) by omega,
    show ¬((19 : Nat) = 18) by omega, ↓reduceIte]

/-- An acting choice at an ask increments the ask count of its question. -/
theorem priv_ask_increment {hw : Hw} {u : CSys} {h0 : List Choice} {r q : Nat}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask r))
    (hreg : ((u.ctl 0).atJoin (elaborateText p_priv)).reg r = q) :
    asksBy 0 q (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) = asksBy 0 q h0 + 1 := by
  rw [asksBy_append]
  have hfask : (actChoice (elaborateText p_priv) hw u 0).1 =
      some (.act 0 (some (.ask 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg r)))
        (visibleTo u.ref (some (.ask 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg r))))
        (actDur hw u 0 (.ask r)) (hw.timingCell (u.ref.dom 0))
        (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (.ask r)
          (touchOf (u.ctl 0)
            (execCtlOf u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) (.ask r)) (.ask r)))
        ((Instr.ask r).readsArrival)) :=
    actChoice_ask_gen hi
  rw [hfask, hreg]
  show asksBy 0 q h0 + ([Step.ask 0 q,
      Step.tick 0 (actDur hw u 0 (.ask r)) (Instr.ask r).readsArrival,
      Step.touch 0 (hw.timingCell (u.ref.dom 0))
        (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (.ask r)
          (touchOf (u.ctl 0)
            (execCtlOf u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) (.ask r)) (.ask r)))].countP
      (fun st => match st with
      | .ask c' q' => c' == 0 && q' == q
      | _ => false)) = asksBy 0 q h0 + 1
  simp only [List.countP_cons, List.countP_nil, beq_self_eq_true, Bool.true_and, ↓reduceIte,
    Bool.false_eq_true, if_false]

/-- Below the stop address of `p_priv` the context has not ended. -/
theorem priv_ended_false_of_pc_le28 {u : CSys} (hu : InvPriv u)
    (hpc : (u.ctl 0).pc ≤ 34) : u.ref.ended 0 = false := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ | ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, -, -, hend, -⟩
  <;> first | exact hend | omega

/-- Register `7` of `p_priv` always holds `0` in invariant states. -/
theorem priv_reg7_zero {u : CSys} (hu : InvPriv u) : (u.ctl 0).reg 7 = 0 := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ |
    ⟨-, -, -, -, -, -, hreg, -, -, -, -, -⟩ <;> exact hreg

/-- Register `8` of `p_priv` holds `1` from the second const to the clearing. -/
theorem priv_reg8_one_of_pc {u : CSys} (hu : InvPriv u)
    (hpc : 12 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 32) : (u.ctl 0).reg 8 = 1 := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, hreg, -, -, -, -⟩ <;> omega

/-- Register `9` of `p_priv` holds `2` from the third const to the clearing. -/
theorem priv_reg9_two_of_pc {u : CSys} (hu : InvPriv u)
    (hpc : 13 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 32) : (u.ctl 0).reg 9 = 2 := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ | ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ |
    ⟨hpc', -, -, -, -, -, -, -, hreg, -, -, -⟩ <;> first | exact hreg | omega

theorem priv_instr_at14 : (elaborateText p_priv).instr 20 = some (.take 1 9) := by
  rw [priv_instr_elab]
  simp only [show ¬((20 : Nat) = 10) by omega, show ¬((20 : Nat) = 11) by omega, show ¬((20 : Nat) = 12) by omega,
      show ¬((20 : Nat) = 13) by omega, show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega,
      show ¬((20 : Nat) = 16) by omega, show ¬((20 : Nat) = 17) by omega, show ¬((20 : Nat) = 18) by omega,
      show ¬((20 : Nat) = 19) by omega,
    ↓reduceIte]

theorem priv_instr_at15 : (elaborateText p_priv).instr 21 = some (.msgPayload 4 1) := by
  rw [priv_instr_elab]
  simp only [show ¬((21 : Nat) = 10) by omega, show ¬((21 : Nat) = 11) by omega, show ¬((21 : Nat) = 12) by omega,
      show ¬((21 : Nat) = 13) by omega, show ¬((21 : Nat) = 14) by omega, show ¬((21 : Nat) = 15) by omega,
      show ¬((21 : Nat) = 16) by omega, show ¬((21 : Nat) = 17) by omega, show ¬((21 : Nat) = 18) by omega,
      show ¬((21 : Nat) = 19) by omega, show ¬((21 : Nat) = 20) by omega,
    ↓reduceIte]

theorem priv_instr_at16 : (elaborateText p_priv).instr 22 = some (.arith .land 5 2 8) := by
  rw [priv_instr_elab]
  simp only [show ¬((22 : Nat) = 10) by omega, show ¬((22 : Nat) = 11) by omega, show ¬((22 : Nat) = 12) by omega,
      show ¬((22 : Nat) = 13) by omega, show ¬((22 : Nat) = 14) by omega, show ¬((22 : Nat) = 15) by omega,
      show ¬((22 : Nat) = 16) by omega, show ¬((22 : Nat) = 17) by omega, show ¬((22 : Nat) = 18) by omega,
      show ¬((22 : Nat) = 19) by omega, show ¬((22 : Nat) = 20) by omega, show ¬((22 : Nat) = 21) by omega,
    ↓reduceIte]

theorem priv_instr_at17 : (elaborateText p_priv).instr 23 = some (.arith .lor 5 5 4) := by
  rw [priv_instr_elab]
  simp only [show ¬((23 : Nat) = 10) by omega, show ¬((23 : Nat) = 11) by omega, show ¬((23 : Nat) = 12) by omega,
      show ¬((23 : Nat) = 13) by omega, show ¬((23 : Nat) = 14) by omega, show ¬((23 : Nat) = 15) by omega,
      show ¬((23 : Nat) = 16) by omega, show ¬((23 : Nat) = 17) by omega, show ¬((23 : Nat) = 18) by omega,
      show ¬((23 : Nat) = 19) by omega, show ¬((23 : Nat) = 20) by omega, show ¬((23 : Nat) = 21) by omega,
      show ¬((23 : Nat) = 22) by omega,
    ↓reduceIte]

theorem priv_instr_at18 : (elaborateText p_priv).instr 24 = some (.arith .land 6 3 5) := by
  rw [priv_instr_elab]
  simp only [show ¬((24 : Nat) = 10) by omega, show ¬((24 : Nat) = 11) by omega, show ¬((24 : Nat) = 12) by omega,
      show ¬((24 : Nat) = 13) by omega, show ¬((24 : Nat) = 14) by omega, show ¬((24 : Nat) = 15) by omega,
      show ¬((24 : Nat) = 16) by omega, show ¬((24 : Nat) = 17) by omega, show ¬((24 : Nat) = 18) by omega,
      show ¬((24 : Nat) = 19) by omega, show ¬((24 : Nat) = 20) by omega, show ¬((24 : Nat) = 21) by omega,
      show ¬((24 : Nat) = 22) by omega, show ¬((24 : Nat) = 23) by omega,
    ↓reduceIte]

theorem priv_instr_at19 : (elaborateText p_priv).instr 25 = some (.const 0 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((25 : Nat) = 10) by omega, show ¬((25 : Nat) = 11) by omega, show ¬((25 : Nat) = 12) by omega,
      show ¬((25 : Nat) = 13) by omega, show ¬((25 : Nat) = 14) by omega, show ¬((25 : Nat) = 15) by omega,
      show ¬((25 : Nat) = 16) by omega, show ¬((25 : Nat) = 17) by omega, show ¬((25 : Nat) = 18) by omega,
      show ¬((25 : Nat) = 19) by omega, show ¬((25 : Nat) = 20) by omega, show ¬((25 : Nat) = 21) by omega,
      show ¬((25 : Nat) = 22) by omega, show ¬((25 : Nat) = 23) by omega, show ¬((25 : Nat) = 24) by omega,
    ↓reduceIte]

theorem priv_instr_at20 : (elaborateText p_priv).instr 26 = some (.const 1 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((26 : Nat) = 10) by omega, show ¬((26 : Nat) = 11) by omega, show ¬((26 : Nat) = 12) by omega,
      show ¬((26 : Nat) = 13) by omega, show ¬((26 : Nat) = 14) by omega, show ¬((26 : Nat) = 15) by omega,
      show ¬((26 : Nat) = 16) by omega, show ¬((26 : Nat) = 17) by omega, show ¬((26 : Nat) = 18) by omega,
      show ¬((26 : Nat) = 19) by omega, show ¬((26 : Nat) = 20) by omega, show ¬((26 : Nat) = 21) by omega,
      show ¬((26 : Nat) = 22) by omega, show ¬((26 : Nat) = 23) by omega, show ¬((26 : Nat) = 24) by omega,
      show ¬((26 : Nat) = 25) by omega,
    ↓reduceIte]

theorem priv_instr_at21 : (elaborateText p_priv).instr 27 = some (.const 5 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((27 : Nat) = 10) by omega, show ¬((27 : Nat) = 11) by omega, show ¬((27 : Nat) = 12) by omega,
      show ¬((27 : Nat) = 13) by omega, show ¬((27 : Nat) = 14) by omega, show ¬((27 : Nat) = 15) by omega,
      show ¬((27 : Nat) = 16) by omega, show ¬((27 : Nat) = 17) by omega, show ¬((27 : Nat) = 18) by omega,
      show ¬((27 : Nat) = 19) by omega, show ¬((27 : Nat) = 20) by omega, show ¬((27 : Nat) = 21) by omega,
      show ¬((27 : Nat) = 22) by omega, show ¬((27 : Nat) = 23) by omega, show ¬((27 : Nat) = 24) by omega,
      show ¬((27 : Nat) = 25) by omega, show ¬((27 : Nat) = 26) by omega,
    ↓reduceIte]

theorem priv_instr_at22 : (elaborateText p_priv).instr 28 = some (.const 2 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((28 : Nat) = 10) by omega, show ¬((28 : Nat) = 11) by omega, show ¬((28 : Nat) = 12) by omega,
      show ¬((28 : Nat) = 13) by omega, show ¬((28 : Nat) = 14) by omega, show ¬((28 : Nat) = 15) by omega,
      show ¬((28 : Nat) = 16) by omega, show ¬((28 : Nat) = 17) by omega, show ¬((28 : Nat) = 18) by omega,
      show ¬((28 : Nat) = 19) by omega, show ¬((28 : Nat) = 20) by omega, show ¬((28 : Nat) = 21) by omega,
      show ¬((28 : Nat) = 22) by omega, show ¬((28 : Nat) = 23) by omega, show ¬((28 : Nat) = 24) by omega,
      show ¬((28 : Nat) = 25) by omega, show ¬((28 : Nat) = 26) by omega, show ¬((28 : Nat) = 27) by omega,
    ↓reduceIte]

theorem priv_instr_at23 : (elaborateText p_priv).instr 29 = some (.const 3 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((29 : Nat) = 10) by omega, show ¬((29 : Nat) = 11) by omega, show ¬((29 : Nat) = 12) by omega,
      show ¬((29 : Nat) = 13) by omega, show ¬((29 : Nat) = 14) by omega, show ¬((29 : Nat) = 15) by omega,
      show ¬((29 : Nat) = 16) by omega, show ¬((29 : Nat) = 17) by omega, show ¬((29 : Nat) = 18) by omega,
      show ¬((29 : Nat) = 19) by omega, show ¬((29 : Nat) = 20) by omega, show ¬((29 : Nat) = 21) by omega,
      show ¬((29 : Nat) = 22) by omega, show ¬((29 : Nat) = 23) by omega, show ¬((29 : Nat) = 24) by omega,
      show ¬((29 : Nat) = 25) by omega, show ¬((29 : Nat) = 26) by omega, show ¬((29 : Nat) = 27) by omega,
      show ¬((29 : Nat) = 28) by omega,
    ↓reduceIte]

theorem priv_instr_at24 : (elaborateText p_priv).instr 30 = some (.const 4 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((30 : Nat) = 10) by omega, show ¬((30 : Nat) = 11) by omega, show ¬((30 : Nat) = 12) by omega,
      show ¬((30 : Nat) = 13) by omega, show ¬((30 : Nat) = 14) by omega, show ¬((30 : Nat) = 15) by omega,
      show ¬((30 : Nat) = 16) by omega, show ¬((30 : Nat) = 17) by omega, show ¬((30 : Nat) = 18) by omega,
      show ¬((30 : Nat) = 19) by omega, show ¬((30 : Nat) = 20) by omega, show ¬((30 : Nat) = 21) by omega,
      show ¬((30 : Nat) = 22) by omega, show ¬((30 : Nat) = 23) by omega, show ¬((30 : Nat) = 24) by omega,
      show ¬((30 : Nat) = 25) by omega, show ¬((30 : Nat) = 26) by omega, show ¬((30 : Nat) = 27) by omega,
      show ¬((30 : Nat) = 28) by omega, show ¬((30 : Nat) = 29) by omega,
    ↓reduceIte]

theorem priv_instr_at25 : (elaborateText p_priv).instr 31 = some (.const 7 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((31 : Nat) = 10) by omega, show ¬((31 : Nat) = 11) by omega, show ¬((31 : Nat) = 12) by omega,
      show ¬((31 : Nat) = 13) by omega, show ¬((31 : Nat) = 14) by omega, show ¬((31 : Nat) = 15) by omega,
      show ¬((31 : Nat) = 16) by omega, show ¬((31 : Nat) = 17) by omega, show ¬((31 : Nat) = 18) by omega,
      show ¬((31 : Nat) = 19) by omega, show ¬((31 : Nat) = 20) by omega, show ¬((31 : Nat) = 21) by omega,
      show ¬((31 : Nat) = 22) by omega, show ¬((31 : Nat) = 23) by omega, show ¬((31 : Nat) = 24) by omega,
      show ¬((31 : Nat) = 25) by omega, show ¬((31 : Nat) = 26) by omega, show ¬((31 : Nat) = 27) by omega,
      show ¬((31 : Nat) = 28) by omega, show ¬((31 : Nat) = 29) by omega, show ¬((31 : Nat) = 30) by omega,
    ↓reduceIte]

theorem priv_instr_at26 : (elaborateText p_priv).instr 32 = some (.const 8 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((32 : Nat) = 10) by omega, show ¬((32 : Nat) = 11) by omega, show ¬((32 : Nat) = 12) by omega,
      show ¬((32 : Nat) = 13) by omega, show ¬((32 : Nat) = 14) by omega, show ¬((32 : Nat) = 15) by omega,
      show ¬((32 : Nat) = 16) by omega, show ¬((32 : Nat) = 17) by omega, show ¬((32 : Nat) = 18) by omega,
      show ¬((32 : Nat) = 19) by omega, show ¬((32 : Nat) = 20) by omega, show ¬((32 : Nat) = 21) by omega,
      show ¬((32 : Nat) = 22) by omega, show ¬((32 : Nat) = 23) by omega, show ¬((32 : Nat) = 24) by omega,
      show ¬((32 : Nat) = 25) by omega, show ¬((32 : Nat) = 26) by omega, show ¬((32 : Nat) = 27) by omega,
      show ¬((32 : Nat) = 28) by omega, show ¬((32 : Nat) = 29) by omega, show ¬((32 : Nat) = 30) by omega,
      show ¬((32 : Nat) = 31) by omega,
    ↓reduceIte]

theorem priv_instr_at27 : (elaborateText p_priv).instr 33 = some (.const 9 0) := by
  rw [priv_instr_elab]
  simp only [show ¬((33 : Nat) = 10) by omega, show ¬((33 : Nat) = 11) by omega, show ¬((33 : Nat) = 12) by omega,
      show ¬((33 : Nat) = 13) by omega, show ¬((33 : Nat) = 14) by omega, show ¬((33 : Nat) = 15) by omega,
      show ¬((33 : Nat) = 16) by omega, show ¬((33 : Nat) = 17) by omega, show ¬((33 : Nat) = 18) by omega,
      show ¬((33 : Nat) = 19) by omega, show ¬((33 : Nat) = 20) by omega, show ¬((33 : Nat) = 21) by omega,
      show ¬((33 : Nat) = 22) by omega, show ¬((33 : Nat) = 23) by omega, show ¬((33 : Nat) = 24) by omega,
      show ¬((33 : Nat) = 25) by omega, show ¬((33 : Nat) = 26) by omega, show ¬((33 : Nat) = 27) by omega,
      show ¬((33 : Nat) = 28) by omega, show ¬((33 : Nat) = 29) by omega, show ¬((33 : Nat) = 30) by omega,
      show ¬((33 : Nat) = 31) by omega, show ¬((33 : Nat) = 32) by omega,
    ↓reduceIte]

theorem priv_instr_at28 : (elaborateText p_priv).instr 34 = some (.send 0 6 0 0 false none) := by
  rw [priv_instr_elab]
  simp only [show ¬((34 : Nat) = 10) by omega, show ¬((34 : Nat) = 11) by omega, show ¬((34 : Nat) = 12) by omega,
      show ¬((34 : Nat) = 13) by omega, show ¬((34 : Nat) = 14) by omega, show ¬((34 : Nat) = 15) by omega,
      show ¬((34 : Nat) = 16) by omega, show ¬((34 : Nat) = 17) by omega, show ¬((34 : Nat) = 18) by omega,
      show ¬((34 : Nat) = 19) by omega, show ¬((34 : Nat) = 20) by omega, show ¬((34 : Nat) = 21) by omega,
      show ¬((34 : Nat) = 22) by omega, show ¬((34 : Nat) = 23) by omega, show ¬((34 : Nat) = 24) by omega,
      show ¬((34 : Nat) = 25) by omega, show ¬((34 : Nat) = 26) by omega, show ¬((34 : Nat) = 27) by omega,
      show ¬((34 : Nat) = 28) by omega, show ¬((34 : Nat) = 29) by omega, show ¬((34 : Nat) = 30) by omega,
      show ¬((34 : Nat) = 31) by omega, show ¬((34 : Nat) = 32) by omega, show ¬((34 : Nat) = 33) by omega,
    ↓reduceIte]

theorem priv_instr_at29 : (elaborateText p_priv).instr 35 = some (.stop) := by
  rw [priv_instr_elab]
  simp only [show ¬((35 : Nat) = 10) by omega, show ¬((35 : Nat) = 11) by omega, show ¬((35 : Nat) = 12) by omega,
      show ¬((35 : Nat) = 13) by omega, show ¬((35 : Nat) = 14) by omega, show ¬((35 : Nat) = 15) by omega,
      show ¬((35 : Nat) = 16) by omega, show ¬((35 : Nat) = 17) by omega, show ¬((35 : Nat) = 18) by omega,
      show ¬((35 : Nat) = 19) by omega, show ¬((35 : Nat) = 20) by omega, show ¬((35 : Nat) = 21) by omega,
      show ¬((35 : Nat) = 22) by omega, show ¬((35 : Nat) = 23) by omega, show ¬((35 : Nat) = 24) by omega,
      show ¬((35 : Nat) = 25) by omega, show ¬((35 : Nat) = 26) by omega, show ¬((35 : Nat) = 27) by omega,
      show ¬((35 : Nat) = 28) by omega, show ¬((35 : Nat) = 29) by omega, show ¬((35 : Nat) = 30) by omega,
      show ¬((35 : Nat) = 31) by omega, show ¬((35 : Nat) = 32) by omega, show ¬((35 : Nat) = 33) by omega,
      show ¬((35 : Nat) = 34) by omega,
    ↓reduceIte]


end Gabbro.Core.Goal.M1
