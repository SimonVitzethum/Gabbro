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
  refine Gabbro.Core.AB.apply_ended_noend s (.tick c d rd) x ?_ ?_ ?_ (fun snap heq => by cases heq)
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

end Gabbro.Core.Goal.M1
