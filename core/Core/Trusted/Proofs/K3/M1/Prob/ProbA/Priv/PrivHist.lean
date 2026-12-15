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
  have hs := (priv_actChoice_step hf hc hu hend).1
  cases hi : (elaborateText p_priv).instr (u.ctl 0).pc with
  | none =>
    simp only [actChoice, hi] at hs
    cases hs
  | some i => exact ⟨i, rfl⟩

/-- The acting choice at an address holding an instruction is an acting step
    of context `0`, with the reference step `execStepOf` gives. -/
theorem priv_actChoice_form {hw : Hw} {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) :
    ∃ r vv d cell w rd, r =
        execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) i ∧
      (actChoice (elaborateText p_priv) hw u 0).1 =
        some (.act 0 r vv d cell w rd) := by
  refine ⟨execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) i,
    visibleTo u.ref (execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) i),
    actDur hw u 0 i, hw.timingCell (u.ref.dom 0),
    hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) i
      (touchOf (u.ctl 0) (execCtlOf u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) i) i),
    i.readsArrival, rfl, ?_⟩
  simp only [actChoice, hi]

/-- The ended flag after the stop acting choice is true. -/
theorem priv_actChoice_ended_stop {hw : Hw} {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) (hstop : i = .stop) :
    (actChoice (elaborateText p_priv) hw u 0).2.ref.ended 0 = true := by
  subst hstop
  have htick : (actChoice (elaborateText p_priv) hw u 0).2.ref.ended 0 =
      (applyOpt u.ref (execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) .stop)).ended 0 := by
    simp only [actChoice, hi]
    exact ended_tick_apply _ _ _ _ _
  rw [htick]
  simp only [execStepOf, applyOpt, Step.apply, upd, ↓reduceIte]

/-- The ended flag after an acting choice at a non-stop instruction is unchanged. -/
theorem priv_actChoice_ended_ne {hw : Hw} {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) (hstop : i ≠ .stop) :
    (actChoice (elaborateText p_priv) hw u 0).2.ref.ended 0 = u.ref.ended 0 := by
  have htick : (actChoice (elaborateText p_priv) hw u 0).2.ref.ended 0 =
      (applyOpt u.ref (execStepOf 0 u.ref ((u.ctl 0).atJoin (elaborateText p_priv)) i)).ended 0 := by
    simp only [actChoice, hi]
    exact ended_tick_apply _ _ _ _ _
  rw [htick]
  cases i <;> simp only [execStepOf, applyOpt, Step.apply, upd, ↓reduceIte] <;>
    try (exact absurd rfl hstop)

/-- An acting choice does not change the received answers. -/
theorem priv_actChoice_received {hw : Hw} {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) :
    (actChoice (elaborateText p_priv) hw u 0).2.ref.received = u.ref.received := by
  cases i <;> simp only [actChoice, hi, execStepOf, applyOpt, Step.apply, State.charge]

/-- The address in an invariant state of `p_priv` is at most `29`. -/
theorem priv_pc_le_29 {u : CSys} (hu : InvPriv u) : (u.ctl 0).pc ≤ 29 := by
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
theorem priv_reg7_of_pc7 {u : CSys} (hu : InvPriv u) (hpc : (u.ctl 0).pc = 7) :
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
theorem priv_reg8_of_pc10 {u : CSys} (hu : InvPriv u) (hpc : (u.ctl 0).pc = 10) :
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
theorem priv_reg9_of_pc13 {u : CSys} (hu : InvPriv u) (hpc : (u.ctl 0).pc = 13) :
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
    ((M.init p_priv).ctl 0).pc = 4 := by
  have h1 : (M.init p_priv).ctl 0 = Ctl.init (elaborateText p_priv) 0 := by
    simp only [CodeModel.init, priv_code_eq hE, codeInit]
  rw [h1]
  show (Ctl.init (elaborateText p_priv) 0).pc = 4
  simp only [Ctl.init, priv_entry_elab]

/-- The view-receive count over an appended choice. -/
theorem recvEvCount_append (decl : Decl) (c q : Nat) (h : List Choice) (ch : Choice) :
    recvEvCount decl c q (h ++ [ch]) =
      recvEvCount decl c q h + ([viewOf decl ch].filter (recvPred c q)).length := by
  simp only [recvEvCount, List.map_append, List.map_cons, List.map_nil, List.filter_append,
    List.length_append]


/-- The instruction at the first ask of `p_priv`. -/
theorem priv_instr_ask7 : (elaborateText p_priv).instr 7 = some (.ask 7) := by
  rw [priv_instr_elab]
  simp only [show ¬((7 : Nat) = 4) by omega, show ¬((7 : Nat) = 5) by omega,
    show ¬((7 : Nat) = 6) by omega, ↓reduceIte]

/-- The instruction at the second ask of `p_priv`. -/
theorem priv_instr_ask8 : (elaborateText p_priv).instr 10 = some (.ask 8) := by
  rw [priv_instr_elab]
  simp only [show ¬((10 : Nat) = 4) by omega, show ¬((10 : Nat) = 5) by omega,
    show ¬((10 : Nat) = 6) by omega, show ¬((10 : Nat) = 7) by omega,
    show ¬((10 : Nat) = 8) by omega, show ¬((10 : Nat) = 9) by omega, ↓reduceIte]

/-- The instruction at the third ask of `p_priv`. -/
theorem priv_instr_ask9 : (elaborateText p_priv).instr 13 = some (.ask 9) := by
  rw [priv_instr_elab]
  simp only [show ¬((13 : Nat) = 4) by omega, show ¬((13 : Nat) = 5) by omega,
    show ¬((13 : Nat) = 6) by omega, show ¬((13 : Nat) = 7) by omega,
    show ¬((13 : Nat) = 8) by omega, show ¬((13 : Nat) = 9) by omega,
    show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega,
    show ¬((13 : Nat) = 12) by omega, ↓reduceIte]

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
        ((Instr.ask r).readsArrival)) := by
    simp only [actChoice, hi, execStepOf]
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

end Gabbro.Core.Goal.M1
