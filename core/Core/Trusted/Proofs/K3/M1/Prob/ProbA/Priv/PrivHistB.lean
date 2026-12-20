module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivNV
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivGuaranteesRest
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsSeg
public import Core.Trusted.Proofs.AB.Run.Sim
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHistA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- The address in an invariant state of `p_priv` is at most `29`. -/
theorem priv_pc_le_29 {u : CSys} (hu : InvPriv u) : (u.ctl 0).pc ≤ pPrivD.length + 25 := by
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
theorem priv_reg7_of_pc7 {u : CSys} (hu : InvPriv u) (hpc : (u.ctl 0).pc = pPrivD.length + 3) :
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
theorem priv_reg8_of_pc10 {u : CSys} (hu : InvPriv u) (hpc : (u.ctl 0).pc = pPrivD.length + 6) :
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
theorem priv_reg9_of_pc13 {u : CSys} (hu : InvPriv u) (hpc : (u.ctl 0).pc = pPrivD.length + 9) :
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
    ((M.init p_priv).ctl 0).pc = pPrivD.length := by
  have h1 : (M.init p_priv).ctl 0 = Ctl.init (elaborateText p_priv) 0 := by
    simp only [CodeModel.init, priv_code_eq hE, codeInit]
  rw [h1]
  show (Ctl.init (elaborateText p_priv) 0).pc = pPrivD.length
  simp only [Ctl.init, priv_entry_elab]

/-- The view-receive count over an appended choice. -/
theorem recvEvCount_append (decl : Decl) (c q : Nat) (h : List Choice) (ch : Choice) :
    recvEvCount decl c q (h ++ [ch]) =
      recvEvCount decl c q h + ([viewOf decl ch].filter (recvPred c q)).length := by
  simp only [recvEvCount, List.map_append, List.map_cons, List.map_nil, List.filter_append,
    List.length_append]


/-- The instruction at the first ask of `p_priv`. -/
theorem priv_instr_ask7 : (elaborateText p_priv).instr (pPrivD.length + 3) = some (.ask 7) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 3 = pPrivD.length) by omega, show ¬(pPrivD.length + 3 = pPrivD.length + 1) by omega,
    show ¬(pPrivD.length + 3 = pPrivD.length + 2) by omega, ↓reduceIte]

/-- The instruction at the second ask of `p_priv`. -/
theorem priv_instr_ask8 : (elaborateText p_priv).instr (pPrivD.length + 6) = some (.ask 8) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 6 = pPrivD.length) by omega, show ¬(pPrivD.length + 6 = pPrivD.length + 1) by omega,
    show ¬(pPrivD.length + 6 = pPrivD.length + 2) by omega, show ¬(pPrivD.length + 6 = pPrivD.length + 3) by omega,
    show ¬(pPrivD.length + 6 = pPrivD.length + 4) by omega,
    show ¬(pPrivD.length + 6 = pPrivD.length + 5) by omega, ↓reduceIte]

/-- The instruction at the third ask of `p_priv`. -/
theorem priv_instr_ask9 : (elaborateText p_priv).instr (pPrivD.length + 9) = some (.ask 9) := by
  rw [priv_instr_elab]
  simp only [show ¬(pPrivD.length + 9 = pPrivD.length) by omega, show ¬(pPrivD.length + 9 = pPrivD.length + 1) by omega,
    show ¬(pPrivD.length + 9 = pPrivD.length + 2) by omega, show ¬(pPrivD.length + 9 = pPrivD.length + 3) by omega,
    show ¬(pPrivD.length + 9 = pPrivD.length + 4) by omega, show ¬(pPrivD.length + 9 = pPrivD.length + 5) by omega,
    show ¬(pPrivD.length + 9 = pPrivD.length + 6) by omega, show ¬(pPrivD.length + 9 = pPrivD.length + 7) by omega,
    show ¬(pPrivD.length + 9 = pPrivD.length + 8) by omega, ↓reduceIte]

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
    (hpc : (u.ctl 0).pc ≤ pPrivD.length + 24) : u.ref.ended 0 = false := by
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
    (hpc : pPrivD.length + 2 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pPrivD.length + 22) : (u.ctl 0).reg 8 = 1 := by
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
    (hpc : pPrivD.length + 3 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pPrivD.length + 22) : (u.ctl 0).reg 9 = 2 := by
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
end Gabbro.Core.Goal.M1
