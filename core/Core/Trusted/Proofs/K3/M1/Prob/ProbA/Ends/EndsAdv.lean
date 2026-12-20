module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Ends.EndsNV

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The target adversary at `p_ends` for NV:353: the schedule adversary that
  acts everywhere, except that at the take right after the ask, while no
  answer to question `0` has arrived yet, it lets one answer arrive. The
  drawn payload (from the weights `[1, 1]`) then decides the branch.
-/

/-- The template answer to question `0` the target adversary lets arrive:
    the payload is the draw. -/
def endsMsg (p : Nat) : Msg := ⟨0, 0, p⟩

/-- Responses are due exactly at the take after the ask, while no answer to
    question `0` is newest yet. -/
def recvAtEnds (u : CSys) : Option Msg :=
  if (u.ctl 0).pc = pEndsD.length + 1 ∧ newestReceived u.ref 0 0 = none then some (endsMsg 0) else none

/-- The target adversary at `p_ends` under hardware `hw`. -/
noncomputable def endsAdv (hw : Hw) (u0 : CSys) : Adversary :=
  schedAdv (elaborateText p_ends) hw u0 0 recvAtEnds

/-- At an invariant state of `p_ends` the address holds an instruction. -/
theorem ends_instr_exists_of_invEnds {u : CSys} (hu : InvEnds u) :
    ∃ i, (elaborateText p_ends).instr (u.ctl 0).pc = some i := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩
  · exact ⟨.ask 0, by rw [hpc, ends_instr_elab]; rfl⟩
  · exact ⟨.take 1 0, by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte]⟩
  · exact ⟨.msgPayload 2 1, by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega,
        ↓reduceIte]⟩
  · exact ⟨.branch 2 (pEndsD.length + 5), by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte]⟩
  · exact ⟨.stop, by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte]⟩
  · exact ⟨.take 1 0, by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte]⟩
  · exact ⟨.send 0 0 0 0 false none, by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega,
          show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega, ↓reduceIte]⟩
  · exact ⟨.jump (pEndsD.length + 5), by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte]⟩
  · exact ⟨.stop, by
      rw [hpc, ends_instr_elab]
      simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte]⟩

/-- Context `0` has not ended at the take after the ask in an invariant
    state of `p_ends`. -/
theorem ends_ended_false_of_pc3 {u : CSys} (hu : InvEnds u) (hpc : (u.ctl 0).pc = pEndsD.length + 1) :
    u.ref.ended 0 = false := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc0, -, -, hend0, -⟩ | ⟨hpc0, -, -, hend0, -⟩ | ⟨hpc0, -, -, -, -⟩ |
    ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ |
    ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact hend0
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)
  · exact absurd (hpc0.symm.trans hpc) (by omega)

/-- Context `0` has not ended in the long loop of `p_ends`. -/
theorem ends_ended_false_of_pc789 {u : CSys} (hu : InvEnds u)
    (hpc : (u.ctl 0).pc = pEndsD.length + 5 ∨ (u.ctl 0).pc = pEndsD.length + 6 ∨ (u.ctl 0).pc = pEndsD.length + 7) :
    u.ref.ended 0 = false := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ |
    ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, -, -⟩ | ⟨hpc0, -, -, hend0, -⟩ |
    ⟨hpc0, -, -, hend0, -⟩ | ⟨hpc0, -, -, hend0, -⟩ | ⟨hpc0, -, -, -, -⟩
  · rcases hpc with h1 | h1 | h1 <;> exact absurd (hpc0.symm.trans h1) (by omega)
  · rcases hpc with h1 | h1 | h1 <;> exact absurd (hpc0.symm.trans h1) (by omega)
  · rcases hpc with h1 | h1 | h1 <;> exact absurd (hpc0.symm.trans h1) (by omega)
  · rcases hpc with h1 | h1 | h1 <;> exact absurd (hpc0.symm.trans h1) (by omega)
  · rcases hpc with h1 | h1 | h1 <;> exact absurd (hpc0.symm.trans h1) (by omega)
  · exact hend0
  · exact hend0
  · exact hend0
  · rcases hpc with h1 | h1 | h1 <;> exact absurd (hpc0.symm.trans h1) (by omega)

/-- A due response at `p_ends` is the template answer at the take. -/
theorem recvAtEnds_eq_some {u : CSys} {m : Msg} (h : recvAtEnds u = some m) :
    (u.ctl 0).pc = pEndsD.length + 1 ∧ newestReceived u.ref 0 0 = none ∧ m = endsMsg 0 := by
  by_cases hcond : (u.ctl 0).pc = pEndsD.length + 1 ∧ newestReceived u.ref 0 0 = none
  · have h2 : recvAtEnds u = some (endsMsg 0) := by
      show (if (u.ctl 0).pc = pEndsD.length + 1 ∧ newestReceived u.ref 0 0 = none
        then some (endsMsg 0) else none) = some (endsMsg 0)
      rw [if_pos hcond]
    rw [h2] at h
    exact ⟨hcond.1, hcond.2, (Option.some.inj h).symm⟩
  · have h2 : recvAtEnds u = none := by
      show (if (u.ctl 0).pc = pEndsD.length + 1 ∧ newestReceived u.ref 0 0 = none
        then some (endsMsg 0) else none) = none
      rw [if_neg hcond]
    rw [h2] at h
    cases h

/-- No response is due away from the take after the ask. -/
theorem recvAtEnds_none_of_pc_ne {u : CSys} (hpc : (u.ctl 0).pc ≠ pEndsD.length + 1) :
    recvAtEnds u = none := by
  show (if (u.ctl 0).pc = pEndsD.length + 1 ∧ newestReceived u.ref 0 0 = none
    then some (endsMsg 0) else none) = none
  rw [if_neg (fun h => hpc h.1)]

/-- No response is due once an answer is newest. -/
theorem recvAtEnds_none_of_newest_some {u : CSys} {m : Msg}
    (hnew : newestReceived u.ref 0 0 = some m) : recvAtEnds u = none := by
  show (if (u.ctl 0).pc = pEndsD.length + 1 ∧ newestReceived u.ref 0 0 = none
    then some (endsMsg 0) else none) = none
  rw [if_neg (fun h => by rw [hnew] at h; cases h.2)]

/-- A response is due at the take after the ask while nothing is newest. -/
theorem recvAtEnds_some_of {u : CSys} (hpc : (u.ctl 0).pc = pEndsD.length + 1)
    (hnew : newestReceived u.ref 0 0 = none) : recvAtEnds u = some (endsMsg 0) := by
  show (if (u.ctl 0).pc = pEndsD.length + 1 ∧ newestReceived u.ref 0 0 = none
    then some (endsMsg 0) else none) = some (endsMsg 0)
  rw [if_pos ⟨hpc, hnew⟩]

/-- The start context of `p_ends` stands at the ask. -/
theorem ends_pc_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((M.init p_ends).ctl 0).pc = pEndsD.length := by
  have h1 : (M.init p_ends).ctl 0 = Ctl.init (elaborateText p_ends) 0 := by
    simp only [CodeModel.init, ends_code_eq hE, codeInit]
  rw [h1]
  show (Ctl.init (elaborateText p_ends) 0).pc = pEndsD.length
  simp only [Ctl.init, ends_entry_elab]

/-- No answer arrived in the start state of `p_ends`. -/
theorem ends_newest_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    newestReceived (M.init p_ends).ref 0 0 = none := by
  have hinit : M.init p_ends =
      codeInit (elaborateText p_ends) (fun _ => 0) none := by
    simp only [CodeModel.init, CodeModel.initDom, ends_code_eq hE, pEnds_text.2.2.2.2]
    have hdom : domainsOfText p_ends = fun _ => 0 := by
      funext c
      simp only [p_ends, domainsOfText_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
      simp only [pEndsD]
      rfl
    rw [hdom]
  rw [hinit]
  simp only [codeInit, newestReceived, State.empty, List.filter_nil, List.getLast?_nil,
    Option.map_none]

/-- The draw of the template receive at `p_ends`: the fair coin of question
    `0`. -/
theorem ends_randomDraw_recvTemplate {u : CSys} :
    randomDraw (Decl.ofText p_ends) (recvChoice u 0 (endsMsg 0)).1 =
      some (0, endsMsg 0, [1, 1]) := by
  have hr : (Decl.ofText p_ends).random (endsMsg 0).qid = [1, 1] := pEnds_decl.2
  rw [randomDraw_recvChoice, hr]
  simp only [show ¬((1 : Nat) :: [1] = []) from List.cons_ne_nil _ _, ↓reduceIte]

/-- The filled due receive at `p_ends` is a step of machine A; it keeps the
    invariant, makes the drawn answer newest, and does not move control. -/
theorem ends_recv_facts {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvEnds u) (hst : u.ref.started 0 = true)
    {m : Msg} (hm : recvAtEnds u = some m) {d : Nat}
    (hd : Drawable ((randomDraw (Decl.ofText p_ends) (recvChoice u 0 m).1).map
      (fun r => r.2.2)) d) :
    CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u
        (withDraw (Decl.ofText p_ends) u (recvChoice u 0 m) d).1
        (withDraw (Decl.ofText p_ends) u (recvChoice u 0 m) d).2 ∧
      InvEnds (withDraw (Decl.ofText p_ends) u (recvChoice u 0 m) d).2 ∧
      newestReceived (withDraw (Decl.ofText p_ends) u (recvChoice u 0 m) d).2.ref 0 0 =
        some (endsMsg d) ∧
      ((withDraw (Decl.ofText p_ends) u (recvChoice u 0 m) d).2.ctl 0).pc =
        (u.ctl 0).pc := by
  obtain ⟨hpc, -, rfl⟩ := recvAtEnds_eq_some hm
  have hr : (Decl.ofText p_ends).random (endsMsg 0).qid = [1, 1] := pEnds_decl.2
  have hrne : (Decl.ofText p_ends).random (endsMsg 0).qid ≠ [] := by
    rw [hr]; exact List.cons_ne_nil _ _
  have hd2 : d < 2 := by
    have hmap : ((randomDraw (Decl.ofText p_ends) (recvChoice u 0 (endsMsg 0)).1).map
        (fun r => r.2.2)) = some [1, 1] := by
      rw [ends_randomDraw_recvTemplate]; rfl
    exact (hd [1, 1] hmap).1
  have hwd : withDraw (Decl.ofText p_ends) u (recvChoice u 0 (endsMsg 0)) d =
      recvChoice u 0 (endsMsg d) :=
    withDraw_recvChoice (Decl.ofText p_ends) u 0 (endsMsg 0) d hrne
  have hlab : (endsMsg d).label = (Decl.ofText p_ends).qlabel (endsMsg d).qid := by
    rw [ends_decl_qlabel]; rfl
  have hpay : (endsMsg d).payload < 2 ^ 64 := by
    have hp : (endsMsg d).payload = d := rfl
    rw [hp]
    have hle : 2 ≤ 2 ^ 64 := Nat.le_self_pow (by omega) 2
    omega
  have hstepOr := recvChoice_cstep (code := elaborateText p_ends)
    (decl := Decl.ofText p_ends) (hw := hw)
    (m := endsMsg d) hst hlab hpay
  rcases hstepOr with hstep | hwait
  · have hclass := ends_class hf hc hu hstep
    have heq : (recvChoice u 0 (endsMsg d)).1 =
        some (.env (.recv 0 (endsMsg d))) := rfl
    have hrecvClause := hclass.2.2.1 (endsMsg d) heq
    have hnew : newestReceived (recvChoice u 0 (endsMsg d)).2.ref 0 0 =
        some (endsMsg d) := hrecvClause.2.2.1 rfl
    have hpcEq : ((recvChoice u 0 (endsMsg d)).2.ctl 0).pc = (u.ctl 0).pc := by
      rw [hrecvClause.1]
    rw [hwd]
    exact ⟨hstep, hclass.1, hnew, hpcEq⟩
  · have hne : (recvChoice u 0 (endsMsg d)).1 ≠ none := by
      show (some (CEv.env (Step.recv 0 (endsMsg d))) : Option CEv) ≠ none
      exact Option.some_ne_none _
    exact absurd hwait.1 hne

/-- The acting steps of the schedule adversary at `p_ends` are steps of
    machine A. -/
theorem endsAdv_act_facts {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvEnds u) (hend : u.ref.ended 0 = false)
    (hr : recvAtEnds u = none) :
    CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u
        (actChoice (elaborateText p_ends) hw u 0).1
        (actChoice (elaborateText p_ends) hw u 0).2 ∧
      InvEnds (actChoice (elaborateText p_ends) hw u 0).2 :=
  ends_actChoice_step hf hc hu hend

/-- The target adversary at `p_ends` is valid. -/
theorem endsAdv_valid {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    Adversary.Valid (M.code p_ends) (M.decl p_ends) hw (M.init p_ends)
      (endsAdv hw (M.init p_ends)) := by
  rw [ends_code_eq hE]
  show Adversary.Valid (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends)
    (schedAdv (elaborateText p_ends) hw (M.init p_ends) 0 recvAtEnds)
  apply schedAdv_valid (Inv := InvEnds)
  · exact invEnds_init hE
  · intro u m hm
    obtain ⟨-, -, rfl⟩ := recvAtEnds_eq_some hm
    have hr : (Decl.ofText p_ends).random (endsMsg 0).qid = [1, 1] := pEnds_decl.2
    rw [hr]; exact List.cons_ne_nil _ _
  · intro u hu _ hend _
    exact ends_actChoice_step hf hc hu hend
  · intro u m d hu hst hm hd
    obtain ⟨hstep, hinv, -, -⟩ := ends_recv_facts hf hc hu hst hm hd
    exact ⟨Or.inl hstep, hinv⟩

