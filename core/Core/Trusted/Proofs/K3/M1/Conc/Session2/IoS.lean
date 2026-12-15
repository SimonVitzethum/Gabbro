module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.TracesS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The io actions of the ping-pong traces on S (assignment K3-W5): the two
  calls of each program (channel/question/payload `0`), the sends and
  receives at their steps, and that no other step sends or receives.
-/

/-- The io output of the first `p_sessC` call: channel `0`, question `0`,
    payload `0`. -/
theorem sessC_io_output5 {M : CodeModel} :
    (M.simage p_sessC).io.output (cT5.reg .rax) cT5.args = some (0, 0, 0) := by
  simp only [CodeModel.simage, pSessC_scontract, cT5_facts.2.2.2.2.1,
    cT5_facts.2.2.2.2.2.2.2.2.2]
  rfl

/-- At the first `p_sessC` call (number `1`) there is no io input. -/
theorem sessC_io_input5_none {M : CodeModel} :
    (M.simage p_sessC).io.input (cT5.reg .rax) cT5.args = none := by
  simp only [CodeModel.simage, pSessC_scontract, cT5_facts.2.2.2.2.1]
  rfl

/-- At the `p_sessC` loop call (number `0`) there is no io output. -/
theorem sessC_io_output10_none {M : CodeModel} {hw : S.SHw} :
    (M.simage p_sessC).io.output ((cT8w hw).reg .rax) (cT8w hw).args = none := by
  simp only [CodeModel.simage, pSessC_scontract, (cT8w_facts hw).2.2.2.2.1]
  rfl

/-- The io input of the `p_sessC` loop call: question `0`. -/
theorem sessC_io_input10 {M : CodeModel} {hw : S.SHw} :
    (M.simage p_sessC).io.input ((cT8w hw).reg .rax) (cT8w hw).args = some 0 := by
  simp only [CodeModel.simage, pSessC_scontract, (cT8w_facts hw).2.2.2.2.1,
    (cT8w_facts hw).2.2.2.2.2.2]
  rfl

/-- The io input of the `p_sessB` call: question `0`. -/
theorem sessB_io_input2 {M : CodeModel} :
    (M.simage p_sessB).io.input (bT2w.reg .rax) bT2w.args = some 0 := by
  simp only [CodeModel.simage, Session.pSessB_scontract, bT2w_facts.2.2.2.2.1,
    bT2w_facts.2.2.2.2.2.2]
  rfl

/-- At the `p_sessB` input call (number `0`) there is no io output. -/
theorem sessB_io_output2_none {M : CodeModel} :
    (M.simage p_sessB).io.output (bT2w.reg .rax) bT2w.args = none := by
  simp only [CodeModel.simage, Session.pSessB_scontract, bT2w_facts.2.2.2.2.1]
  rfl

/-- The io output of the `p_sessB` call: channel `0`, question `0`, payload
    `0`. -/
theorem sessB_io_output11 {M : CodeModel} {hw : S.SHw} :
    (M.simage p_sessB).io.output ((bT9 hw).reg .rax) (bT9 hw).args = some (0, 0, 0) := by
  simp only [CodeModel.simage, Session.pSessB_scontract, (bT9_facts hw).2.2.2.2.1,
    (bT9_facts hw).2.2.2.2.2.2.2.2.2]
  rfl

/-- At the `p_sessB` output call (number `1`) there is no io input. -/
theorem sessB_io_input11_none {M : CodeModel} {hw : S.SHw} :
    (M.simage p_sessB).io.input ((bT9 hw).reg .rax) (bT9 hw).args = none := by
  simp only [CodeModel.simage, Session.pSessB_scontract, (bT9_facts hw).2.2.2.2.1]
  rfl

/-- `p_sessC` sends `0` on channel `0` at step `5` of its trace. -/
theorem sendsOn_c5 {M : CodeModel} {hw : S.SHw} :
    S.SendsOn (M.simage p_sessC) (cTrace hw) 5 0 0 :=
  ⟨0, 0, cS5, (cT5.reg .rax), cT5.args, 0, [],
   by simp only [cTrace, List.getElem?_cons_zero, List.getElem?_cons_succ],
   sessC_io_output5⟩

/-- `p_sessB` receives `0` as question `0` at step `4` of its trace. -/
theorem recvsOn_b4 {M : CodeModel} {hw : S.SHw} :
    S.RecvsOn (M.simage p_sessB) (bTrace hw) 4 0 0 :=
  ⟨0, _, bS3o, (bT2w.reg .rax), bT2w.args, 0, [],
   by simp only [bTrace, List.getElem?_cons_zero, List.getElem?_cons_succ],
   rfl, sessB_io_input2, rfl⟩

/-- `p_sessB` sends `0` on channel `0` at step `11` of its trace. -/
theorem sendsOn_b11 {M : CodeModel} {hw : S.SHw} :
    S.SendsOn (M.simage p_sessB) (bTrace hw) 11 0 0 :=
  ⟨0, 0, bS10 hw, ((bT9 hw).reg .rax), (bT9 hw).args, 0, [],
   by simp only [bTrace, List.getElem?_cons_zero, List.getElem?_cons_succ],
   sessB_io_output11⟩

/-- `p_sessC` receives `0` as question `0` at step `10` of its trace. -/
theorem recvsOn_c10 {M : CodeModel} {hw : S.SHw} :
    S.RecvsOn (M.simage p_sessC) (cTrace hw) 10 0 0 :=
  ⟨0, _, cS10 hw, ((cT8w hw).reg .rax), (cT8w hw).args, 0, [],
   by simp only [cTrace, List.getElem?_cons_zero, List.getElem?_cons_succ],
   rfl, sessC_io_input10, rfl⟩

/-- The only send of the `p_sessC` trace is at step `5`, channel `0`, value
    `0`. -/
theorem sendsOn_c {M : CodeModel} {hw : S.SHw} {i ch v : Nat}
    (h : S.SendsOn (M.simage p_sessC) (cTrace hw) i ch v) :
    i = 5 ∧ ch = 0 ∧ v = 0 := by
  obtain ⟨k, q, s, n, args, r, ps, hi, ho⟩ := h
  have hlt : i < 12 := by
    by_contra hc
    have hnone : (cTrace hw)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (cTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases i <;> simp only [cTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hi <;>
    obtain ⟨-, hev⟩ := hi <;> try cases hev
  · rw [sessC_io_output5] at ho
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, -, rfl⟩ := ho
    exact ⟨rfl, rfl, rfl⟩
  · rw [sessC_io_output10_none] at ho
    cases ho

/-- The only send of the `p_sessB` trace is at step `11`, channel `0`, value
    `0`. -/
theorem sendsOn_b {M : CodeModel} {hw : S.SHw} {i ch v : Nat}
    (h : S.SendsOn (M.simage p_sessB) (bTrace hw) i ch v) :
    i = 11 ∧ ch = 0 ∧ v = 0 := by
  obtain ⟨k, q, s, n, args, r, ps, hi, ho⟩ := h
  have hlt : i < 12 := by
    by_contra hc
    have hnone : (bTrace hw)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (bTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases i <;> simp only [bTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hi <;>
    obtain ⟨-, hev⟩ := hi <;> try cases hev
  · rw [sessB_io_output2_none] at ho
    cases ho
  · rw [sessB_io_output11] at ho
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, -, rfl⟩ := ho
    exact ⟨rfl, rfl, rfl⟩

/-- The only receive of the `p_sessC` trace is at step `10`, question `0`,
    value `0`. -/
theorem recvsOn_c {M : CodeModel} {hw : S.SHw} {j ch v : Nat}
    (h : S.RecvsOn (M.simage p_sessC) (cTrace hw) j ch v) :
    j = 10 ∧ ch = 0 ∧ v = 0 := by
  obtain ⟨k, l, s, n, args, r, ps, hi, hv, hin, -⟩ := h
  have hlt : j < 12 := by
    by_contra hc
    have hnone : (cTrace hw)[j]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (cTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases j <;> simp only [cTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hi <;>
    obtain ⟨-, hev⟩ := hi <;> try cases hev
  · rw [sessC_io_input5_none] at hin
    cases hin
  · rw [sessC_io_input10] at hin
    simp only [Option.some.injEq] at hin
    obtain rfl := hin
    exact ⟨rfl, rfl, hv⟩

/-- The only receive of the `p_sessB` trace is at step `4`, question `0`,
    value `0`. -/
theorem recvsOn_b {M : CodeModel} {hw : S.SHw} {j ch v : Nat}
    (h : S.RecvsOn (M.simage p_sessB) (bTrace hw) j ch v) :
    j = 4 ∧ ch = 0 ∧ v = 0 := by
  obtain ⟨k, l, s, n, args, r, ps, hi, hv, hin, -⟩ := h
  have hlt : j < 12 := by
    by_contra hc
    have hnone : (bTrace hw)[j]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (bTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases j <;> simp only [bTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hi <;>
    obtain ⟨-, hev⟩ := hi <;> try cases hev
  · rw [sessB_io_input2] at hin
    simp only [Option.some.injEq] at hin
    obtain rfl := hin
    exact ⟨rfl, rfl, hv⟩
  · rw [sessB_io_input11_none] at hin
    cases hin

end Gabbro.Core.Goal.M1.Session2
