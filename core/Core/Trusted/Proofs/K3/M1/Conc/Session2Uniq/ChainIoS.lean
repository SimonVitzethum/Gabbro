module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.ChainPrefS
public import Core.Trusted.Proofs.K3.M1.Conc.Session2.IoS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Sends and receives of the infinite prefix traces on S (assignment K3-W5
  r4, NV:161): the calls of `p_sessC`/`p_sessB` in their loop rounds, their
  io actions, and the classification of sends and receives in any prefix.
-/

/-- The output call of a `p_sessC` loop round outputs `0` on channel `0`. -/
theorem sessC_io_output11 {M : CodeModel} {hw : S.SHw} {t0 : S.Thread}
    (h0 : CLoopThreadInv t0) :
    (M.simage p_sessC).io.output ((cSegThreadAt hw t0 11).reg .rax)
      (cSegThreadAt hw t0 11).args = some (0, 0, 0) := by
  have h11 := cSegThreadAt_regs (hw := hw) h0 11 (by omega)
  have hrax : (cSegThreadAt hw t0 11).reg .rax = 1 := by
    simpa only [↓reduceIte] using h11.1
  simp only [CodeModel.simage, pSessC_scontract, hrax, S.Thread.args, h11.2.1,
    h11.2.2.1, h11.2.2.2.1]
  rfl

/-- The input call of a `p_sessC` loop round has no io output. -/
theorem sessC_io_output4_none {M : CodeModel} {hw : S.SHw} {t0 : S.Thread}
    (h0 : CLoopThreadInv t0) :
    (M.simage p_sessC).io.output ((cSegThreadAt hw t0 4).reg .rax)
      (cSegThreadAt hw t0 4).args = none := by
  have h4 := cSegThreadAt_regs (hw := hw) h0 4 (by omega)
  have hrax : (cSegThreadAt hw t0 4).reg .rax = 0 := by
    have h := h4.1
    rw [if_neg (by omega)] at h
    exact h
  simp only [CodeModel.simage, pSessC_scontract, hrax]
  rfl

/-- The input call of a `p_sessC` loop round inputs question `0`. -/
theorem sessC_io_input4 {M : CodeModel} {hw : S.SHw} {t0 : S.Thread}
    (h0 : CLoopThreadInv t0) :
    (M.simage p_sessC).io.input ((cSegThreadAt hw t0 4).reg .rax)
      (cSegThreadAt hw t0 4).args = some 0 := by
  have h4 := cSegThreadAt_regs (hw := hw) h0 4 (by omega)
  have hrax : (cSegThreadAt hw t0 4).reg .rax = 0 := by
    have h := h4.1
    rw [if_neg (by omega)] at h
    exact h
  simp only [CodeModel.simage, pSessC_scontract, hrax, S.Thread.args, h4.2.1]
  rfl

/-- The output call of a `p_sessC` loop round has no io input. -/
theorem sessC_io_input11_none {M : CodeModel} {hw : S.SHw} {t0 : S.Thread}
    (h0 : CLoopThreadInv t0) :
    (M.simage p_sessC).io.input ((cSegThreadAt hw t0 11).reg .rax)
      (cSegThreadAt hw t0 11).args = none := by
  have h11 := cSegThreadAt_regs (hw := hw) h0 11 (by omega)
  have hrax : (cSegThreadAt hw t0 11).reg .rax = 1 := by
    simpa only [↓reduceIte] using h11.1
  simp only [CodeModel.simage, pSessC_scontract, hrax]
  rfl

/-- The output call of a `p_sessB` loop round outputs `0` on channel `0`. -/
theorem sessB_io_output11' {M : CodeModel} {hw : S.SHw} {t0 : S.Thread}
    (h0 : BLoopThreadInv t0) :
    (M.simage p_sessB).io.output ((bSegThreadAt hw t0 11).reg .rax)
      (bSegThreadAt hw t0 11).args = some (0, 0, 0) := by
  have h11 := bSegThreadAt_regs (hw := hw) h0 11 (by omega)
  have hrax : (bSegThreadAt hw t0 11).reg .rax = 1 := by
    simpa only [↓reduceIte] using h11.1
  simp only [CodeModel.simage, Session.pSessB_scontract, hrax, S.Thread.args, h11.2.1,
    h11.2.2.1, h11.2.2.2.1]
  rfl

/-- The input call of a `p_sessB` loop round has no io output. -/
theorem sessB_io_output4_none {M : CodeModel} {hw : S.SHw} {t0 : S.Thread}
    (h0 : BLoopThreadInv t0) :
    (M.simage p_sessB).io.output ((bSegThreadAt hw t0 4).reg .rax)
      (bSegThreadAt hw t0 4).args = none := by
  have h4 := bSegThreadAt_regs (hw := hw) h0 4 (by omega)
  have hrax : (bSegThreadAt hw t0 4).reg .rax = 0 := by
    have h := h4.1
    rw [if_neg (by omega)] at h
    exact h
  simp only [CodeModel.simage, Session.pSessB_scontract, hrax]
  rfl

/-- The input call of a `p_sessB` loop round inputs question `0`. -/
theorem sessB_io_input4 {M : CodeModel} {hw : S.SHw} {t0 : S.Thread}
    (h0 : BLoopThreadInv t0) :
    (M.simage p_sessB).io.input ((bSegThreadAt hw t0 4).reg .rax)
      (bSegThreadAt hw t0 4).args = some 0 := by
  have h4 := bSegThreadAt_regs (hw := hw) h0 4 (by omega)
  have hrax : (bSegThreadAt hw t0 4).reg .rax = 0 := by
    have h := h4.1
    rw [if_neg (by omega)] at h
    exact h
  simp only [CodeModel.simage, Session.pSessB_scontract, hrax, S.Thread.args, h4.2.1]
  rfl

/-- The output call of a `p_sessB` loop round has no io input. -/
theorem sessB_io_input11_none' {M : CodeModel} {hw : S.SHw} {t0 : S.Thread}
    (h0 : BLoopThreadInv t0) :
    (M.simage p_sessB).io.input ((bSegThreadAt hw t0 11).reg .rax)
      (bSegThreadAt hw t0 11).args = none := by
  have h11 := bSegThreadAt_regs (hw := hw) h0 11 (by omega)
  have hrax : (bSegThreadAt hw t0 11).reg .rax = 1 := by
    simpa only [↓reduceIte] using h11.1
  simp only [CodeModel.simage, Session.pSessB_scontract, hrax]
  rfl

/-- The call steps of `p_sessC`'s infinite trace: the initial output call and
    the loop input and output calls. -/
theorem cEvAt_call_cases {hw : S.SHw} {i k n : Nat} {args : List Nat} {r : Nat}
    {ps : List S.Pending} (h : cEvAt hw i = .call k n args r ps) :
    (i = 5 ∧ k = 0 ∧ n = cT5.reg .rax ∧ args = cT5.args ∧ r = 0 ∧ ps = []) ∨
    (∃ rr, i = 6 + 13 * rr + 4 ∧ k = 0 ∧
      n = (cSegThreadAt hw (cRoundThread hw rr) 4).reg .rax ∧
      args = (cSegThreadAt hw (cRoundThread hw rr) 4).args ∧ r = 0 ∧ ps = []) ∨
    (∃ rr, i = 6 + 13 * rr + 11 ∧ k = 0 ∧
      n = (cSegThreadAt hw (cRoundThread hw rr) 11).reg .rax ∧
      args = (cSegThreadAt hw (cRoundThread hw rr) 11).args ∧ r = 0 ∧ ps = []) := by
  by_cases hi : i < 6
  · interval_cases i <;> simp only [cEvAt, cInitEvAt, ↓reduceIte] at h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · injection h with hk hn hargs hr hps
      subst hk
      subst hn
      subst hargs
      subst hr
      subst hps
      exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨rr, u, hu, rfl⟩ : ∃ r j, j < 13 ∧ i = 6 + 13 * r + j :=
      ⟨(i - 6) / 13, (i - 6) % 13, Nat.mod_lt _ (by omega),
        eq6_add_div_mod (not_lt.mp hi)⟩
    simp only [cEvAt, not_lt6_add, ↓reduceIte, div13_sub6 hu, mod13_sub6 hu] at h
    interval_cases u <;> simp only [cSegEvAt] at h
    · cases h
    · cases h
    · cases h
    · cases h
    · injection h with hk hn hargs hr hps
      subst hk
      subst hn
      subst hargs
      subst hr
      subst hps
      exact Or.inr (Or.inl ⟨rr, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · injection h with hk hn hargs hr hps
      subst hk
      subst hn
      subst hargs
      subst hr
      subst hps
      exact Or.inr (Or.inr ⟨rr, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · cases h

/-- The call steps of `p_sessB`'s infinite trace: its loop input and output
    calls. -/
theorem bEvAt_call_cases {hw : S.SHw} {i k n : Nat} {args : List Nat} {r : Nat}
    {ps : List S.Pending} (h : bEvAt hw i = .call k n args r ps) :
    (∃ rr, i = 13 * rr + 4 ∧ k = 0 ∧
      n = (bSegThreadAt hw (bRoundThread hw rr) 4).reg .rax ∧
      args = (bSegThreadAt hw (bRoundThread hw rr) 4).args ∧ r = 0 ∧ ps = []) ∨
    (∃ rr, i = 13 * rr + 11 ∧ k = 0 ∧
      n = (bSegThreadAt hw (bRoundThread hw rr) 11).reg .rax ∧
      args = (bSegThreadAt hw (bRoundThread hw rr) 11).args ∧ r = 0 ∧ ps = []) := by
  obtain ⟨rr, u, hu, rfl⟩ : ∃ r j, j < 13 ∧ i = 13 * r + j :=
    ⟨i / 13, i % 13, Nat.mod_lt _ (by omega), (Nat.div_add_mod i 13).symm⟩
  simp only [bEvAt, div13_add hu, mod13_add hu] at h
  interval_cases u <;> simp only [bSegEvAt] at h
  · cases h
  · cases h
  · cases h
  · cases h
  · injection h with hk hn hargs hr hps
    subst hk
    subst hn
    subst hargs
    subst hr
    subst hps
    exact Or.inl ⟨rr, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · injection h with hk hn hargs hr hps
    subst hk
    subst hn
    subst hargs
    subst hr
    subst hps
    exact Or.inr ⟨rr, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- The sends of a prefix of `p_sessC`'s infinite trace are its initial send
    and its loop output sends, each `0` on channel `0`. -/
theorem sendsOn_cPref {M : CodeModel} {hw : S.SHw} {n i ch v : Nat}
    (h : S.SendsOn (M.simage p_sessC) (cPref hw n) i ch v) :
    (i = 5 ∧ ch = 0 ∧ v = 0) ∨ (∃ rr, i = 6 + 13 * rr + 11 ∧ ch = 0 ∧ v = 0) := by
  obtain ⟨k, q, s, nn, args, r, ps, hi, ho⟩ := h
  have hin : i < n := by
    by_contra hc
    have hnone : (cPref hw n)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [cPref_length]; exact not_lt.mp hc)
    rw [hnone] at hi
    cases hi
  rw [cPref_getElem hin] at hi
  have hev : cEvAt hw i = .call k nn args r ps :=
    congrArg Prod.snd (Option.some.inj hi)
  rcases cEvAt_call_cases hev with ⟨rfl, -, rfl, rfl, -, -⟩ |
    ⟨rr, -, -, rfl, rfl, -, -⟩ | ⟨rr, rfl, -, rfl, rfl, -, -⟩
  · rw [sessC_io_output5] at ho
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, -, rfl⟩ := ho
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [sessC_io_output4_none (cRoundThread_inv hw rr)] at ho
    cases ho
  · rw [sessC_io_output11 (cRoundThread_inv hw rr)] at ho
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, -, rfl⟩ := ho
    exact Or.inr ⟨rr, rfl, rfl, rfl⟩

/-- The sends of a prefix of `p_sessB`'s infinite trace are its loop output
    sends, each `0` on channel `0`. -/
theorem sendsOn_bPref {M : CodeModel} {hw : S.SHw} {n i ch v : Nat}
    (h : S.SendsOn (M.simage p_sessB) (bPref hw n) i ch v) :
    ∃ rr, i = 13 * rr + 11 ∧ ch = 0 ∧ v = 0 := by
  obtain ⟨k, q, s, nn, args, r, ps, hi, ho⟩ := h
  have hin : i < n := by
    by_contra hc
    have hnone : (bPref hw n)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [bPref_length]; exact not_lt.mp hc)
    rw [hnone] at hi
    cases hi
  rw [bPref_getElem hin] at hi
  have hev : bEvAt hw i = .call k nn args r ps :=
    congrArg Prod.snd (Option.some.inj hi)
  rcases bEvAt_call_cases hev with ⟨rr, -, -, rfl, rfl, -, -⟩ | ⟨rr, rfl, -, rfl, rfl, -, -⟩
  · rw [sessB_io_output4_none (bRoundThread_inv hw rr)] at ho
    cases ho
  · rw [sessB_io_output11' (bRoundThread_inv hw rr)] at ho
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, -, rfl⟩ := ho
    exact ⟨rr, rfl, rfl, rfl⟩

/-- The receives of a prefix of `p_sessC`'s infinite trace are its loop input
    receives, each `0` as question `0`. -/
theorem recvsOn_cPref {M : CodeModel} {hw : S.SHw} {n j ch v : Nat}
    (h : S.RecvsOn (M.simage p_sessC) (cPref hw n) j ch v) :
    ∃ rr, j = 6 + 13 * rr + 4 ∧ ch = 0 ∧ v = 0 := by
  obtain ⟨k, l, s, nn, args, r, ps, hi, hv, hin2, -⟩ := h
  have hjn : j < n := by
    by_contra hc
    have hnone : (cPref hw n)[j]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [cPref_length]; exact not_lt.mp hc)
    rw [hnone] at hi
    cases hi
  rw [cPref_getElem hjn] at hi
  have hev : cEvAt hw j = .call k nn args r ps :=
    congrArg Prod.snd (Option.some.inj hi)
  rcases cEvAt_call_cases hev with ⟨-, -, rfl, rfl, rfl, -⟩ |
    ⟨rr, rfl, -, rfl, rfl, rfl, -⟩ | ⟨rr, -, -, rfl, rfl, -, -⟩
  · rw [sessC_io_input5_none] at hin2
    cases hin2
  · rw [sessC_io_input4 (cRoundThread_inv hw rr)] at hin2
    injection hin2 with hch
    exact ⟨rr, rfl, hch.symm, hv⟩
  · rw [sessC_io_input11_none (cRoundThread_inv hw rr)] at hin2
    cases hin2

/-- The receives of a prefix of `p_sessB`'s infinite trace are its loop input
    receives, each `0` as question `0`. -/
theorem recvsOn_bPref {M : CodeModel} {hw : S.SHw} {n j ch v : Nat}
    (h : S.RecvsOn (M.simage p_sessB) (bPref hw n) j ch v) :
    ∃ rr, j = 13 * rr + 4 ∧ ch = 0 ∧ v = 0 := by
  obtain ⟨k, l, s, nn, args, r, ps, hi, hv, hin2, -⟩ := h
  have hjn : j < n := by
    by_contra hc
    have hnone : (bPref hw n)[j]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [bPref_length]; exact not_lt.mp hc)
    rw [hnone] at hi
    cases hi
  rw [bPref_getElem hjn] at hi
  have hev : bEvAt hw j = .call k nn args r ps :=
    congrArg Prod.snd (Option.some.inj hi)
  rcases bEvAt_call_cases hev with ⟨rr, rfl, -, rfl, rfl, rfl, -⟩ |
    ⟨rr, -, -, rfl, rfl, -, -⟩
  · rw [sessB_io_input4 (bRoundThread_inv hw rr)] at hin2
    injection hin2 with hch
    exact ⟨rr, rfl, hch.symm, hv⟩
  · rw [sessB_io_input11_none' (bRoundThread_inv hw rr)] at hin2
    cases hin2

/-- `p_sessC` sends `0` on channel `0` at step `5` of any long enough prefix. -/
theorem sendsOn_cPref5 {M : CodeModel} {hw : S.SHw} {n : Nat} (h5 : 5 < n) :
    S.SendsOn (M.simage p_sessC) (cPref hw n) 5 0 0 :=
  ⟨0, 0, cStateAt hw 5, cT5.reg .rax, cT5.args, 0, [],
    by rw [cPref_getElem h5]; rfl, sessC_io_output5⟩

/-- `p_sessC` sends `0` on channel `0` at its loop output steps of any long
    enough prefix. -/
theorem sendsOn_cPref11 {M : CodeModel} {hw : S.SHw} {n rr : Nat}
    (h11 : 6 + 13 * rr + 11 < n) :
    S.SendsOn (M.simage p_sessC) (cPref hw n) (6 + 13 * rr + 11) 0 0 :=
  ⟨0, 0, cStateAt hw (6 + 13 * rr + 11),
    (cSegThreadAt hw (cRoundThread hw rr) 11).reg .rax,
    (cSegThreadAt hw (cRoundThread hw rr) 11).args, 0, [],
    by rw [cPref_getElem h11]
       simp only [cStepAt, cEvAt, not_lt6_add, ↓reduceIte,
         div13_sub6 (show (11 : Nat) < 13 by omega),
         mod13_sub6 (show (11 : Nat) < 13 by omega), cSegEvAt],
    sessC_io_output11 (cRoundThread_inv hw rr)⟩

/-- `p_sessC` receives `0` as question `0` at its loop input steps of any long
    enough prefix. -/
theorem recvsOn_cPref4 {M : CodeModel} {hw : S.SHw} {n rr : Nat}
    (h4 : 6 + 13 * rr + 4 < n) :
    S.RecvsOn (M.simage p_sessC) (cPref hw n) (6 + 13 * rr + 4) 0 0 :=
  ⟨0, _, cStateAt hw (6 + 13 * rr + 4),
    (cSegThreadAt hw (cRoundThread hw rr) 4).reg .rax,
    (cSegThreadAt hw (cRoundThread hw rr) 4).args, 0, [],
    by rw [cPref_getElem h4]
       simp only [cStepAt, cEvAt, not_lt6_add, ↓reduceIte,
         div13_sub6 (show (4 : Nat) < 13 by omega),
         mod13_sub6 (show (4 : Nat) < 13 by omega), cSegEvAt],
    rfl, sessC_io_input4 (cRoundThread_inv hw rr), rfl⟩

/-- `p_sessB` sends `0` on channel `0` at its loop output steps of any long
    enough prefix. -/
theorem sendsOn_bPref11 {M : CodeModel} {hw : S.SHw} {n rr : Nat}
    (h11 : 13 * rr + 11 < n) :
    S.SendsOn (M.simage p_sessB) (bPref hw n) (13 * rr + 11) 0 0 :=
  ⟨0, 0, bStateAt hw (13 * rr + 11),
    (bSegThreadAt hw (bRoundThread hw rr) 11).reg .rax,
    (bSegThreadAt hw (bRoundThread hw rr) 11).args, 0, [],
    by rw [bPref_getElem h11]
       simp only [bStepAt, bEvAt, div13_add (show (11 : Nat) < 13 by omega),
         mod13_add (show (11 : Nat) < 13 by omega), bSegEvAt],
    sessB_io_output11' (bRoundThread_inv hw rr)⟩

/-- `p_sessB` receives `0` as question `0` at its loop input steps of any long
    enough prefix. -/
theorem recvsOn_bPref4 {M : CodeModel} {hw : S.SHw} {n rr : Nat}
    (h4 : 13 * rr + 4 < n) :
    S.RecvsOn (M.simage p_sessB) (bPref hw n) (13 * rr + 4) 0 0 :=
  ⟨0, _, bStateAt hw (13 * rr + 4),
    (bSegThreadAt hw (bRoundThread hw rr) 4).reg .rax,
    (bSegThreadAt hw (bRoundThread hw rr) 4).args, 0, [],
    by rw [bPref_getElem h4]
       simp only [bStepAt, bEvAt, div13_add (show (4 : Nat) < 13 by omega),
         mod13_add (show (4 : Nat) < 13 by omega), bSegEvAt],
    rfl, sessB_io_input4 (bRoundThread_inv hw rr), rfl⟩

end Gabbro.Core.Goal.M1.Session2
