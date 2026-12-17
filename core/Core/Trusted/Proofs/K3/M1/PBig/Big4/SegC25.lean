module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.SegC24
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the released-send and hash segments of `p_big` (addresses
  `89` to `92`): the released send of the comparison result, and the hash.
-/
/-- Act classification at program counter `89` of `p_big`: the released send. -/
theorem act_released89 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 123)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[123]? = some (.send (.num 0) (.num 6) 0 0 true none) := by
    rw [pBigS_released (show (0 : Nat) < 1 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 123) = some (.send 0 6 0 0 true none) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hreg0 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 (by omega)
  have hl0 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 0 = 0 ∨ (((u.ctl 0).atJoin (elaborateText p_big))).lab 0 =
      1 <<< 64 := (hu.labs 0 0).1
  have hctlLab0 : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 ∨ (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab = 1 <<< 64 :=
    ctlLab_mem_of_mem (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  refine ⟨?_, ?_⟩
  · refine inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
    refine pBigPhase_intro (q := pBigBase + 124) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    by_cases hrel6t' : (((u.ctl 0).atJoin (elaborateText p_big))).rel 6 = true
    ·     refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))))))))))))))))
        refine ⟨⟨(((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          joinLabel (joinLabel (joinLabel 0 ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0))
          (if true && (((u.ctl 0).atJoin (elaborateText p_big))).rel 6 then 0
            else (((u.ctl 0).atJoin (elaborateText p_big))).lab 6))
          ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab),
          (((u.ctl 0).atJoin (elaborateText p_big))).reg 6⟩, by rw [hrel6t'] <;> rfl, hreg0, ?_⟩
      have hif : (if true && (((u.ctl 0).atJoin (elaborateText p_big))).rel 6 then 0
          else (((u.ctl 0).atJoin (elaborateText p_big))).lab 6) = 0 :=
        if_pos (by rw [hrel6t']; rfl)
      exact joinLabel_mem (joinLabel_mem (joinLabel_mem (Or.inl rfl) hl0) (Or.inl hif)) hctlLab0
    · have hrel6f : (((u.ctl 0).atJoin (elaborateText p_big))).rel 6 = false := by
        cases hrv : (((u.ctl 0).atJoin (elaborateText p_big))).rel 6 with
        | false => rfl
        | true => exact (hrel6t' hrv).elim
      have hl6 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 6 = 0 ∨
          (((u.ctl 0).atJoin (elaborateText p_big))).lab 6 = 1 <<< 64 := (hu.labs 0 6).1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))))))))))))))))))
        refine ⟨⟨(((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          joinLabel (joinLabel (joinLabel 0 ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0))
          (if true && (((u.ctl 0).atJoin (elaborateText p_big))).rel 6 then 0
            else (((u.ctl 0).atJoin (elaborateText p_big))).lab 6))
          ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab),
          (((u.ctl 0).atJoin (elaborateText p_big))).reg 6⟩, by rw [hrel6f] <;> rfl, hreg0, ?_⟩
      · have hif : (if true && (((u.ctl 0).atJoin (elaborateText p_big))).rel 6 then 0
            else (((u.ctl 0).atJoin (elaborateText p_big))).lab 6) = 0 ∨
            (if true && (((u.ctl 0).atJoin (elaborateText p_big))).rel 6 then 0
            else (((u.ctl 0).atJoin (elaborateText p_big))).lab 6) = 1 <<< 64 := by
          rw [hrel6f]
          exact hl6
        exact joinLabel_mem (joinLabel_mem (joinLabel_mem (Or.inl rfl) hl0) hif) hctlLab0
/-- Act classification at program counter `90` of `p_big`: the first hash constant. -/
theorem act_hash90 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 124)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[124]? = some (.const (.num 5) 7) := by
    rw [pBigS_hash (show (0 : Nat) < 3 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 124) = some (.const 5 7) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 7 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_mem_of_mem
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 7 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 125) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
/-- Act classification at program counter `91` of `p_big`: the second hash constant. -/
theorem act_hash91 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 125)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[125]? = some (.const (.num 6) 0) := by
    rw [pBigS_hash (show (1 : Nat) < 3 by omega)]
    simp only [pBigHashSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 125) = some (.const 6 0) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 0 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_mem_of_mem
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 0 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 126) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
/-- Act classification at program counter `92` of `p_big`: the hash. -/
theorem act_hash92 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 126)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[126]? = some (.hash (.num 7) (.num 5) (.num 6)) := by
    rw [pBigS_hash (show (2 : Nat) < 3 by omega)]
    simp only [pBigHashSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 126) = some (.hash 7 5 6) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 7
      (h.hash ((((u.ctl 0).atJoin (elaborateText p_big))).reg 5)
      ((((u.ctl 0).atJoin (elaborateText p_big))).reg 6))
      (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 5)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 6))
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).next).pc = (u.ctl 0).pc + 1 := rfl
  have hl5 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 5 = 0 ∨ (((u.ctl 0).atJoin (elaborateText p_big))).lab 5 =
      1 <<< 64 := (hu.labs 0 5).1
  have hl6 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 6 = 0 ∨ (((u.ctl 0).atJoin (elaborateText p_big))).lab 6 =
      1 <<< 64 := (hu.labs 0 6).1
  have hctlLab0 : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 ∨ (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab = 1 <<< 64 :=
    ctlLab_mem_of_mem (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hlb : (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 5)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 6))
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) = 0 ∨
    (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 5)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 6))
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) = 1 <<< 64 := by
    exact joinLabel_mem (joinLabel_mem hl5 hl6) hctlLab0
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl hlb ?_ ?_
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 7
      (h.hash ((((u.ctl 0).atJoin (elaborateText p_big))).reg 5)
      ((((u.ctl 0).atJoin (elaborateText p_big))).reg 6))
      (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 5)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 6))
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 127) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
end Gabbro.Core.Goal.M1

