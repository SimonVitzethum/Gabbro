module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.SegC30
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the end of the auth segment and the tail of `p_big`
  (addresses `110` to `112`): the payload is set, the send cites no answer, and
  the context ends.
-/
/-- Act classification at program counter `110` of `p_big`: the message payload. -/
theorem act_msgPayload110 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 145)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[145]? = some (.msgPayload (.num 2) (.num 1)) := by
    rw [pBigS_auth (show (2 : Nat) < 4 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 145) = some (.msgPayload 2 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 2
      (((((u.ctl 0).atJoin (elaborateText p_big))).msg 1).elim 0 Msg.payload)
      (joinLabel (joinLabel (((((u.ctl 0).atJoin (elaborateText p_big))).msg 1).elim 0 Msg.label)
        ((((u.ctl 0).atJoin (elaborateText p_big))).msgLab 1))
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · have hctl : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 ∨ (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab = 1 <<< 64 :=
      ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
    have hmsgLab : (((u.ctl 0).atJoin (elaborateText p_big))).msgLab 1 = 0 ∨ (((u.ctl 0).atJoin (elaborateText
        p_big))).msgLab 1 = 1 <<< 64 := (hu.labs 0 1).2.2.1
    have hmsgEq : (((u.ctl 0).atJoin (elaborateText p_big))).msg 1 = (u.ctl 0).msg 1 :=
      congrFun atJoin_fields.2.2.2.2.2.1 1
    cases hm1 : (((u.ctl 0).atJoin (elaborateText p_big))).msg 1 with
    | none =>
      simp only [hm1, Option.elim_none]
      exact joinLabel_mem (joinLabel_mem (Or.inl rfl) hmsgLab) hctl
    | some mm =>
      have hm0 : mm.label = 0 := (hu.msgFacts mm (by rw [← hmsgEq]; exact hm1)).1
      simp only [hm1, Option.elim_some, hm0]
      exact joinLabel_mem (joinLabel_mem (Or.inl rfl) hmsgLab) hctl
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 2
      (((((u.ctl 0).atJoin (elaborateText p_big))).msg 1).elim 0 Msg.payload)
      (joinLabel (joinLabel (((((u.ctl 0).atJoin (elaborateText p_big))).msg 1).elim 0 Msg.label)
        ((((u.ctl 0).atJoin (elaborateText p_big))).msgLab 1))
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 146) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun _ => hu.reg0.2.2 (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun _ => hu.marked (by omega)
    · exact fun h => absurd h (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.1 (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
/-- Act classification at program counter `111` of `p_big`: the send. -/
theorem act_send111 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 146)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[146]? = some (.send (.num 0) (.num 2) 0 0 false none) := by
    rw [pBigS_auth (show (3 : Nat) < 4 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 146) = some (.send 0 2 0 0 false none) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hreg0 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 0 := by
    rw [congrFun atJoin_fields.2.1 0]
    exact hu.reg0.2.2 (by omega)
  have hl0 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 0 = 0 ∨ (((u.ctl 0).atJoin (elaborateText p_big))).lab 0 =
      1 <<< 64 := (hu.labs 0 0).1
  have hl2 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 2 = 0 ∨ (((u.ctl 0).atJoin (elaborateText p_big))).lab 2 =
      1 <<< 64 := (hu.labs 0 2).1
  have hctlLab0 : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 ∨ (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab = 1 <<< 64 :=
    ctlLab_mem_of_mem (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  refine ⟨?_, ?_⟩
  · refine inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
    refine pBigPhase_intro (q := pBigBase + 147) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ⟨hu.ended.1, fun h => absurd h (by omega), fun _ => rfl⟩
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun _ => hu.reg0.2.2 (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun _ => hu.marked (by omega)
    · exact fun h => absurd h (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.1 (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inl ?_
    have hif : (if false && (((u.ctl 0).atJoin (elaborateText p_big))).rel 2 then 0
        else (((u.ctl 0).atJoin (elaborateText p_big))).lab 2) = 0 ∨
        (if false && (((u.ctl 0).atJoin (elaborateText p_big))).rel 2 then 0
        else (((u.ctl 0).atJoin (elaborateText p_big))).lab 2) = 1 <<< 64 := hl2
    refine Exists.intro ⟨(((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
      joinLabel (joinLabel (joinLabel 0 ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0))
      (if false && (((u.ctl 0).atJoin (elaborateText p_big))).rel 2 then 0
        else (((u.ctl 0).atJoin (elaborateText p_big))).lab 2))
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab),
      (((u.ctl 0).atJoin (elaborateText p_big))).reg 2⟩ (Exists.intro 0 ⟨?_, rfl, hreg0, ?_⟩)
    · rfl
    · exact joinLabel_mem (joinLabel_mem (joinLabel_mem (Or.inl rfl) hl0) hif) hctlLab0
/-- Act classification at the payload and send of the auth segment of `p_big`. -/
theorem act_msgSend {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : pBigBase + 145 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 146)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  obtain ⟨hpc1, hpc2⟩ := hpc
  rw [pBigBase_eq] at hpc1 hpc2
  interval_cases h : (u.ctl 0).pc
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_msgPayload110 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_send111 hM hu rfl h hinstr' hexec
/-- Act classification at program counter `112` of `p_big`: the stop. -/
theorem act_stop112 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 147)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[147]? = some (.stop) := by
    rw [pBigS_tail (show (0 : Nat) < 1 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 147) = some (.stop) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcge : (u.ctl 0).pc ≤ (((u.ctl 0).atJoin (elaborateText p_big))).pc := Nat.le_refl _
  refine ⟨?_, ?_⟩
  · refine inv_sameStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
    refine pBigPhase_intro (q := pBigBase + 147) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpc
    · refine ⟨?_, fun h => absurd h (by omega), fun _ => rfl⟩
      intro c' hc'
      show (Step.apply u.ref (.endCtx 0)).ended c' = false
      show upd u.ref.ended 0 true c' = false
      rw [updAtOther _ _ hc']
      exact hu.ended.1 c' hc'
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun _ => hu.reg0.2.2 (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun _ => hu.marked (by omega)
    · exact fun h => absurd h (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.1 (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    exact rfl
end Gabbro.Core.Goal.M1
