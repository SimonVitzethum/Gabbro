module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.SegC19
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the share segment of `p_big` (addresses `77` and `78`): the
  share of the data cell and its revocation, and the segment dispatch.
-/
/-- Act classification at program counter `77` of `p_big`: the share. -/
theorem act_share77 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 74)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[74]? = some (.share (.num 1) (.num 3)) := by
    rw [pBigS_share (show (3 : Nat) < 5 by omega)]
    simp only [pBigShareSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 74) = some (.share 1 3) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcapdata := hu.capLive1.1 (by omega)
  obtain ⟨husable, hwrite, cellq, hcellq, hkindq, hpurpq, hsizeq⟩ := hcapdata
  have hreg3 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 = 1 := hu.regVals.2.2.1 (by omega)
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  refine ⟨?_, ?_⟩
  · refine inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
    refine pBigPhase_intro (q := pBigBase + 75) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      intro _
      obtain ⟨husable78, hw78, cell78, hcell78b, hkind78, hpurp78, hsize78⟩ :=
        hu.capLive1.1 (by omega)
      obtain ⟨cell78u, hcell78u, hstate78, hgen78⟩ := husable78.2
      have heq78 : cell78u = cell78 := Option.some.inj (hcell78u.symm.trans hcell78b)
      subst heq78
      refine ⟨⟨?_, cell78u, hcell78b, hstate78, hgen78⟩, hw78, cell78u, hcell78b, hkind78,
        hpurp78, hsize78⟩
      have hdst : (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 ≠ 0 := by omega
      change _ ∈ upd u.ref.held _ _ 0
      rw [updAtOther _ _ (Ne.symm hdst)]
      exact husable78.1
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
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))
    exact ⟨(((u.ctl 0).atJoin (elaborateText p_big))).reg 3,
      (((u.ctl 0).atJoin (elaborateText p_big))).cap 1, rfl, hreg3, husable⟩
/-- Act classification at program counter `78` of `p_big`: revoking the shared
    data cell, which takes the outside party's mapping away. -/
theorem act_share78 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 75)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[75]? = some (.revoke (.num 1)) := by
    rw [pBigS_share (show (4 : Nat) < 5 by omega)]
    simp only [pBigShareSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 75) = some (.revoke 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcapdata := hu.capLive1.1 (by omega)
  obtain ⟨husable1, hwrite1, cell1, hcell1, hkind1, hpurp1, hsize1⟩ := hcapdata
  obtain ⟨cq0, hc0q, hliveq, -⟩ := husable1.2
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.revoke 0 (((u.ctl 0).atJoin (elaborateText
      p_big)).cap 1))) (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next), upd
      u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := pBigBase + 76) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    · intro x hx cell hcell
      exact strict_map_transfer (ns := .quarantined)
        (pnew := fun x => x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (pBigBase + 76 = pBigBase + 9 ∨
        pBigBase + 76 = pBigBase + 10))
        (fun b => rfl) (fun h => by cases h) hu.noncesStrict
        (fun x _ hPx => absurd hPx.2 (by omega)) hx hcell
    · intro x hx cell hcell
      exact strict_map_transfer (ns := .quarantined)
        (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
          (pBigBase + 76 = pBigBase + 9 ∨ pBigBase + 76 = pBigBase + 10 ∨ pBigBase + 76 = pBigBase + 94))
        (fun b => rfl) (fun h => by cases h) hu.keysUsedStrict
        (fun x _ hPx => absurd hPx.2 (by omega)) hx hcell
    · intro x hx cell hcell
      exact strict_map_transfer (ns := .quarantined)
        (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ pBigBase + 76 = pBigBase + 94)
        (fun b => rfl) (fun h => by cases h) hu.keysOnceStrict
        (fun x _ hPx => absurd hPx.2 (by omega)) hx hcell
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  refine ⟨?_, ?_⟩
  · exact inv_stateStep (k := 1) hu rfl rfl hpcge (fun b => rfl) rfl rfl rfl rfl rfl rfl rfl
      ⟨cq0, hc0q, hliveq⟩ hphase
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))
    exact ⟨(((u.ctl 0).atJoin (elaborateText p_big))).cap 1, rfl, husable1⟩
/-- Act classification at the share segment of `p_big`. -/
theorem act_share {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : pBigBase + 71 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 75)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512) :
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
    exact act_share74 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_share75 hM hu rfl h hinstr' hexec hpw
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_share76 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_share77 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_share78 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
