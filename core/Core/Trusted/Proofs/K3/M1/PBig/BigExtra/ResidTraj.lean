module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidMarkLock

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Splitting a reaches-by run at an append point. -/
theorem reachesBy_append_inv {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {s : Sys} {l1 l2 : List (Option Ev)} {u : Sys}
    (hr : ReachesBy step s (l1 ++ l2) u) :
    ∃ m, ReachesBy step s l1 m ∧ ReachesBy step m l2 u := by
  induction l1 generalizing s with
  | nil => exact ⟨s, ReachesBy.refl s, hr⟩
  | cons a l1 ih =>
    cases hr with
    | cons e hstep hr' =>
      obtain ⟨m, hm1, hm2⟩ := ih hr'
      exact ⟨m, ReachesBy.cons a hstep hm1, hm2⟩

/-- Along the crypto segment from the wrap, the destination cell is freed
    or a crash intervenes, unless the run ends inside the segment. -/
theorem pBig_wrap_trajectory {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0)
    (hpc : (u0.ctl 0).pc = pBigBase + 15 ∨ (u0.ctl 0).pc = pBigBase + 16 ∨
      (u0.ctl 0).pc = pBigBase + 17 ∨ (u0.ctl 0).pc = pBigBase + 18)
    {cap3 : Cap} (hcap3 : (u0.ctl 0).cap 3 = cap3)
    {es : List (Option CEv)} {u1 : CSys} (hr : ReachesBy (M.step p_big h) u0 es u1) :
    (∃ es1 es2, es = es1 ++ some (.env .crash) :: es2) ∨
    (∃ es1 es2 cap d shp vis dd cell w rd,
      es = es1 ++ some (.act 0 (some (.free 0 cap d shp)) vis dd cell w rd) :: es2 ∧
      cap.loc = cap3.loc ∧ cap.gen = cap3.gen) ∨
    (u1.ctl 0).pc ≤ pBigBase + 18 := by
  induction hr with
  | refl s =>
    refine Or.inr (Or.inr ?_)
    rcases hpc with h1 | h1 | h1 | h1 <;> omega
  | cons e hstep hr' ih =>
    rename_i esA uA smid sA
    have hmid : PBigInvR uA := (cstep_pBigInvR hM hc hf hpw hu0 hstep).1
    cases hstep with
    | act hfin hout hstarted hended hinstr hexec =>
      have hc0 := pBig_ctx_eq_zero hu0.inv hstarted
      subst hc0
      rename_i iS rS lS
      rcases hpc with hpc15 | hpc16 | hpc17 | hpc18
      · rw [pBig_code_eq hM] at hinstr hexec
        rw [hpc15] at hinstr
        have hs : pBigS[15]? = some (.wrap (.num 1) (.num 3)) := by
          rw [pBigS_cryptoWrap (show (11 : Nat) < 18 by omega)]
          simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi : (elaborateText p_big).instr (pBigBase + 15) = some (.wrap 1 3) := by
          have hh := pBig_instr_at hM hs
          simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
          exact hh
        rw [hi] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        have hpc16 : ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = pBigBase + 16 := by
          show ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = pBigBase + 16
          rw [(atJoin_fields).1, hpc15]
        have hcap3' : ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3 := by
          show ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3
          rw [congrFun (atJoin_fields).2.2.2.2.1 3]
          exact hcap3
        rcases ih hmid (Or.inr (Or.inl hpc16)) hcap3' with h1 | h2 | h3
        · obtain ⟨es1, es2, rfl⟩ := h1
          exact Or.inl ⟨_ :: es1, es2, rfl⟩
        · obtain ⟨es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩ := h2
          exact Or.inr (Or.inl ⟨_ :: es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩)
        · exact Or.inr (Or.inr h3)
      · rw [pBig_code_eq hM] at hinstr hexec
        rw [hpc16] at hinstr
        have hs : pBigS[16]? = some (.free (.num 1)) := by
          rw [pBigS_cryptoWrap (show (12 : Nat) < 18 by omega)]
          simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi : (elaborateText p_big).instr (pBigBase + 16) = some (.free 1) := by
          have hh := pBig_instr_at hM hs
          simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
          exact hh
        rw [hi] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        have hpc17 : ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = pBigBase + 17 := by
          show ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = pBigBase + 17
          rw [(atJoin_fields).1, hpc16]
        have hcap3' : ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3 := by
          show ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3
          rw [congrFun (atJoin_fields).2.2.2.2.1 3]
          exact hcap3
        rcases ih hmid (Or.inr (Or.inr (Or.inl hpc17))) hcap3' with h1 | h2 | h3
        · obtain ⟨es1, es2, rfl⟩ := h1
          exact Or.inl ⟨_ :: es1, es2, rfl⟩
        · obtain ⟨es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩ := h2
          exact Or.inr (Or.inl ⟨_ :: es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩)
        · exact Or.inr (Or.inr h3)
      · rw [pBig_code_eq hM] at hinstr hexec
        rw [hpc17] at hinstr
        have hs : pBigS[17]? = some (.free (.num 2)) := by
          rw [pBigS_cryptoWrap (show (13 : Nat) < 18 by omega)]
          simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi : (elaborateText p_big).instr (pBigBase + 17) = some (.free 2) := by
          have hh := pBig_instr_at hM hs
          simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
          exact hh
        rw [hi] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        have hpc18 : ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = pBigBase + 18 := by
          show ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = pBigBase + 18
          rw [(atJoin_fields).1, hpc17]
        have hcap3' : ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3 := by
          show ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3
          rw [congrFun (atJoin_fields).2.2.2.2.1 3]
          exact hcap3
        rcases ih hmid (Or.inr (Or.inr (Or.inr hpc18))) hcap3' with h1 | h2 | h3
        · obtain ⟨es1, es2, rfl⟩ := h1
          exact Or.inl ⟨_ :: es1, es2, rfl⟩
        · obtain ⟨es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩ := h2
          exact Or.inr (Or.inl ⟨_ :: es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩)
        · exact Or.inr (Or.inr h3)
      · rw [pBig_code_eq hM] at hinstr hexec
        rw [hpc18] at hinstr
        have hs : pBigS[18]? = some (.free (.num 3)) := by
          rw [pBigS_cryptoWrap (show (14 : Nat) < 18 by omega)]
          simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi : (elaborateText p_big).instr (pBigBase + 18) = some (.free 3) := by
          have hh := pBig_instr_at hM hs
          simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
          exact hh
        rw [hi] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        refine Or.inr (Or.inl ⟨[], _, _, _, _, _, _, _, _, _, rfl, ?_, ?_⟩)
        · have h1 : ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3 := by
            rw [(atJoin_fields).2.2.2.2.1]
            exact hcap3
          rw [h1]
        · have h1 : ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3 := by
            rw [(atJoin_fields).2.2.2.2.1]
            exact hcap3
          rw [h1]
    | env houtStep =>
      rcases outsideStep_pBig_class hf hu0.inv.started hu0.inv.devPending houtStep with
        (⟨c, m, rfl, hc0, -, -⟩ | rfl | ⟨l, rfl⟩)
      · subst hc0
        have hpc' : ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = (u0.ctl 0).pc := rfl
        have hcap3' : ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3 := hcap3
        rcases ih hmid (by rw [hpc']; exact hpc) hcap3' with h1 | h2 | h3
        · obtain ⟨es1, es2, rfl⟩ := h1
          exact Or.inl ⟨_ :: es1, es2, rfl⟩
        · obtain ⟨es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩ := h2
          exact Or.inr (Or.inl ⟨_ :: es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩)
        · exact Or.inr (Or.inr h3)
      · exact Or.inl ⟨[], _, rfl⟩
      · have hpc' : ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = (u0.ctl 0).pc := rfl
        have hcap3' : ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3 := hcap3
        rcases ih hmid (by rw [hpc']; exact hpc) hcap3' with h1 | h2 | h3
        · obtain ⟨es1, es2, rfl⟩ := h1
          exact Or.inl ⟨_ :: es1, es2, rfl⟩
        · obtain ⟨es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩ := h2
          exact Or.inr (Or.inl ⟨_ :: es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩)
        · exact Or.inr (Or.inr h3)
    | spec hfin hout hstarted hended hpcEq hwin htrans =>
      have hpc' : ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = (u0.ctl 0).pc := rfl
      have hcap3' : ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3 := hcap3
      rcases ih hmid (by rw [hpc']; exact hpc) hcap3' with h1 | h2 | h3
      · obtain ⟨es1, es2, rfl⟩ := h1
        exact Or.inl ⟨_ :: es1, es2, rfl⟩
      · obtain ⟨es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩ := h2
        exact Or.inr (Or.inl ⟨_ :: es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩)
      · exact Or.inr (Or.inr h3)
    | noise htouches =>
      have hpc' : ((esA.ctl 0).atJoin (elaborateText p_big)).pc + 1 = (u0.ctl 0).pc := rfl
      have hcap3' : ((esA.ctl 0).atJoin (elaborateText p_big)).cap 3 = cap3 := hcap3
      rcases ih hmid (by rw [hpc']; exact hpc) hcap3' with h1 | h2 | h3
      · obtain ⟨es1, es2, rfl⟩ := h1
        exact Or.inl ⟨_ :: es1, es2, rfl⟩
      · obtain ⟨es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩ := h2
        exact Or.inr (Or.inl ⟨_ :: es1, es2, cap, d, shp, vis, dd, cell, w, rd, rfl, hloc, hgen⟩)
      · exact Or.inr (Or.inr h3)
    | glitch hfin hcpu hout hstarted hended =>
      rw [hc] at hcpu
      cases hcpu

/-- Splitting a reaches-by run at an append point. -/
theorem reachesBy_append_invR {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {s : Sys} {l1 l2 : List (Option Ev)} {u : Sys}
    (hr : ReachesBy step s (l1 ++ l2) u) :
    ∃ m, ReachesBy step s l1 m ∧ ReachesBy step m l2 u := by
  induction l1 generalizing s with
  | nil => exact ⟨s, ReachesBy.refl s, hr⟩
  | cons a l1 ih =>
    cases hr with
    | cons e hstep hr' =>
      obtain ⟨m, hm1, hm2⟩ := ih hr'
      exact ⟨m, ReachesBy.cons a hstep hm1, hm2⟩

/-- The emitted length of a take prefix is monotone. -/
theorem emitted_take_length_mono {es : List (Option CEv)} {a b : Nat} (h : a ≤ b) :
    (emitted CEv.emit (es.take a)).length ≤ (emitted CEv.emit (es.take b)).length := by
  have htake : es.take b = es.take a ++ (es.drop a).take (b - a) := by
    have h1 : ((es.drop a).take (b - a)) = (es.take b).drop a := by
      rw [List.drop_take]
    rw [h1]
    nth_rewrite 1 [← List.take_append_drop a (es.take b)]
    congr 1
    rw [List.take_take]
    simp only [show min a b = a by omega]
  rw [htake]
  simp only [emitted, List.flatMap_append, List.length_append]
  omega

end Gabbro.Core.Goal.M1
