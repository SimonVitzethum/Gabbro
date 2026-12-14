module
public import Core.Trusted.Proofs.K3.M1.Big.SegB2
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Act classification at program counter `10` of `p_big`: the data allocation. -/
theorem act_crypto10 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = 10)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[7]? = some (.alloc (.num 3) (.num 0) 0 0 0 false) := by
    rw [pBigS_cryptoWrap (show (3 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr 10 = some (.alloc 3 0 0 0 0 (fun _ => some (0, 1)) false) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | allocFail k sizeR label kind purpose layout exec hfail =>
    exfalso
    have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 ⟨by omega, by omega⟩
    obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
    obtain ⟨baseB, halignB, hdisjB, hfreeB, hfitB, hdurB⟩ :=
      allocBasis_exists (pw := h.pageWords) hSuppN
        (fun b cell hb hst => hSuppLive b cell hb hst)
        (fun p hp => by have h512 := hSuppSz p hp; omega)
        (by
          have hle1 : (2 * hSuppL.length + 2) * 512 ≤ 22 * 512 :=
            Nat.mul_le_mul (by omega) (le_refl 512)
          have hle2 : (22 : Nat) * 512 ≤ 32 * 512 :=
            Nat.mul_le_mul (by omega) (le_refl 512)
          have hle3 : (32 : Nat) * 512 ≤ 2 ^ 64 := by
            rw [show (32 : Nat) * 512 = 2 ^ 14 from rfl]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          exact le_trans hle1 (le_trans hle2 hle3)) hu.durRegion
    rcases hfail with h0 | hnone
    · exact absurd h0 (by omega)
    · rw [← hsize] at hdisjB hfitB hdurB
      exact hnone ⟨baseB, fun _ hmod => halignB (hsize ▸ hmod), hdisjB, hfreeB, hfitB, hdurB⟩
  | alloc k sizeR label kind purpose layout exec base hpos halign hdisj hfreebase hfit hdur =>
    have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 ⟨by omega, by omega⟩
    have hcells10 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0
        (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells b = upd u.ref.cells base (some { size :=
        (((u.ctl 0).atJoin (elaborateText p_big))).reg 0, owner := u.ref.dom 0, gen := (u.ref.cells
        base).elim 0 (fun cell0 => cell0.gen + 1), label := 0, kind := kindOf 0, purpose := 0, state :=
        .live, layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell10 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0
        (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells base = some { size := (((u.ctl 0).atJoin
        (elaborateText p_big))).reg 0, owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 =>
        cell0.gen + 1), label := 0, kind := kindOf 0, purpose := 0, state := .live, layout := fun _ => some
        (0, 1), exec := false } := by rw [hcells10, updAtSelf]
    have hcapkey := hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)
    obtain ⟨husablek, hwritek, cellk, hcellk, hkindk, hpurpk, hsizek⟩ := hcapkey
    obtain ⟨hheldk, cellk2, hcellk2, hlivek, hgenk⟩ := husablek
    have hcellkk : cellk2 = cellk := Option.some.inj (hcellk2.symm.trans hcellk)
    rw [hcellkk] at hcellk2 hlivek hgenk
    have hcapnonce := hu.capLive1.2.2.2.1 ⟨by omega, by omega⟩
    obtain ⟨husablen, hwriten, celln, hcelln, hkindn, hpurpn, hsizen⟩ := hcapnonce
    obtain ⟨hheldn, celln2, hcelln2, hliven, hgenn⟩ := husablen
    have hcellnn : celln2 = celln := Option.some.inj (hcelln2.symm.trans hcelln)
    rw [hcellnn] at hcelln2 hliven hgenn
    have hhlivekne : base ≠ ((u.ctl 0).cap 1).loc := by
      intro heq
      have hprem := hdisj ((u.ctl 0).cap 1).loc cellk hcellk (fun hs => by rw [hlivek] at hs; cases hs)
      rw [hsizek, hsize] at hprem
      rw [heq] at hprem
      rcases hprem with h | h
      · have hle : (512 : Nat) ≤ 0 := by
          rw [← Nat.add_le_add_iff_left (n := ((u.ctl 0).cap 1).loc)]
          exact h
        exact absurd (Nat.eq_zero_of_le_zero hle) (Nat.succ_ne_zero 511)
      · have hle : (512 : Nat) ≤ 0 := by
          rw [← Nat.add_le_add_iff_left (n := ((u.ctl 0).cap 1).loc)]
          exact h
        exact absurd (Nat.eq_zero_of_le_zero hle) (Nat.succ_ne_zero 511)
    have hbase3ne2 : base ≠ ((u.ctl 0).cap 2).loc := by
      intro heq
      have hprem := hdisj ((u.ctl 0).cap 2).loc celln hcelln (fun hs => by rw [hliven] at hs; cases hs)
      rw [hsizen, hsize] at hprem
      rw [heq] at hprem
      rcases hprem with h | h
      · have hle : (512 : Nat) ≤ 0 := by
          rw [← Nat.add_le_add_iff_left (n := ((u.ctl 0).cap 2).loc)]
          exact h
        exact absurd (Nat.eq_zero_of_le_zero hle) (Nat.succ_ne_zero 511)
      · have hle : (512 : Nat) ≤ 0 := by
          rw [← Nat.add_le_add_iff_left (n := ((u.ctl 0).cap 2).loc)]
          exact h
        exact absurd (Nat.eq_zero_of_le_zero hle) (Nat.succ_ne_zero 511)
    have hprem3 := hdisj ((u.ctl 0).cap 2).loc celln hcelln (fun hs => by rw [hliven] at hs; cases hs)
    rw [hsizen, hsize] at hprem3
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
        (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc = (u.ctl 0).pc + 1 := rfl
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText
        p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false)) (.tick 0 d rd), upd u.ctl 0 ((((u.ctl
        0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen
        + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab)), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigPhase
      repeat' apply And.intro
    · show ∀ c, u.ref.ended c = decide (c = 0 ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl
        0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc = 112)
      exact ended_convert hu.ended (by omega) (by omega)
    · show 3 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun
        cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
        0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc
      omega
    · show ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0
        => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0)
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 112
      omega
    · intro c' hc'
      change ((upd u.ctl 0 (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells
          base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin
          (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) c').pc = 3
      rw [updAtOther _ _ hc']
      exact hu.pcRange.2.2 c' hc'
    · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl
        0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 106
        then 0 else if ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
        (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 107 then 1 else 0) else 0
      exact dom_convert hu.dom (by omega) (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
        (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 7) := h
      exact absurd h2 (by omega)
    · intro h
      show ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0
          => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0)
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).reg 0 = 512
      exact hu.reg0.2.1 (by omega)
    · intro h
      have h2 : (107 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim
        0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (24 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim
        0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc ≤ 27 ∨ 31 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap
        3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells
        base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin
        (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 34 ∨ 41 ≤
        ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0
        => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0)
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab
        3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).pc ≤ 43 ∨ 47 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl
        0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0
        => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0)
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 50 ∨ 54 ≤ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl
        0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 57
        ∨ 61 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun
        cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc ≤ 63 ∨ 67 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap
        3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells
        base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin
        (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 69 ∨ 83 ≤
        ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0
        => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0)
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab
        3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).pc ≤ 88 ∨ 96 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl
        0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0
        => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0)
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 97) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (25 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim
        0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc ≤ 26 ∨ 32 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap
        3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells
        base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin
        (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 33 ∨
        ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0
        => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0)
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc = 42 ∨ 48 ≤ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl
        0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 49
        ∨ 55 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun
        cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc ≤ 56 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3
        ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).pc = 62 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl
        0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc = 68
        ∨ 84 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun
        cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc ≤ 86) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
        (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc = 73 ∨ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc = 77) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
        (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc = 4 ∨ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc = 105) := h
      exact absurd h2 (by omega)
    · intro _
      refine ⟨⟨?_, cellk, ?_, hlivek, hgenk⟩, hwritek, cellk, ?_, hkindk, hpurpk, hsizek⟩
      · show (((u.ctl 0).cap 1)) ∈ _ :: u.ref.held 0
        exact List.mem_cons_of_mem _ hheldk
      · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 0) 0
          d (fun _ => some (0, 1)) false)).cells (((u.ctl 0).cap 1)) = some cellk
        rw [hcells10, updAtOther _ _ Ne.symm hbase3ne1]
        exact hcellk
      · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 0) 0
          d (fun _ => some (0, 1)) false)).cells (((u.ctl 0).cap 1)) = some cellk
        rw [hcells10, updAtOther _ _ Ne.symm hbase3ne1]
        exact hcellk
    · intro _
      refine ⟨⟨?_, cellk, ?_, hlivek, hgenk⟩, hwritek, cellk, ?_, hkindk, hpurpk, hsizek⟩
      · show (((u.ctl 0).cap 1)) ∈ _ :: u.ref.held 0
        exact List.mem_cons_of_mem _ hheldk
      · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 0) 0
          d (fun _ => some (0, 1)) false)).cells (((u.ctl 0).cap 1)) = some cellk
        rw [hcells10, updAtOther _ _ Ne.symm hbase3ne1]
        exact hcellk
      · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 0) 0
          d (fun _ => some (0, 1)) false)).cells (((u.ctl 0).cap 1)) = some cellk
        rw [hcells10, updAtOther _ _ Ne.symm hbase3ne1]
        exact hcellk
    · intro h
      have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim
        0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc ≤ 88) := h
      exact absurd h2 (by omega)
    · intro _
      refine ⟨⟨?_, celln, ?_, hliven, hgenn⟩, hwriten, celln, ?_, hkindn, hpurpn, hsizen⟩
      · show (((u.ctl 0).cap 2)) ∈ _ :: u.ref.held 0
        exact List.mem_cons_of_mem _ hheldn
      · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 0) 0
          d (fun _ => some (0, 1)) false)).cells (((u.ctl 0).cap 2)) = some celln
        rw [hcells10, updAtOther _ _ Ne.symm hbase3ne2]
        exact hcelln
      · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 0) 0
          d (fun _ => some (0, 1)) false)).cells (((u.ctl 0).cap 2)) = some celln
        rw [hcells10, updAtOther _ _ Ne.symm hbase3ne2]
        exact hcelln
    · intro _
      refine ⟨⟨?_, _, ?_, rfl, rfl⟩, rfl, _, ?_, rfl, rfl, ?_⟩
      · show (⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩ : Cap) ∈
          (⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩ : Cap) ::
            u.ref.held 0
        exact List.mem_cons_self
      · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 0) 0
          d (fun _ => some (0, 1)) false)).cells base = _
        exact hnewcell10
      · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 0) 0
          d (fun _ => some (0, 1)) false)).cells base = _
        exact hnewcell10
      · show (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512
        exact hsize
    · intro h
      have h2 : (10 ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
          (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc ∧ (((((u.ctl 0).atJoin
          (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab)).pc ≤ 13) := h
      exact hu.capDistinct.1 (by omega)
    · intro _
      show ((u.ctl 0).cap 1).loc ≠ base
      exact Ne.symm hbase3ne1
    · intro _
      show ((u.ctl 0).cap 2).loc ≠ base
      exact Ne.symm hbase3ne2
    · intro h
      have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim
        0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).pc ≤ 87) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun
          cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc = 86) := h
      exact absurd h2 (by omega)
    · intro _
      show ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 0) 0
          d (fun _ => some (0, 1)) false))).word ((u.ctl 0).cap 2).loc = 0
      simp only [Step.apply]
      rw [if_neg (by omega)]
      exact hu.content.2 (Or.inl (by omega))
    · intro h
      have h2 : (103 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
          (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.askedCount (by omega)
    · intro h
      have h2 : (87 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
          (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).pc ≤ 89) := h
      exact absurd h2 (by omega)
    · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
        x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
              p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
              true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab).pc = 12 ∨ ((((u.ctl 0).atJoin (elaborateText
              p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
              true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab).pc = 13))
      exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
              p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
              true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab).pc = 12 ∨ ((((u.ctl 0).atJoin (elaborateText
              p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
              true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab).pc = 13 ∨ ((((u.ctl 0).atJoin (elaborateText
              p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
              true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab).pc = 97))
      exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ ((((u.ctl 0).atJoin (elaborateText
              p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
              true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 0) (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab).pc = 97)
      exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun
          cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 99) := h
      exact hu.ticketLocks.1 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun
          cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc ≤ 99) := h
      exact hu.ticketLocks.2.1 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun
          cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc = 100) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (101 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
          (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun
          cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 0) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).pc = 101) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.ticketLocks.2.2.2.2.2 (by omega)
    refine ⟨?_, fun st hst => by cases hst⟩
    exact inv_allocStep hu rfl rfl hsize rfl (Or.inl ⟨rfl, rfl⟩) (fun _ => rfl) rfl
      hdisj hfreebase hfit hphase
    simp only [Option.some.injEq] at hst
    subst hst
    exact (inv_allocStep hu rfl rfl hsize rfl (Or.inl ⟨rfl, rfl⟩) (fun _ => rfl) rfl
      hdisj hfreebase hfit hphase).2
end Gabbro.Core.Goal.M1
