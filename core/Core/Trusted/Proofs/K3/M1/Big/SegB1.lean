module

public import Core.Trusted.Proofs.K3.M1.Big.SegHelp3

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Act classification of the cryptographic segment of `p_big` (assignment K3-W3), first
  part: the constant at `7` and the three allocations at `8`, `9` and `10`, establishing
  the key, nonce and data handles in turn; the nonce word is zeroed by its allocation.
-/

/-- Act classification at program counter `7` of `p_big`: the size constant. -/
theorem act_crypto7 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = 7)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[4]? = some (.const (.num 0) 512) := by
    rw [pBigS_cryptoWrap (show (0 : Nat) < 9 by omega)]
    rfl
  have hi : (elaborateText p_big).instr 7 = some (.const 0 512) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big)).set 0 512
      (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_eq_zero_of_all_zero
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
      (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next).pc
    omega
  · unfold PBigPhase
    repeat' apply And.intro
    · show ∀ c, u.ref.ended c = decide (c = 0 ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0
        512 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next).pc = 112)
      exact ended_convert hu.ended (by omega) (by omega)
    · show 3 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc
      omega
    · show ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 112
      omega
    · intro c' hc'
      change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next) c').pc = 3
      rw [updAtOther _ _ hc']
      exact hu.pcRange.2.2 c' hc'
    · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).set 0
          512 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next).pc ≤ 106 then 0
        else if ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next).pc ≤ 107 then 1 else 0) else 0
      exact dom_convert hu.dom (by omega) (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 7) := h
      exact absurd h2 (by omega)
    · intro h
      show ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.reg 0 = 512
      change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 0 (512 % 2 ^ 64) 0 = 512
      rw [updAtSelf]
      exact mod_two_pow64_512
    · intro h
      have h2 : (107 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (24 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 27) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (25 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 26) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 73 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 77) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 4 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 105) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 18 ∨
          (23 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 27)) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((9 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 13) ∨
        (94 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 97)) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 88) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 14) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 15) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 13) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 13) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 14) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 87) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 86) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 10 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 11) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (103 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.askedCount (by omega)
    · intro h
      have h2 : (87 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 89) := h
      exact absurd h2 (by omega)
    · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
        x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 12 ∨
            ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 13))
      exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 12 ∨
            ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 13 ∨
            ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 97))
      exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 97)
      exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 99) := h
      exact hu.ticketLocks.1 (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ 99) := h
      exact hu.ticketLocks.2.1 (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 100) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (101 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 101) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.ticketLocks.2.2.2.2.2 (by omega)

/-- Act classification at program counter `8` of `p_big`: the key allocation. -/
theorem act_crypto8 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = 8)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[5]? = some (.alloc (.num 1) (.num 0) 0 1 3 false) := by
    rw [pBigS_cryptoWrap (show (1 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr 8 =
      some (.alloc 1 0 0 1 3 (fun _ => some (0, 1)) false) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | alloc k sizeR label kind purpose layout exec base hpos halign hdisj hfreebase hfit hdur =>
    have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 :=
      hu.reg0.2.1 ⟨by omega, by omega⟩
    have hnewcell : (Step.apply u.ref
        (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big))).reg 0) 0 (kindOf 1) 3 d
          (fun _ => some (0, 1)) false)).cells base =
        some { size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0, owner := u.ref.dom 0,
          gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), label := 0,
          kind := kindOf 1, purpose := 3, state := .live, layout := fun _ => some (0, 1),
          exec := false } := by
      show upd u.ref.cells base (some { size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 1, purpose := 3, state := .live,
          layout := fun _ => some (0, 1), exec := false }) base =
        some { size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0, owner := u.ref.dom 0,
          gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), label := 0,
          kind := kindOf 1, purpose := 3, state := .live, layout := fun _ => some (0, 1),
          exec := false }
      rw [updAtSelf]
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
        ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc = (u.ctl 0).pc + 1 := rfl
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref
        (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big))).reg 0) 0 (kindOf 1) 3 d
          (fun _ => some (0, 1)) false)) (.tick 0 d rd),
      upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
        ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigPhase
      repeat' apply And.intro
      · show ∀ c, u.ref.ended c = decide (c = 0 ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc = 112)
        exact ended_convert hu.ended (by omega) (by omega)
      · show 3 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc
        omega
      · show ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc ≤ 112
        omega
      · intro c' hc'
        change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
          ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
          (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) c').pc = 3
        rw [updAtOther _ _ hc']
        exact hu.pcRange.2.2 c' hc'
      · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
              ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
              (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
                (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc ≤ 106 then 0
            else if ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
              ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
              (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
                (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc ≤ 107 then 1 else 0) else 0
        exact dom_convert hu.dom (by omega) (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc ≤ 7) := h
        exact absurd h2 (by omega)
      · intro h
        show ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).reg 0 = 512
        exact hu.reg0.2.1 (by omega)
      · intro h
        have h2 : (107 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc) := h
        exact absurd h2 (by omega)
      · intro h
        exact absurd (show (24 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ≤ 27 ∨ _) from h) (by omega)
      · intro h
        exact absurd (show (25 ≤ ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc ∧ _) from h) (by omega)
      · intro h
        exact absurd (show (((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 73 ∨ _) from h) (by omega)
      · intro h
        exact absurd (show (((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 4 ∨ _) from h) (by omega)
      · intro h
        exact absurd (show (((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 18 ∨ _) from h) (by omega)
      · intro _
        refine ⟨⟨?_, _, ?_, rfl, rfl⟩, rfl, _, ?_, rfl, rfl, ?_⟩
        · show (⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩ : Cap) ∈
            (⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩ : Cap) ::
              u.ref.held 0
          exact List.mem_cons_self
        · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big))).reg 0) 0
              (kindOf 1) 3 d (fun _ => some (0, 1)) false)).cells base = _
          exact hnewcell
        · show (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText p_big))).reg 0) 0
              (kindOf 1) 3 d (fun _ => some (0, 1)) false)).cells base = _
          exact hnewcell
        · show (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512
          exact hsize
      · intro h
        exact absurd (show (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ∧ _) from h) (by omega)
      · intro h
        exact absurd (show (10 ≤ ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ∧ _) from h) (by omega)
      · intro h
        exact absurd (show (11 ≤ ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ∧ _) from h) (by omega)
      · intro h
        exact absurd (show (10 ≤ ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ∧ _) from h) (by omega)
      · intro h
        exact absurd (show (11 ≤ ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ∧ _) from h) (by omega)
      · intro h
        exact absurd (show (11 ≤ ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ∧ _) from h) (by omega)
      · intro h
        exact absurd (show (82 ≤ ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ∧ _) from h) (by omega)
      · intro h
        exact absurd (show (((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 86) from h) (by omega)
      · intro h
        exact absurd (show (((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 10 ∨ _) from h) (by omega)
      · intro h
        have h2 : (103 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc) := h
        exact absurd h2 (by omega)
      · intro h
        exact hu.askedCount (by omega)
      · intro h
        have h2 : (87 ≤ ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ∧
          ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ≤ 89) := h
        exact absurd h2 (by omega)
      · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
          x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
              (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
                ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
                (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
                  (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc = 12 ∨
              ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
                ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
                (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
                  (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 13))
        exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
          x.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
              (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
                ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
                (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
                  (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc = 12 ∨
              ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
                ⟨base, (u.redo).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
                (joinLabel (((u.ctl 0).atJoin (elaborateText p_big))).lab 0
                  (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 13 ∨
              ((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
                ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
                (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
                  (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 97))
        exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
          x.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
              (((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
                ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
                (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
                  (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 97)
        exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ≤ 99) := h
        exact hu.ticketLocks.1 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc ≤ 99) := h
        exact hu.ticketLocks.2.1 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 100) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (101 ≤ ((((u.ctl 0).atJoin (eliminateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).pc) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (eliminateText p_big))).lab 0
              (((u.ctl 0).atJoin (eliminateText p_big))).ctlLab)).pc = 101) := h
        exact absurd h2 (by omega)
      · intro h
        exact hu.ticketLocks.2.2.2.2.2 (by omega)
    refine ⟨inv_allocStep hu rfl rfl hsize rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ => rfl) rfl
      hdisj hfreebase hfit hphase, fun st hst => ?_⟩
    simp only [Option.some.injEq] at hst
    subst hst
    exact (inv_allocStep hu rfl rfl hsize rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ => rfl) rfl
      hdisj hfreebase hfit hphase).2


end Gabbro.Core.Goal.M1
