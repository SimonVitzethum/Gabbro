module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemRunsB
public import Core.Trusted.Proofs.K3.M1.Inout3.MemBranchSilentB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The silent step of the B thread classification for `p_mem` (assignment K3-W2b,
  extracted from `MemThreadB.lean`): a constant, arithmetic or jump instruction
  leaves the invariant with the next instruction owed.
-/

/-- Silent step of the `p_mem` thread classification. -/
theorem thread_mem_silent {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {hw : Hw} {c : Ctx}
    {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} {dm w : Nat}
    (hown : t.owed = none) (hins : (M.code txt).instr t.pc = some ins)
    (hs : Silent x hw.hash c (nextIndex x evs) (t.atJoin (M.code txt).joinAt) ins t')
    (hdm : x.DomainAt c (nextIndex x evs) dm)
    (ht : MemBInv base t) (ht2 : t.pc ≤ base + 1 → t.cap 1 = noHandle)
    : MemBInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } ∧
      ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ }.pc ≤ base + 1 →
        ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).cap 1 = noHandle) ∧
      ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ }).cap 1 = t.cap 1 := by
  obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
  obtain ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩ := hregp
  have hctlA : ∀ e ∈ (t.atJoin (M.code txt).joinAt).ctl, e.1 = 0 :=
    fun e he => hctl e (List.mem_filter.mp he).1
  have hctlLabA : (t.atJoin (M.code txt).joinAt).ctlLab = 0 :=
    bCtlLab_eq_zero hctlA
  rcases howed with ⟨-, hpcDisj⟩ | ⟨p0, h0, hcorr⟩
  · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
      ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
      ⟨hpc, rfl⟩) := F.instrCases _ _ hins
    · cases hs with
      | @const r0 v0 =>
        have hsucc : MemBInv base
            { (((t.atJoin (M.code txt).joinAt).put 0 512
                ((t.atJoin (M.code txt).joinAt).ctlLab)).next) with
              owed := some ⟨.const 0 512, t.view (.const 0 512),
                t.touchOf (((t.atJoin (M.code txt).joinAt).put 0 512
                  ((t.atJoin (M.code txt).joinAt).ctlLab)).next) (.const 0 512),
                hw.timingCell dm, w, false⟩ } := by
          refine ⟨?_, ?_, hcapLab, hmsgLab, hmsg, hctlA, hcap,
            Or.inr ⟨_, rfl, Or.inl ⟨rfl, by
              show t.pc + 1 = base + 1
              omega⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            show (if r = 0 then ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).lab r) = 0
            by_cases hr0 : r = 0
            · subst hr0
              rw [if_pos rfl]
              exact hctlLabA
            · rw [if_neg hr0]
              exact hlab r hr
          · intro r
            show (if r = 0 then false
              else (t.atJoin (M.code txt).joinAt).rel r) = false
            by_cases hr0 : r = 0
            · subst hr0
              rw [if_pos rfl]
            · rw [if_neg hr0]
              exact hrel r
          · intro hbad
            exfalso
            have h1 : t.pc + 1 = base := hbad
            rw [hpc] at h1
            omega
          · intro _
            show (if 0 = 0 then 512 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 0) = 512
            rw [if_pos rfl]
            exact Nat.mod_eq_of_lt (by omega)
          · intro _
            show (if 2 = 0 then 512 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 2) = 0
            rw [if_neg (by omega)]
            exact (hpcbase hpc).2.1
          · intro hle
            obtain ⟨hle1, -⟩ := hle
            have h1 : base + 5 ≤ t.pc + 1 := hle1
            omega
          · intro _
            show (if 3 = 0 then 512 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 3) = 0
            rw [if_neg (by omega)]
            exact (hpcbase hpc).2.2.1
          · show (if 4 = 0 then 512 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 4) = 0
            rw [if_neg (by omega)]
            exact hreg4
          · intro hle
            exfalso
            have h1 : base + 2 ≤ t.pc + 1 := hle
            omega
          · intro hbad
            rcases hbad with hbad | hbad | hbad
            · have h1 : t.pc + 1 = base + 8 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 9 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 10 := hbad
              rw [hpc] at h1
              omega
        refine ⟨hsucc, ?_, rfl⟩
        · intro _
          exact ht2 (by omega)
    · cases hs
    · exact thread_mem_silent_branch F
        (⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, Or.inl ⟨hown, hpcDisj⟩, ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩⟩ : MemBInv base t)
        ht2 (Or.inl ⟨hpc, rfl⟩) hs hdm hown hins
    · exact thread_mem_silent_branch F
        (⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, Or.inl ⟨hown, hpcDisj⟩, ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩⟩ : MemBInv base t)
        ht2 (Or.inr ⟨hpc, rfl⟩) hs hdm hown hins
    · cases hs with
      | @const r0 v0 =>
        have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
        have hsucc : MemBInv base
            { (((t.atJoin (M.code txt).joinAt).put 2 7
                ((t.atJoin (M.code txt).joinAt).ctlLab)).next) with
              owed := some ⟨.const 2 7, t.view (.const 2 7),
                t.touchOf (((t.atJoin (M.code txt).joinAt).put 2 7
                  ((t.atJoin (M.code txt).joinAt).ctlLab)).next) (.const 2 7),
                hw.timingCell dm, w, false⟩ } := by
          refine ⟨?_, ?_, hcapLab, hmsgLab, hmsg, hctlA, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
              show t.pc + 1 = base + 5
              omega⟩))))⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            show (if r = 2 then ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).lab r) = 0
            by_cases hr2 : r = 2
            · subst hr2
              rw [if_pos rfl]
              exact hctlLabA
            · rw [if_neg hr2]
              exact hlab r hr
          · intro r
            show (if r = 2 then false
              else (t.atJoin (M.code txt).joinAt).rel r) = false
            by_cases hr2 : r = 2
            · subst hr2
              rw [if_pos rfl]
            · rw [if_neg hr2]
              exact hrel r
          · intro hbad
            exfalso
            have h1 : t.pc + 1 = base := hbad
            rw [hpc] at h1
            omega
          · intro _
            show (if 0 = 2 then 7 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 0) = 512
            rw [if_neg (by omega)]
            exact hreg0A
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad | hbad
            · have h1 : t.pc + 1 = base := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 1 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 2 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 3 := hbad
              rw [hpc] at h1
              omega
          · intro _
            show (if 2 = 2 then 7 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 2) = 7
            rw [if_pos rfl]
            exact Nat.mod_eq_of_lt (by omega)
          · intro _
            show (if 3 = 2 then 7 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 3) = 0
            rw [if_neg (by omega)]
            exact hreg3le (by omega)
          · show (if 4 = 2 then 7 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 4) = 0
            rw [if_neg (by omega)]
            exact hreg4
          · intro _
            rcases hcapge (by omega) with hs | hf
            · exact Or.inl hs
            · exfalso
              rcases hf.2.2 with hdisj | hdisj | hdisj | hdisj <;> omega
          · intro hbad
            rcases hbad with hbad | hbad | hbad
            · have h1 : t.pc + 1 = base + 8 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 9 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 10 := hbad
              rw [hpc] at h1
              omega
        refine ⟨hsucc, ?_, rfl⟩
        · intro hle
          exfalso
          have h1 : t.pc + 1 ≤ base + 1 := hle
          omega
    · cases hs with
      | @const r0 v0 =>
        have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
        have hreg2A : (t.atJoin (M.code txt).joinAt).reg 2 = 7 :=
          hreg2ge ⟨by omega, by omega⟩
        have hsucc : MemBInv base
            { (((t.atJoin (M.code txt).joinAt).put 4 0
                ((t.atJoin (M.code txt).joinAt).ctlLab)).next) with
              owed := some ⟨.const 4 0, t.view (.const 4 0),
                t.touchOf (((t.atJoin (M.code txt).joinAt).put 4 0
                  ((t.atJoin (M.code txt).joinAt).ctlLab)).next) (.const 4 0),
                hw.timingCell dm, w, false⟩ } := by
          refine ⟨?_, ?_, hcapLab, hmsgLab, hmsg, hctlA, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
              show t.pc + 1 = base + 6
              omega⟩)))))⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            show (if r = 4 then ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).lab r) = 0
            by_cases hr4 : r = 4
            · subst hr4
              rw [if_pos rfl]
              exact hctlLabA
            · rw [if_neg hr4]
              exact hlab r hr
          · intro r
            show (if r = 4 then false
              else (t.atJoin (M.code txt).joinAt).rel r) = false
            by_cases hr4 : r = 4
            · subst hr4
              rw [if_pos rfl]
            · rw [if_neg hr4]
              exact hrel r
          · intro hbad
            exfalso
            have h1 : t.pc + 1 = base := hbad
            rw [hpc] at h1
            omega
          · intro _
            show (if 0 = 4 then 0 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 0) = 512
            rw [if_neg (by omega)]
            exact hreg0A
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad | hbad
            · have h1 : t.pc + 1 = base := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 1 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 2 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 3 := hbad
              rw [hpc] at h1
              omega
          · intro _
            show (if 2 = 4 then 0 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 2) = 7
            rw [if_neg (by omega)]
            exact hreg2A
          · intro _
            show (if 3 = 4 then 0 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 3) = 0
            rw [if_neg (by omega)]
            exact hreg3le (by omega)
          · show (if 4 = 4 then 0 % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 4) = 0
            rw [if_pos rfl]
            simp only [Nat.zero_mod]
          · intro _
            rcases hcapge (by omega) with hs | hf
            · exact Or.inl hs
            · exfalso
              rcases hf.2.2 with hdisj | hdisj | hdisj | hdisj <;> omega
          · intro hbad
            rcases hbad with hbad | hbad | hbad
            · have h1 : t.pc + 1 = base + 8 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 9 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 10 := hbad
              rw [hpc] at h1
              omega
        refine ⟨hsucc, ?_, rfl⟩
        · intro hle
          exfalso
          have h1 : t.pc + 1 ≤ base + 1 := hle
          omega
    · cases hs
    · cases hs
    · cases hs with
      | @arith o r0 a0 b0 =>
        have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
        have hreg2A : (t.atJoin (M.code txt).joinAt).reg 2 = 7 :=
          hreg2ge ⟨by omega, by omega⟩
        have hsucc : MemBInv base
            { (((t.atJoin (M.code txt).joinAt).put 3
                (ArithOp.eval .add ((t.atJoin (M.code txt).joinAt).reg 3)
                  ((t.atJoin (M.code txt).joinAt).reg 2))
                (joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 3)
                  ((t.atJoin (M.code txt).joinAt).lab 2))
                  ((t.atJoin (M.code txt).joinAt).ctlLab))).next) with
              owed := some ⟨.arith .add 3 3 2, t.view (.arith .add 3 3 2),
                t.touchOf (((t.atJoin (M.code txt).joinAt).put 3
                  (ArithOp.eval .add ((t.atJoin (M.code txt).joinAt).reg 3)
                    ((t.atJoin (M.code txt).joinAt).reg 2))
                  (joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 3)
                    ((t.atJoin (M.code txt).joinAt).lab 2))
                    ((t.atJoin (M.code txt).joinAt).ctlLab))).next)
                  (.arith .add 3 3 2),
                hw.timingCell dm, w, false⟩ } := by
          refine ⟨?_, ?_, hcapLab, hmsgLab, hmsg, hctlA, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, by
                show t.pc + 1 = base + 9
                omega⟩))))))))⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            show (if r = 3 then joinLabel (joinLabel
                ((t.atJoin (M.code txt).joinAt).lab 3)
                ((t.atJoin (M.code txt).joinAt).lab 2))
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).lab r) = 0
            rw [if_neg hr]
            exact hlab r hr
          · intro r
            show (if r = 3 then false
              else (t.atJoin (M.code txt).joinAt).rel r) = false
            by_cases hr3 : r = 3
            · subst hr3
              rw [if_pos rfl]
            · rw [if_neg hr3]
              exact hrel r
          · intro hbad
            exfalso
            have h1 : t.pc + 1 = base := hbad
            rw [hpc] at h1
            omega
          · intro _
            show (if 0 = 3 then (ArithOp.eval .add
                ((t.atJoin (M.code txt).joinAt).reg 3)
                ((t.atJoin (M.code txt).joinAt).reg 2)) % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 0) = 512
            rw [if_neg (by omega)]
            exact hreg0A
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad | hbad
            · have h1 : t.pc + 1 = base := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 1 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 2 := hbad
              rw [hpc] at h1
              omega
            · have h1 : t.pc + 1 = base + 3 := hbad
              rw [hpc] at h1
              omega
          · intro _
            show (if 2 = 3 then (ArithOp.eval .add
                ((t.atJoin (M.code txt).joinAt).reg 3)
                ((t.atJoin (M.code txt).joinAt).reg 2)) % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 2) = 7
            rw [if_neg (by omega)]
            exact hreg2A
          · intro hle
            exfalso
            have h1 : t.pc + 1 ≤ base + 7 := hle
            omega
          · show (if 4 = 3 then (ArithOp.eval .add
              ((t.atJoin (M.code txt).joinAt).reg 3)
              ((t.atJoin (M.code txt).joinAt).reg 2)) % 2 ^ 64
            else (t.atJoin (M.code txt).joinAt).reg 4) = 0
            rw [if_neg (by omega)]
            exact hreg4
          · intro _
            rcases hcapge (by omega) with hs | hf
            · exact Or.inl hs
            · exfalso
              rcases hf.2.2 with hdisj | hdisj | hdisj | hdisj <;> omega
          · intro _
            show (if 3 = 3 then (ArithOp.eval .add
                ((t.atJoin (M.code txt).joinAt).reg 3)
                ((t.atJoin (M.code txt).joinAt).reg 2)) % 2 ^ 64
              else (t.atJoin (M.code txt).joinAt).reg 3) < 2 ^ 64
            rw [if_pos rfl]
            exact Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64)
        refine ⟨hsucc, ?_, rfl⟩
        · intro hle
          exfalso
          have h1 : t.pc + 1 ≤ base + 1 := hle
          omega
    · cases hs
    · cases hs with
      | @jump k0 =>
        have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
        have hsucc : MemBInv base
            { { (t.atJoin (M.code txt).joinAt) with pc := base + 9 } with
              owed := some ⟨.jump (base + 9), t.view (.jump (base + 9)),
                t.touchOf ({ (t.atJoin (M.code txt).joinAt) with pc := base + 9 })
                  (.jump (base + 9)), hw.timingCell dm, w, false⟩ } := by
          refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctlA, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩, ?_, ?_, ?_,
            ?_, ?_, hreg4, ?_, ?_⟩
          · intro hbad
            exfalso
            have h1 : base + 9 = base := hbad
            omega
          · intro _
            exact hreg0A
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad | hbad
            · have h1 : base + 9 = base := hbad
              omega
            · have h1 : base + 9 = base + 1 := hbad
              omega
            · have h1 : base + 9 = base + 2 := hbad
              omega
            · have h1 : base + 9 = base + 3 := hbad
              omega
          · intro hle
            obtain ⟨-, hle2⟩ := hle
            have h1 : base + 9 ≤ base + 8 := hle2
            omega
          · intro hle
            have h1 : base + 9 ≤ base + 7 := hle
            omega
          · intro _
            rcases hcapge (by omega) with hs | hf
            · exact Or.inl hs
            · exact Or.inr ⟨hf.1, hf.2.1, Or.inr (Or.inr (Or.inl rfl))⟩
          · intro _
            exact hreg3lt (Or.inr (Or.inr hpc))
        refine ⟨hsucc, ?_, rfl⟩
        · intro hle
          exfalso
          have h1 : base + 9 ≤ base + 1 := hle
          omega
  · rw [h0] at hown
    cases hown

end Gabbro.Core.Goal.M1.Inout
