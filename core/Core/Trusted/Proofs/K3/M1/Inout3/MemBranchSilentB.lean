module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemRunsB
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The branch and failure-jump cases of the silent step of the B thread classification
  for `p_mem` (assignment K3-W2b, split from `MemThreadSilentB.lean`): the branch on
  the allocation status register `8` opens its label `0` on the control and goes to
  the value constants on success or falls through to the failure jump, which goes to
  the send loop with the empty handle.
-/
theorem thread_mem_silent_branch {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {hw : Hw} {c : Ctx}
    {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} {dm w : Nat}
    (ht : MemBInv base t) (ht2 : t.pc ≤ base + 1 → t.cap 1 = noHandle)
    (hinstr : (t.pc = base + 2 ∧ ins = .branch 8 (base + 4)) ∨
      (t.pc = base + 3 ∧ ins = .jump (base + 9)))
    (hs : Silent x hw.hash c (nextIndex x evs) (t.atJoin (M.code txt).joinAt) ins t')
    {hdm : x.DomainAt c (nextIndex x evs) dm}
    {hown : t.owed = none} {hins : (M.code txt).instr t.pc = some ins} :
    MemBInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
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
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := hinstr
    · cases hs with
      | @branchTaken r0 k0 hne =>
        have hsucc : MemBInv base
            { ((t.atJoin (M.code txt).joinAt).branched 8 (base + 4)) with
              owed := some ⟨.branch 8 (base + 4), t.view (.branch 8 (base + 4)),
                t.touchOf ((t.atJoin (M.code txt).joinAt).branched 8 (base + 4))
                  (.branch 8 (base + 4)), hw.timingCell dm, w, false⟩ } := by
          refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, ?_, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩, ?_, ?_, ?_,
            ?_, ?_, hreg4, ?_, ?_⟩
          · intro e he
            change e ∈ (((t.atJoin (M.code txt).joinAt).lab 8 |||
                (((t.atJoin (M.code txt).joinAt).ctl.find?
                  fun e => e.2 == (t.atJoin (M.code txt).joinAt).pc).map Prod.fst).getD 0,
                (t.atJoin (M.code txt).joinAt).pc) ::
              (t.atJoin (M.code txt).joinAt).ctl.filter
                (fun e => e.2 != (t.atJoin (M.code txt).joinAt).pc)) at he
            simp only [List.mem_cons, List.mem_filter] at he
            rcases he with rfl | ⟨he1, -⟩
            · show (t.atJoin (M.code txt).joinAt).lab 8 |||
                (((t.atJoin (M.code txt).joinAt).ctl.find?
                  fun e => e.2 == (t.atJoin (M.code txt).joinAt).pc).map Prod.fst).getD 0 = 0
              have hlab8 : (t.atJoin (M.code txt).joinAt).lab 8 = 0 :=
                hlab 8 (by omega)
              rw [hlab8]
              cases hf : (t.atJoin (M.code txt).joinAt).ctl.find?
                  (fun e => e.2 == (t.atJoin (M.code txt).joinAt).pc) with
              | none =>
                simp only [Option.map_none, Option.getD_none]
                exact joinLabel_zero_zero
              | some f =>
                have hfmem : f ∈ (t.atJoin (M.code txt).joinAt).ctl :=
                  List.mem_of_find?_eq_some hf
                have hf1 : f.1 = 0 := hctlA f hfmem
                simp only [Option.map_some, Option.getD_some, hf1]
                exact joinLabel_zero_zero
            · exact hctlA e he1
          · intro hbad
            have h1 : base + 4 = base := hbad
            omega
          · intro _
            exact hreg0ge (by omega)
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad | hbad
            · have h1 : base + 4 = base := hbad
              omega
            · have h1 : base + 4 = base + 1 := hbad
              omega
            · have h1 : base + 4 = base + 2 := hbad
              omega
            · have h1 : base + 4 = base + 3 := hbad
              omega
          · intro hle
            obtain ⟨hle1, -⟩ := hle
            have h1 : base + 5 ≤ base + 4 := hle1
            omega
          · intro _
            exact hreg3le (by omega)
          · intro _
            rcases hcapge (by omega) with hs | hf
            · exact Or.inl hs
            · exact (hne hf.2.1).elim
          · intro hbad
            exfalso
            rcases hbad with hbad | hbad | hbad
            · have h1 : base + 4 = base + 8 := hbad
              omega
            · have h1 : base + 4 = base + 9 := hbad
              omega
            · have h1 : base + 4 = base + 10 := hbad
              omega
        refine ⟨hsucc, ?_, rfl⟩
        · intro hle
          have h1 : base + 4 ≤ base + 1 := hle
          omega
      | @branchNext r0 k0 heq =>
        have hsucc : MemBInv base
            { ((t.atJoin (M.code txt).joinAt).branched 8
                ((t.atJoin (M.code txt).joinAt).pc + 1)) with
              owed := some ⟨.branch 8 (base + 4), t.view (.branch 8 (base + 4)),
                t.touchOf ((t.atJoin (M.code txt).joinAt).branched 8
                    ((t.atJoin (M.code txt).joinAt).pc + 1))
                  (.branch 8 (base + 4)), hw.timingCell dm, w, false⟩ } := by
          refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, ?_, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by
              show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 3
              rw [(RefAB.ctl_atJoin_fields_gen (M.code txt)).1]
              omega)⟩))⟩, ?_, ?_, ?_, ?_, ?_, hreg4, ?_, ?_⟩
          · intro e he
            change e ∈ (((t.atJoin (M.code txt).joinAt).lab 8 |||
                (((t.atJoin (M.code txt).joinAt).ctl.find?
                  fun e => e.2 == (t.atJoin (M.code txt).joinAt).pc).map Prod.fst).getD 0,
                (t.atJoin (M.code txt).joinAt).pc) ::
              (t.atJoin (M.code txt).joinAt).ctl.filter
                (fun e => e.2 != (t.atJoin (M.code txt).joinAt).pc)) at he
            simp only [List.mem_cons, List.mem_filter] at he
            rcases he with rfl | ⟨he1, -⟩
            · show (t.atJoin (M.code txt).joinAt).lab 8 |||
                (((t.atJoin (M.code txt).joinAt).ctl.find?
                  fun e => e.2 == (t.atJoin (M.code txt).joinAt).pc).map Prod.fst).getD 0 = 0
              have hlab8 : (t.atJoin (M.code txt).joinAt).lab 8 = 0 :=
                hlab 8 (by omega)
              rw [hlab8]
              cases hf : (t.atJoin (M.code txt).joinAt).ctl.find?
                  (fun e => e.2 == (t.atJoin (M.code txt).joinAt).pc) with
              | none =>
                simp only [Option.map_none, Option.getD_none]
                exact joinLabel_zero_zero
              | some f =>
                have hfmem : f ∈ (t.atJoin (M.code txt).joinAt).ctl :=
                  List.mem_of_find?_eq_some hf
                have hf1 : f.1 = 0 := hctlA f hfmem
                simp only [Option.map_some, Option.getD_some, hf1]
                exact joinLabel_zero_zero
            · exact hctlA e he1
          · intro hbad
            have h1 : (t.atJoin (M.code txt).joinAt).pc + 1 = base := hbad
            rw [(RefAB.ctl_atJoin_fields_gen (M.code txt)).1] at h1
            omega
          · intro _
            exact hreg0ge (by omega)
          · intro _
            show (t.atJoin (M.code txt).joinAt).reg 2 = 0
            exact hreg2le (Or.inr (Or.inr (Or.inl hpc)))
          · intro hle
            obtain ⟨hle1, -⟩ := hle
            have h1 : base + 5 ≤ (t.atJoin (M.code txt).joinAt).pc + 1 := hle1
            rw [(RefAB.ctl_atJoin_fields_gen (M.code txt)).1] at h1
            omega
          · intro _
            exact hreg3le (by omega)
          · intro _
            rcases hcapge (by omega) with hs | hf
            · exfalso
              have h1 : t.reg 8 = 1 := hs.2.2.1
              have h2 : t.reg 8 = 0 := heq
              omega
            · exact Or.inr ⟨hf.1, hf.2.1, Or.inr (Or.inl (by
                show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 3
                rw [(RefAB.ctl_atJoin_fields_gen (M.code txt)).1]
                omega))⟩
          · intro hbad
            exfalso
            have h2 : (t.atJoin (M.code txt).joinAt).pc + 1 = base + 8 ∨
                (t.atJoin (M.code txt).joinAt).pc + 1 = base + 9 ∨
                (t.atJoin (M.code txt).joinAt).pc + 1 = base + 10 := hbad
            rw [(RefAB.ctl_atJoin_fields_gen (M.code txt)).1] at h2
            omega
        refine ⟨hsucc, ?_, rfl⟩
        · intro hle
          have h1 : (t.atJoin (M.code txt).joinAt).pc + 1 ≤ base + 1 := hle
          rw [(RefAB.ctl_atJoin_fields_gen (M.code txt)).1] at h1
          omega
    · cases hs with
      | @jump k0 =>
        have hsucc : MemBInv base
            { { (t.atJoin (M.code txt).joinAt) with pc := base + 9 } with
              owed := some ⟨.jump (base + 9), t.view (.jump (base + 9)),
                t.touchOf ({ (t.atJoin (M.code txt).joinAt) with pc := base + 9 })
                  (.jump (base + 9)), hw.timingCell dm, w, false⟩ } := by
          refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctlA, hcap,
            Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩, ?_, ?_, ?_,
            ?_, ?_, hreg4, ?_, ?_⟩
          · intro hbad
            have h1 : base + 9 = base := hbad
            omega
          · intro _
            exact hreg0ge (by omega)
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
            show (t.atJoin (M.code txt).joinAt).reg 3 < 2 ^ 64
            rw [show (t.atJoin (M.code txt).joinAt).reg 3 = 0 from
              hreg3le (by omega)]
            omega
        refine ⟨hsucc, ?_, rfl⟩
        · intro hle
          have h1 : base + 9 ≤ base + 1 := hle
          omega
    · cases hs with

end Gabbro.Core.Goal.M1.Inout
