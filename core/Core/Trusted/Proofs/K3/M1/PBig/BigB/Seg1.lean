module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Facts

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the branch segment and the first part of the
  cryptographic segment of `p_big` over machine B (assignment K3-BB1, step 2):
  at each address the silent and emitting obligations of `Gen.lean` for the
  instruction standing there, from the pc-indexed facts. The branch at
  `pBigBase + 1` reads register `5`, which the constant before it sets to `1`,
  so it is always taken to `pBigBase + 3`; the cryptographic segment allocates
  its key cell with a status branch: success falls through to the nonce
  allocation, failure jumps to the next segment without using the handle.
-/

/-- Packaging a successor control with its instruction and facts as a B invariant. -/
theorem bInv_succ {code : Code} {F : Nat → TCtl → Prop} {u : TCtl} {ins : Instr}
    (hex : code.instr u.pc = some ins) (hf : F u.pc u) : BInv code F u :=
  ⟨ins, hex, hf⟩

/-- Obligation at `pBigBase + 0`: `const 5 1`. -/
theorem obl_b0 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 0)
    (hins : (M.code p_big).instr t.pc = some (.const 5 1)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.const 5 1) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.const 5 1) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @const r0 v0 =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_put_next (pc := t.pc) htA rfl (Or.inr hctlLabA)
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
        show (if (6 : Nat) = 5 then 1 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 6) < 2 ^ 64
        rw [if_neg (by omega)]
        exact hrel6A.2 (by omega)
      · intro h
        show (if (0 : Nat) = 5 then 1 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 0) = 0
        rw [if_neg (by omega)]
        exact h0zA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        show (if (5 : Nat) = 5 then 1 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 5) = 1
        rw [if_pos rfl]
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 1`: `branch 5 (pBigBase + 3)`. -/
theorem obl_b1 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 1)
    (hins : (M.code p_big).instr t.pc = some (.branch 5 (pBigBase + 3))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.branch 5 (pBigBase + 3)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.branch 5 (pBigBase + 3)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hlab5A : (t.atJoin (M.code p_big).joinAt).lab 5 = 0 := hlabA 5 (by intro h; cases h)
  have hreg5A : (t.atJoin (M.code p_big).joinAt).reg 5 = 1 := h5A (by omega)
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @branchTaken r0 k0 hr =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 5 (pBigBase + 3)) with
        owed := some ⟨.branch 5 (pBigBase + 3), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 3 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 3 ∧ pBigBase + 3 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 5) (k := pBigBase + 3) htA
        hlab5A (by show v.pc ≤ pBigBase + 3; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => hrel6A.2 (by omega)⟩
      · intro h
        exact h0zA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h5A (by omega)
    | @branchNext r0 k0 hr =>
      rw [hreg5A] at hr
      cases hr
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 2`: `arith div 6 5 5`. -/
theorem obl_b2 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 2)
    (hins : (M.code p_big).instr t.pc = some (.arith .div 6 5 5)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.arith .div 6 5 5) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.arith .div 6 5 5) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hlab5A : (t.atJoin (M.code p_big).joinAt).lab 5 = 0 := hlabA 5 (by intro h; cases h)
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hlbA : joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 5)
      ((t.atJoin (M.code p_big).joinAt).lab 5))
      ((t.atJoin (M.code p_big).joinAt).ctlLab) = 0 := by
    simp only [hlab5A, hctlLabA, joinLabel_zero_zero]
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @arith o r0 a0 b0 =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 6
          (ArithOp.eval .div ((t.atJoin (M.code p_big).joinAt).reg 5)
            ((t.atJoin (M.code p_big).joinAt).reg 5))
          (joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 5)
            ((t.atJoin (M.code p_big).joinAt).lab 5))
            ((t.atJoin (M.code p_big).joinAt).ctlLab))).next with
        owed := some ⟨.arith .div 6 5 5, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_put_next (pc := t.pc) htA rfl (Or.inr hlbA)
        (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
        show (ArithOp.eval .div ((t.atJoin (M.code p_big).joinAt).reg 5)
          ((t.atJoin (M.code p_big).joinAt).reg 5)) % 2 ^ 64 < 2 ^ 64
        exact Nat.mod_lt _ (pow_pos (by omega) 64)
      · intro h
        exact h0zA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        show (if (5 : Nat) = 6 then (ArithOp.eval .div
          ((t.atJoin (M.code p_big).joinAt).reg 5)
          ((t.atJoin (M.code p_big).joinAt).reg 5)) % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 5) = 1
        rw [if_neg (by omega)]
        exact h5A (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 3`: `arith add 6 5 5`. -/
theorem obl_b3 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 3)
    (hins : (M.code p_big).instr t.pc = some (.arith .add 6 5 5)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.arith .add 6 5 5) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.arith .add 6 5 5) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hlab5A : (t.atJoin (M.code p_big).joinAt).lab 5 = 0 := hlabA 5 (by intro h; cases h)
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hlbA : joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 5)
      ((t.atJoin (M.code p_big).joinAt).lab 5))
      ((t.atJoin (M.code p_big).joinAt).ctlLab) = 0 := by
    simp only [hlab5A, hctlLabA, joinLabel_zero_zero]
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @arith o r0 a0 b0 =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 6
          (ArithOp.eval .add ((t.atJoin (M.code p_big).joinAt).reg 5)
            ((t.atJoin (M.code p_big).joinAt).reg 5))
          (joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 5)
            ((t.atJoin (M.code p_big).joinAt).lab 5))
            ((t.atJoin (M.code p_big).joinAt).ctlLab))).next with
        owed := some ⟨.arith .add 6 5 5, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_put_next (pc := t.pc) htA rfl (Or.inr hlbA)
        (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
        show (ArithOp.eval .add ((t.atJoin (M.code p_big).joinAt).reg 5)
          ((t.atJoin (M.code p_big).joinAt).reg 5)) % 2 ^ 64 < 2 ^ 64
        exact Nat.mod_lt _ (pow_pos (by omega) 64)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 4`: `const 0 512`. -/
theorem obl_c4 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 4)
    (hins : (M.code p_big).instr t.pc = some (.const 0 512)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.const 0 512) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.const 0 512) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @const r0 v0 =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 0 512
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 0 512, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_put_next (pc := t.pc) htA rfl (Or.inr hctlLabA)
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
        show (if (6 : Nat) = 0 then 512 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 6) < 2 ^ 64
        rw [if_neg (by omega)]
        exact hrel6A.2 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        show (if (0 : Nat) = 0 then 512 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 0) = 512
        rw [if_pos rfl]
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 5`: `allocS 1 8 0 0 1 3`. -/
theorem obl_c5 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 5)
    (hins : (M.code p_big).instr t.pc =
      some (.allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i)
      t (.allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hlab0A : (t.atJoin (M.code p_big).joinAt).lab 0 = 0 := hlabA 0 (by intro h; cases h)
  have hjoinA : joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 0)
      ((t.atJoin (M.code p_big).joinAt).ctlLab)) (x.shapeAt i) = 0 := by
    simp only [hlab0A, hctlLabA, hshapei, joinLabel_zero_zero]
  have hreg0A : (t.atJoin (M.code p_big).joinAt).reg 0 = 512 := h0sA (by omega)
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @allocS _ _ _ _ _ _ _ _ ba gen owner hdom hpos hpage hbound hdur hgen =>
      have hb512 : ba + 512 ≤ 2 ^ 64 := by
        rw [hreg0A] at hbound
        exact hbound
      have hsuccpc : ({ allocSSucc (t.atJoin (M.code p_big).joinAt) 1 8 0 1 ⟨ba, gen, true⟩
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inl ⟨ba, gen, owner,
        dur (.allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false),
        (cellKindOf 1).withExec false, 3,
        joinLabel ((t.atJoin (M.code p_big).joinAt).lab 0)
          ((t.atJoin (M.code p_big).joinAt).ctlLab), ?_, ?_, hb512, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ?_⟩
      · simp only [hreg0A, cellKindOf, CellKind.withExec]
      · simp only [hlab0A, hctlLabA, joinLabel_zero_zero]
      · refine bInv_of_pc_range hM
          (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
            ⟨by omega, by omega⟩))
          (pcFacts_allocS_next (pc := t.pc) htA rfl hjoinA
            (show ba < 2 ^ 64 from by omega) (by show v.pc ≤ t.pc + 1; omega)
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        · refine ⟨fun h => absurd h (by omega), fun h => hrel6A.2 (by omega)⟩
        · intro h
          exact absurd h (by omega)
        · intro h
          exact h0sA (by omega)
        · intro h
          exact absurd h (by omega)
        · intro h
          exact absurd h (by omega)
        · intro h
          exact absurd h (by omega)
        · intro h
          exact absurd h (by omega)
        · intro h
          exact absurd h (by omega)
    | @allocSFail _ _ _ _ _ _ _ _ =>
      have hsuccpc : ({ allocSSucc (t.atJoin (M.code p_big).joinAt) 1 8 0 0 noHandle
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inl ⟨512, (cellKindOf 1).withExec false, 3,
          dur (.allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false), ?_, ?_⟩)), ?_⟩
      · simp only [hreg0A, cellKindOf, CellKind.withExec]
      · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · refine bInv_of_pc_range hM
          (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
            ⟨by omega, by omega⟩))
          (pcFacts_allocS_next (pc := t.pc) htA rfl hjoinA
            (show (0 : Nat) < 2 ^ 64 from by omega) (by show v.pc ≤ t.pc + 1; omega)
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        · refine ⟨fun h => absurd h (by omega), fun h => hrel6A.2 (by omega)⟩
        · intro h
          exact absurd h (by omega)
        · intro h
          exact h0sA (by omega)
        · intro h
          exact absurd h (by omega)
        · intro h
          exact absurd h (by omega)
        · intro h
          exact absurd h (by omega)
        · intro h
          exact absurd h (by omega)
        · intro h
          exact absurd h (by omega)

/-- Obligation at `pBigBase + 6`: `branch 8 (pBigBase + 8)`. -/
theorem obl_c6 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 6)
    (hins : (M.code p_big).instr t.pc = some (.branch 8 (pBigBase + 8))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.branch 8 (pBigBase + 8)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.branch 8 (pBigBase + 8)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hlab8A : (t.atJoin (M.code p_big).joinAt).lab 8 = 0 := hlabA 8 (by intro h; cases h)
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @branchTaken r0 k0 hr =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 8 (pBigBase + 8)) with
        owed := some ⟨.branch 8 (pBigBase + 8), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 8 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 8 ∧ pBigBase + 8 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 8) (k := pBigBase + 8) htA
        hlab8A (by show v.pc ≤ pBigBase + 8; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => hrel6A.2 (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0sA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    | @branchNext r0 k0 hr =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 8 (t.pc + 1)) with
        owed := some ⟨.branch 8 (pBigBase + 8), v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 8) (k := t.pc + 1) htA
        hlab8A (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => hrel6A.2 (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0sA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 7`: `jump (pBigBase + 22)`. -/
theorem obl_j7 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 7)
    (hins : (M.code p_big).instr t.pc = some (.jump (pBigBase + 22))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.jump (pBigBase + 22)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.jump (pBigBase + 22)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @jump k0 =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt) with pc := pBigBase + 22) with
        owed := some ⟨.jump (pBigBase + 22), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 22 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 22 ∧ pBigBase + 22 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_jump_next (k := pBigBase + 22) htA
        (by show v.pc ≤ pBigBase + 22; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => hrel6A.2 (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0sA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

end Gabbro.Core.Goal.M1.BigB
