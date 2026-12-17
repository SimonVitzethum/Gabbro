module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Seg12

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the rest of the `CtEq` segment of `p_big`
  over machine B (assignment K3-BB1, step 2): the two stores of `7`, and the
  constant-time comparison, whose release-flag result register `6` is read
  by the released send that follows the segment.
-/

/-- Obligation at `pBigBase + 114`: `const 2 7`. -/
theorem obl_k114 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 114)
    (hins : (M.code p_big).instr t.pc = some (.const 2 7)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.const 2 7) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.const 2 7) := by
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 2 7
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 2 7, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_put_next (pc := t.pc) htA rfl hctlLabA
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
        show (if (6 : Nat) = 2 then 7 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 6) < 2 ^ 64
        rw [if_neg (by omega)]
        exact hrel6A.2 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0sA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        show (if (2 : Nat) = 2 then 7 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 2) = 7
        rw [if_pos rfl]
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 115`: `const 3 0`. -/
theorem obl_k115 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 115)
    (hins : (M.code p_big).instr t.pc = some (.const 3 0)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.const 3 0) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.const 3 0) := by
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 3 0
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 3 0, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_put_next (pc := t.pc) htA rfl hctlLabA
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
        show (if (6 : Nat) = 3 then 0 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 6) < 2 ^ 64
        rw [if_neg (by omega)]
        exact hrel6A.2 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0sA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h2A (by omega)
      · intro h
        show (if (3 : Nat) = 3 then 0 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 3) = 0
        rw [if_pos rfl]
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 116`: `store 1 3 2 .sc 0 1 none`. -/
theorem obl_k116 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 116)
    (hins : (M.code p_big).instr t.pc = some (.store 1 3 2 .sc 0 1 none)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.store 1 3 2 .sc 0 1 none) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.store 1 3 2 .sc 0 1 none) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hreg2A : (t.atJoin (M.code p_big).joinAt).reg 2 = 7 := h2A (by omega)
  have hreg3A : (t.atJoin (M.code p_big).joinAt).reg 3 = 0 := h30A (by omega)
  have hlab2A : (t.atJoin (M.code p_big).joinAt).lab 2 = 0 := hlabA 2
  have hlab3A : (t.atJoin (M.code p_big).joinAt).lab 3 = 0 := hlabA 3
  have hlabEq : joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 2)
      ((t.atJoin (M.code p_big).joinAt).lab 3))
      (joinLabel ((t.atJoin (M.code p_big).joinAt).capLab 1)
        ((t.atJoin (M.code p_big).joinAt).ctlLab)) = 0 := by
    simp only [hlab2A, hlab3A, hcapLabA 1, hctlLabA, joinLabel_zero_zero]
  obtain ⟨b, g, wr, hcap1, hb⟩ := hc1aA (by omega)
  have haddr : (t.atJoin (M.code p_big).joinAt).addr 1 3 = b := by
    show wrapLoc (((t.atJoin (M.code p_big).joinAt).cap 1).base +
      (t.atJoin (M.code p_big).joinAt).reg 3) = b
    rw [hcap1, hreg3A]
    show (b + 0) % 2 ^ 64 = b
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt hb
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @store _ _ _ _ _ _ _ _ hA =>
      have hai : _ = none := hA
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.store 1 3 2 .sc 0 1 none, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨b, g, wr, dur (.store 1 3 2 .sc 0 1 none), by
          rw [hcap1, haddr, hreg2A, hlabEq, hai], hb⟩)))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_next (pc := t.pc) htA rfl (by show v.pc ≤ t.pc + 1; omega)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => hrel6A.2 (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0sA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h2A (by omega)
      · intro h
        exact h30A (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)

/-- Obligation at `pBigBase + 117`: `store 4 3 2 .sc 0 1 none`. -/
theorem obl_k117 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 117)
    (hins : (M.code p_big).instr t.pc = some (.store 4 3 2 .sc 0 1 none)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.store 4 3 2 .sc 0 1 none) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.store 4 3 2 .sc 0 1 none) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hreg2A : (t.atJoin (M.code p_big).joinAt).reg 2 = 7 := h2A (by omega)
  have hreg3A : (t.atJoin (M.code p_big).joinAt).reg 3 = 0 := h30A (by omega)
  have hlab2A : (t.atJoin (M.code p_big).joinAt).lab 2 = 0 := hlabA 2
  have hlab3A : (t.atJoin (M.code p_big).joinAt).lab 3 = 0 := hlabA 3
  have hlabEq : joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 2)
      ((t.atJoin (M.code p_big).joinAt).lab 3))
      (joinLabel ((t.atJoin (M.code p_big).joinAt).capLab 4)
        ((t.atJoin (M.code p_big).joinAt).ctlLab)) = 0 := by
    simp only [hlab2A, hlab3A, hcapLabA 4, hctlLabA, joinLabel_zero_zero]
  obtain ⟨b, g, wr, hcap4, hb⟩ := hc4A (by omega)
  have haddr : (t.atJoin (M.code p_big).joinAt).addr 4 3 = b := by
    show wrapLoc (((t.atJoin (M.code p_big).joinAt).cap 4).base +
      (t.atJoin (M.code p_big).joinAt).reg 3) = b
    rw [hcap4, hreg3A]
    show (b + 0) % 2 ^ 64 = b
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt hb
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @store _ _ _ _ _ _ _ _ hA =>
      have hai : _ = none := hA
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.store 4 3 2 .sc 0 1 none, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨b, g, wr, dur (.store 4 3 2 .sc 0 1 none), by
          rw [hcap4, haddr, hreg2A, hlabEq, hai], hb⟩)))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_next (pc := t.pc) htA rfl (by show v.pc ≤ t.pc + 1; omega)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => hrel6A.2 (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0sA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h2A (by omega)
      · intro h
        exact h30A (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)

/-- Obligation at `pBigBase + 118`: `ctEq 6 1 4`. -/
theorem obl_k118 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hgen1 : ∀ lb, x.CellLabel i (t.cap 1) lb → lb = 0)
    (hgen4 : ∀ lb, x.CellLabel i (t.cap 4) lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 118)
    (hins : (M.code p_big).instr t.pc = some (.ctEq 6 1 4)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.ctEq 6 1 4) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.ctEq 6 1 4) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @ctEq _ _ _ va vb la lb fa fb hla hlb _ _ =>
      have hla0 : la = 0 := hgen1 la hla
      have hlb0 : lb = 0 := hgen4 lb hlb
      have hlbA : joinLabel (joinLabel (joinLabel la lb)
          (joinLabel ((t.atJoin (M.code p_big).joinAt).capLab 1)
            ((t.atJoin (M.code p_big).joinAt).capLab 4)))
          ((t.atJoin (M.code p_big).joinAt).ctlLab) = 0 := by
        simp only [hla0, hlb0, hcapLabA 1, hcapLabA 4, hctlLabA, joinLabel_zero_zero]
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).putRel 6
          (if va = vb then 1 else 0)
          (joinLabel (joinLabel (joinLabel la lb)
            (joinLabel ((t.atJoin (M.code p_big).joinAt).capLab 1)
              ((t.atJoin (M.code p_big).joinAt).capLab 4)))
            ((t.atJoin (M.code p_big).joinAt).ctlLab))).next with
        owed := some ⟨.ctEq 6 1 4, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(t.atJoin (M.code p_big).joinAt).cap 1, (t.atJoin (M.code p_big).joinAt).cap 4,
          dur (.ctEq 6 1 4), fa, fb, rfl⟩)))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_putRel_next (pc := t.pc) htA rfl hlbA rfl
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · refine ⟨?_, ?_⟩
          · show (if (6 : Nat) = 6 then true else
              (t.atJoin (M.code p_big).joinAt).rel 6) = true
            rw [if_pos rfl]
          · show (if (6 : Nat) = 6 then (if va = vb then 1 else 0) % 2 ^ 64 else
              (t.atJoin (M.code p_big).joinAt).reg 6) < 2 ^ 64
            rw [if_pos rfl]
            exact Nat.mod_lt _ (pow_pos (by omega) 64)
        · show (if (6 : Nat) = 6 then (if va = vb then 1 else 0) % 2 ^ 64 else
            (t.atJoin (M.code p_big).joinAt).reg 6) < 2 ^ 64
          rw [if_pos rfl]
          exact Nat.mod_lt _ (pow_pos (by omega) 64)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0sA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h2A (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)

end Gabbro.Core.Goal.M1.BigB
