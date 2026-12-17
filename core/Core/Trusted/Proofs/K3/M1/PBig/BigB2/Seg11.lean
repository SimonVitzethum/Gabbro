module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Seg10b

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the rest of the `Grant` segment and the
  first part of the `Share` segment of `p_big` over machine B (assignment
  K3-BB1, step 2): the page-allocation status branches (failure jumps past
  the constants without using the empty handle) and the second page
  allocation.
-/

/-- Obligation at `pBigBase + 96`: `branch 9 (pBigBase + 98)`. -/
theorem obl_g96 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 96)
    (hins : (M.code p_big).instr t.pc = some (.branch 9 (pBigBase + 98))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.branch 9 (pBigBase + 98)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.branch 9 (pBigBase + 98)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hlab9A : (t.atJoin (M.code p_big).joinAt).lab 9 = 0 := hlabA 9
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @branchTaken r0 k0 hr =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 9 (pBigBase + 98)) with
        owed := some ⟨.branch 9 (pBigBase + 98), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 98 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 98 ∧ pBigBase + 98 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 9) (k := pBigBase + 98) htA
        hlab9A (by show v.pc ≤ pBigBase + 98; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
        exact h31A (by omega)
      · intro h
        exact absurd h (by omega)
    | @branchNext r0 k0 hr =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 9 (t.pc + 1)) with
        owed := some ⟨.branch 9 (pBigBase + 98), v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 9) (k := t.pc + 1) htA
        hlab9A (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
        exact h31A (by omega)
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 97`: `jump (pBigBase + 100)`. -/
theorem obl_j97 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 97)
    (hins : (M.code p_big).instr t.pc = some (.jump (pBigBase + 100))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.jump (pBigBase + 100)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.jump (pBigBase + 100)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @jump k0 =>
      have hsuccpc : ({ { (t.atJoin (M.code p_big).joinAt) with pc := pBigBase + 100 } with
        owed := some ⟨.jump (pBigBase + 100), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 100 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 100 ∧ pBigBase + 100 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_jump_next (k := pBigBase + 100) htA
        (by show v.pc ≤ pBigBase + 100; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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

/-- Obligation at `pBigBase + 98`: `const 3 1`. -/
theorem obl_g98 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 98)
    (hins : (M.code p_big).instr t.pc = some (.const 3 1)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.const 3 1) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.const 3 1) := by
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 3 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 3 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_put_next (pc := t.pc) htA rfl hctlLabA
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
        show (if (6 : Nat) = 3 then 1 % 2 ^ 64 else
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
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        show (if (3 : Nat) = 3 then 1 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 3) = 1
        rw [if_pos rfl]
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 99`: `const 3 1`. -/
theorem obl_g99 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 99)
    (hins : (M.code p_big).instr t.pc = some (.const 3 1)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.const 3 1) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.const 3 1) := by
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 3 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 3 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_put_next (pc := t.pc) htA rfl hctlLabA
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
        show (if (6 : Nat) = 3 then 1 % 2 ^ 64 else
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
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 100`: `const 3 1`. -/
theorem obl_h100 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 100)
    (hins : (M.code p_big).instr t.pc = some (.const 3 1)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.const 3 1) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.const 3 1) := by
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 3 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 3 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_put_next (pc := t.pc) htA rfl hctlLabA
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
        show (if (6 : Nat) = 3 then 1 % 2 ^ 64 else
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
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        show (if (3 : Nat) = 3 then 1 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 3) = 1
        rw [if_pos rfl]
      · intro h
        exact absurd h (by omega)
  · intro e t' v tc cell w hem hv
    cases hem

/-- Obligation at `pBigBase + 101`: `allocP 1 9 3 0 0`. -/
theorem obl_h101 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 101)
    (hins : (M.code p_big).instr t.pc = some (.allocP 1 9 3 0 0)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.allocP 1 9 3 0 0) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.allocP 1 9 3 0 0) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hlab3A : (t.atJoin (M.code p_big).joinAt).lab 3 = 0 := hlabA 3
  have hjoinA : joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 3)
      ((t.atJoin (M.code p_big).joinAt).ctlLab)) (x.shapeAt i) = 0 := by
    simp only [hlab3A, hctlLabA, hshapei, joinLabel_zero_zero]
  have hreg3A : (t.atJoin (M.code p_big).joinAt).reg 3 = 1 := h31A (by omega)
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @allocP _ _ _ _ _ ba gen owner _ hpos _ hbound _ _ =>
      have hb : ba + hw.pageWords ≤ 2 ^ 64 := by
        rw [hreg3A] at hbound
        simpa only [one_mul] using hbound
      have hsuccpc : ({ allocPSucc (t.atJoin (M.code p_big).joinAt) 1 3 9 1 ⟨ba, gen, true⟩
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocP 1 9 3 0 0, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inl ⟨ba, gen, owner, dur (.allocP 1 9 3 0 0),
        joinLabel ((t.atJoin (M.code p_big).joinAt).lab 3)
          ((t.atJoin (M.code p_big).joinAt).ctlLab), ?_, ?_, hb⟩), ?_⟩
      · rw [hreg3A]
        simp only [one_mul, cellKindOf, CellKind.withExec]
      · simp only [hlab3A, hctlLabA, joinLabel_zero_zero]
      · refine bInv_of_pc_range hM
          (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
            ⟨by omega, by omega⟩))
          (pcFacts_allocP_next (pc := t.pc) htA rfl rfl hjoinA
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
          exact h31A (by omega)
        · intro h
          exact absurd h (by omega)
    | @allocPFail _ _ _ _ _ =>
      have hsuccpc : ({ allocPSucc (t.atJoin (M.code p_big).joinAt) 1 3 9 0 noHandle
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocP 1 9 3 0 0, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inl
        ⟨dur (.allocP 1 9 3 0 0), by
          rw [hreg3A]; simp only [one_mul, cellKindOf, CellKind.withExec]⟩))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_allocP_next (pc := t.pc) htA rfl rfl hjoinA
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
        exact h31A (by omega)
      · intro h
        exact absurd h (by omega)

end Gabbro.Core.Goal.M1.BigB
