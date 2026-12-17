module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Seg13

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the `Mac` segment of `p_big` over machine
  B (assignment K3-BB1, step 2): a key cell of purpose `3` allocated under a
  status branch (failure jumps to the fence segment without using the empty
  handle), the data word, the keyed hash, and the free of the key cell.
-/

/-- Obligation at `pBigBase + 127`: `const 0 512`. -/
theorem obl_m127 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 127)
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
        (pcFacts_put_next (pc := t.pc) htA rfl hctlLabA
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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

/-- Obligation at `pBigBase + 128`: `allocS 1 8 0 0 1 3`. -/
theorem obl_m128 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 128)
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
  have hlab0A : (t.atJoin (M.code p_big).joinAt).lab 0 = 0 := hlabA 0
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
        · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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
        · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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

/-- Obligation at `pBigBase + 129`: `branch 8 (pBigBase + 131)`. -/
theorem obl_m129 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 129)
    (hins : (M.code p_big).instr t.pc = some (.branch 8 (pBigBase + 131))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.branch 8 (pBigBase + 131)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.branch 8 (pBigBase + 131)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hlab8A : (t.atJoin (M.code p_big).joinAt).lab 8 = 0 := hlabA 8
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @branchTaken r0 k0 hr =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 8 (pBigBase + 131)) with
        owed := some ⟨.branch 8 (pBigBase + 131), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 131 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 131 ∧ pBigBase + 131 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 8) (k := pBigBase + 131) htA
        hlab8A (by show v.pc ≤ pBigBase + 131; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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
        owed := some ⟨.branch 8 (pBigBase + 131), v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 8) (k := t.pc + 1) htA
        hlab8A (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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

/-- Obligation at `pBigBase + 130`: `jump (pBigBase + 134)`. -/
theorem obl_j130 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 130)
    (hins : (M.code p_big).instr t.pc = some (.jump (pBigBase + 134))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.jump (pBigBase + 134)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.jump (pBigBase + 134)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @jump k0 =>
      have hsuccpc : ({ { (t.atJoin (M.code p_big).joinAt) with pc := pBigBase + 134 } with
        owed := some ⟨.jump (pBigBase + 134), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 134 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 134 ∧ pBigBase + 134 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_jump_next (k := pBigBase + 134) htA
        (by show v.pc ≤ pBigBase + 134; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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

/-- Obligation at `pBigBase + 131`: `const 2 7`. -/
theorem obl_m131 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 131)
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
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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

/-- Obligation at `pBigBase + 132`: `mac 6 1 2 3`. -/
theorem obl_m132 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 132)
    (hins : (M.code p_big).instr t.pc = some (.mac 6 1 2 3)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.mac 6 1 2 3) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.mac 6 1 2 3) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hlab2A : (t.atJoin (M.code p_big).joinAt).lab 2 = 0 := hlabA 2
  have hlbA : joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 2)
      ((t.atJoin (M.code p_big).joinAt).capLab 1))
      ((t.atJoin (M.code p_big).joinAt).ctlLab) = 0 := by
    simp only [hlab2A, hcapLabA 1, hctlLabA, joinLabel_zero_zero]
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @mac _ _ _ _ =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).putRel 6
          (hw.mac (hw.keyOf ((t.atJoin (M.code p_big).joinAt).cap 1).base
            ((t.atJoin (M.code p_big).joinAt).cap 1).gen)
            ((t.atJoin (M.code p_big).joinAt).reg 2))
          (joinLabel (joinLabel ((t.atJoin (M.code p_big).joinAt).lab 2)
            ((t.atJoin (M.code p_big).joinAt).capLab 1))
            ((t.atJoin (M.code p_big).joinAt).ctlLab))).next with
        owed := some ⟨.mac 6 1 2 3, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(t.atJoin (M.code p_big).joinAt).cap 1, dur (.mac 6 1 2 3), rfl⟩)))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_putRel_next (pc := t.pc) htA rfl hlbA rfl
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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

/-- Obligation at `pBigBase + 133`: `free 1`. -/
theorem obl_m133 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hgen : ∀ lb, x.CellLabel i (t.cap 1) lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 133)
    (hins : (M.code p_big).instr t.pc = some (.free 1)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.free 1) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.free 1) := by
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
    | @free _ lb hl =>
      have hlb0 : lb = 0 := hgen lb hl
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.free 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(t.atJoin (M.code p_big).joinAt).cap 1, dur (.free 1),
          joinLabel (joinLabel lb ((t.atJoin (M.code p_big).joinAt).capLab 1))
            ((t.atJoin (M.code p_big).joinAt).ctlLab), rfl, ?_⟩))))))), ?_⟩
      · simp only [hlb0, hcapLabA 1, hctlLabA, joinLabel_zero_zero]
      · refine bInv_of_pc_range hM
          (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
            ⟨by omega, by omega⟩))
          (pcFacts_next (pc := t.pc) htA rfl (by show v.pc ≤ t.pc + 1; omega)
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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

end Gabbro.Core.Goal.M1.BigB
