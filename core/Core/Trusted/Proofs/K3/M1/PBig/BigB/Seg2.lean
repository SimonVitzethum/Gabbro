module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Seg1

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the middle of the cryptographic segment of
  `p_big` over machine B: the nonce and data allocations, each guarded by its
  status branch (success falls through, failure jumps to the free block of the
  cells allocated before it, without using the empty handle), and the key
  failure jump to the next segment.
-/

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
      have hsuccpc : ({ { (t.atJoin (M.code p_big).joinAt) with pc := pBigBase + 22 } with
        owed := some ⟨.jump (pBigBase + 22), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 22 := rfl
      refine bInv_of_pc_range hM
<<<<<<< HEAD
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_put_next (pc := t.pc) htA rfl (Or.inr hctlLabA)
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
=======
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 22 ∧ pBigBase + 22 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_jump_next (k := pBigBase + 22) htA
        (by show v.pc ≤ pBigBase + 22; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => hrel6A.2 (by omega)⟩
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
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

/-- Obligation at `pBigBase + 8`: `allocS 2 8 0 0 2 0`. -/
theorem obl_c8 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 8)
    (hins : (M.code p_big).instr t.pc =
      some (.allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i)
      t (.allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false) := by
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
      have hsuccpc : ({ allocSSucc (t.atJoin (M.code p_big).joinAt) 2 8 0 1 ⟨ba, gen, true⟩
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inl ⟨ba, gen, owner,
<<<<<<< HEAD
        dur (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false),
        (cellKindOf 0).withExec false, 0,
        joinLabel ((t.atJoin (M.code p_big).joinAt).lab 0)
          ((t.atJoin (M.code p_big).joinAt).ctlLab), ?_, hb512, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
=======
        dur (.allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false),
        (cellKindOf 2).withExec false, 0,
        joinLabel ((t.atJoin (M.code p_big).joinAt).lab 0)
          ((t.atJoin (M.code p_big).joinAt).ctlLab), ?_, ?_, hb512, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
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
<<<<<<< HEAD
    | @allocFail _ _ _ _ _ _ hfail =>
      have hsuccpc : ({ allocSucc (t.atJoin (M.code p_big).joinAt) 1 0 noHandle
          (t.atJoin (M.code p_big).joinAt).pc with
        owed := some ⟨.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inl ⟨512, (cellKindOf 0).withExec false, 0,
          dur (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false), ?_, ?_⟩)), ?_⟩
      · simp only [hreg0A, cellKindOf, CellKind.withExec]
      · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · refine bInv_of_pc_range hM
          (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
            ⟨by omega, by omega⟩))
          (pcFacts_alloc_next (pc := t.pc) htA rfl hjoinA
            (show (0 : Nat) < 2 ^ 64 from by omega) (by show v.pc ≤ t.pc + 1; omega)
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        · intro h
          exact absurd h (by omega)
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

/-- Obligation at `pBigBase + 6`: `alloc 2 0 0 2 0`. -/
theorem obl_c6 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 6)
    (hins : (M.code p_big).instr t.pc =
      some (.alloc 2 0 0 2 0 (fun _ => some (0, 1)) false)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.alloc 2 0 0 2 0 (fun _ => some (0, 1)) false) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i)
      t (.alloc 2 0 0 2 0 (fun _ => some (0, 1)) false) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hlab0A : (t.atJoin (M.code p_big).joinAt).lab 0 = 0 := hlabA 0 (by intro h; cases h)
  have hjoinA : joinLabel ((t.atJoin (M.code p_big).joinAt).lab 0)
      ((t.atJoin (M.code p_big).joinAt).ctlLab) = 0 := by
    simp only [hlab0A, hctlLabA, joinLabel_zero_zero]
  have hreg0A : (t.atJoin (M.code p_big).joinAt).reg 0 = 512 := h0sA (by omega)
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @alloc _ _ _ _ _ _ _ ba gen owner hdom hpos hpage hbound hdur hgen =>
      have hb512 : ba + 512 ≤ 2 ^ 64 := by
        rw [hreg0A] at hbound
        exact hbound
      have hsuccpc : ({ allocSucc (t.atJoin (M.code p_big).joinAt) 2 0 ⟨ba, gen, true⟩
          (t.atJoin (M.code p_big).joinAt).pc with
        owed := some ⟨.alloc 2 0 0 2 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inl ⟨ba, gen, owner,
        dur (.alloc 2 0 0 2 0 (fun _ => some (0, 1)) false),
        (cellKindOf 2).withExec false, 0, ?_, hb512,
        Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
      · simp only [hreg0A, cellKindOf, CellKind.withExec]
      · refine bInv_of_pc_range hM
          (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
            ⟨by omega, by omega⟩))
          (pcFacts_alloc_next (pc := t.pc) htA rfl hjoinA
            (show ba < 2 ^ 64 from by omega) (by show v.pc ≤ t.pc + 1; omega)
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        · intro h
          exact absurd h (by omega)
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
    | @allocFail _ _ _ _ _ _ hfail =>
      have hsuccpc : ({ allocSucc (t.atJoin (M.code p_big).joinAt) 2 0 noHandle
          (t.atJoin (M.code p_big).joinAt).pc with
        owed := some ⟨.alloc 2 0 0 2 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
=======
    | @allocSFail _ _ _ _ _ _ _ _ =>
      have hsuccpc : ({ allocSSucc (t.atJoin (M.code p_big).joinAt) 2 8 0 0 noHandle
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inl ⟨512, (cellKindOf 2).withExec false, 0,
          dur (.allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false), ?_, ?_⟩)), ?_⟩
      · simp only [hreg0A, cellKindOf, CellKind.withExec]
      · exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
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

/-- Obligation at `pBigBase + 9`: `branch 8 (pBigBase + 11)`. -/
theorem obl_c9 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 9)
    (hins : (M.code p_big).instr t.pc = some (.branch 8 (pBigBase + 11))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.branch 8 (pBigBase + 11)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.branch 8 (pBigBase + 11)) := by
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 8 (pBigBase + 11)) with
        owed := some ⟨.branch 8 (pBigBase + 11), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 11 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 11 ∧ pBigBase + 11 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 8) (k := pBigBase + 11) htA
        hlab8A (by show v.pc ≤ pBigBase + 11; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
        owed := some ⟨.branch 8 (pBigBase + 11), v, tc, cell, w, false⟩ } : TCtl).pc =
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

/-- Obligation at `pBigBase + 10`: `jump (pBigBase + 21)`. -/
theorem obl_j10 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 10)
    (hins : (M.code p_big).instr t.pc = some (.jump (pBigBase + 21))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.jump (pBigBase + 21)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.jump (pBigBase + 21)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @jump k0 =>
      have hsuccpc : ({ { (t.atJoin (M.code p_big).joinAt) with pc := pBigBase + 21 } with
        owed := some ⟨.jump (pBigBase + 21), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 21 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 21 ∧ pBigBase + 21 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_jump_next (k := pBigBase + 21) htA
        (by show v.pc ≤ pBigBase + 21; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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

/-- Obligation at `pBigBase + 11`: `allocS 3 8 0 0 0 0`. -/
theorem obl_c11 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 11)
    (hins : (M.code p_big).instr t.pc =
      some (.allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i)
      t (.allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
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
      have hsuccpc : ({ allocSSucc (t.atJoin (M.code p_big).joinAt) 3 8 0 1 ⟨ba, gen, true⟩
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inl ⟨ba, gen, owner,
        dur (.allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false),
        (cellKindOf 0).withExec false, 0,
        joinLabel ((t.atJoin (M.code p_big).joinAt).lab 0)
          ((t.atJoin (M.code p_big).joinAt).ctlLab), ?_, ?_, hb512, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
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
      have hsuccpc : ({ allocSSucc (t.atJoin (M.code p_big).joinAt) 3 8 0 0 noHandle
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inl ⟨512, (cellKindOf 0).withExec false, 0,
          dur (.allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false), ?_, ?_⟩)), ?_⟩
      · simp only [hreg0A, cellKindOf, CellKind.withExec]
      · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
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

/-- Obligation at `pBigBase + 12`: `branch 8 (pBigBase + 14)`. -/
theorem obl_c12 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 12)
    (hins : (M.code p_big).instr t.pc = some (.branch 8 (pBigBase + 14))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.branch 8 (pBigBase + 14)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.branch 8 (pBigBase + 14)) := by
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 8 (pBigBase + 14)) with
        owed := some ⟨.branch 8 (pBigBase + 14), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 14 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 14 ∧ pBigBase + 14 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 8) (k := pBigBase + 14) htA
        hlab8A (by show v.pc ≤ pBigBase + 14; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
        owed := some ⟨.branch 8 (pBigBase + 14), v, tc, cell, w, false⟩ } : TCtl).pc =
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

/-- Obligation at `pBigBase + 13`: `jump (pBigBase + 20)`. -/
theorem obl_j13 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 13)
    (hins : (M.code p_big).instr t.pc = some (.jump (pBigBase + 20))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.jump (pBigBase + 20)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.jump (pBigBase + 20)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @jump k0 =>
      have hsuccpc : ({ { (t.atJoin (M.code p_big).joinAt) with pc := pBigBase + 20 } with
        owed := some ⟨.jump (pBigBase + 20), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 20 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 20 ∧ pBigBase + 20 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_jump_next (k := pBigBase + 20) htA
        (by show v.pc ≤ pBigBase + 20; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
