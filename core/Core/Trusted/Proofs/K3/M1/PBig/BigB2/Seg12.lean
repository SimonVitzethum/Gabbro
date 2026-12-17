module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Seg11b

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the first part of the `CtEq` segment of
  `p_big` over machine B (assignment K3-BB1, step 2): the two guarded
  allocations (the first failure jumps straight to the released send, the
  second to the free of the first cell, neither using the empty handle).
-/

/-- Obligation at `pBigBase + 108`: `allocS 1 8 0 0 0 0`. -/
theorem obl_k108 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 108)
    (hins : (M.code p_big).instr t.pc =
      some (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i)
      t (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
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
        owed := some ⟨.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inl ⟨ba, gen, owner,
        dur (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false),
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
      have hsuccpc : ({ allocSSucc (t.atJoin (M.code p_big).joinAt) 1 8 0 0 noHandle
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inl ⟨512, (cellKindOf 0).withExec false, 0,
          dur (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false), ?_, ?_⟩)), ?_⟩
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

/-- Obligation at `pBigBase + 109`: `branch 8 (pBigBase + 111)`. -/
theorem obl_k109 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 109)
    (hins : (M.code p_big).instr t.pc = some (.branch 8 (pBigBase + 111))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.branch 8 (pBigBase + 111)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.branch 8 (pBigBase + 111)) := by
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 8 (pBigBase + 111)) with
        owed := some ⟨.branch 8 (pBigBase + 111), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 111 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 111 ∧ pBigBase + 111 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 8) (k := pBigBase + 111) htA
        hlab8A (by show v.pc ≤ pBigBase + 111; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
        owed := some ⟨.branch 8 (pBigBase + 111), v, tc, cell, w, false⟩ } : TCtl).pc =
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

/-- Obligation at `pBigBase + 110`: `jump (pBigBase + 123)`. -/
theorem obl_j110 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 110)
    (hins : (M.code p_big).instr t.pc = some (.jump (pBigBase + 123))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.jump (pBigBase + 123)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.jump (pBigBase + 123)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @jump k0 =>
      have hsuccpc : ({ { (t.atJoin (M.code p_big).joinAt) with pc := pBigBase + 123 } with
        owed := some ⟨.jump (pBigBase + 123), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 123 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 123 ∧ pBigBase + 123 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_jump_next (k := pBigBase + 123) htA
        (by show v.pc ≤ pBigBase + 123; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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

/-- Obligation at `pBigBase + 111`: `allocS 4 8 0 0 0 0`. -/
theorem obl_k111 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 111)
    (hins : (M.code p_big).instr t.pc =
      some (.allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i)
      t (.allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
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
      have hsuccpc : ({ allocSSucc (t.atJoin (M.code p_big).joinAt) 4 8 0 1 ⟨ba, gen, true⟩
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inl ⟨ba, gen, owner,
        dur (.allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false),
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
      have hsuccpc : ({ allocSSucc (t.atJoin (M.code p_big).joinAt) 4 8 0 0 noHandle
          (t.atJoin (M.code p_big).joinAt).pc (x.shapeAt i) with
        owed := some ⟨.allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inl ⟨512, (cellKindOf 0).withExec false, 0,
          dur (.allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false), ?_, ?_⟩)), ?_⟩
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

/-- Obligation at `pBigBase + 112`: `branch 8 (pBigBase + 114)`. -/
theorem obl_k112 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 112)
    (hins : (M.code p_big).instr t.pc = some (.branch 8 (pBigBase + 114))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.branch 8 (pBigBase + 114)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.branch 8 (pBigBase + 114)) := by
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).branched 8 (pBigBase + 114)) with
        owed := some ⟨.branch 8 (pBigBase + 114), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 114 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 114 ∧ pBigBase + 114 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_branched (r := 8) (k := pBigBase + 114) htA
        hlab8A (by show v.pc ≤ pBigBase + 114; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
        owed := some ⟨.branch 8 (pBigBase + 114), v, tc, cell, w, false⟩ } : TCtl).pc =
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

/-- Obligation at `pBigBase + 113`: `jump (pBigBase + 122)`. -/
theorem obl_j113 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 113)
    (hins : (M.code p_big).instr t.pc = some (.jump (pBigBase + 122))) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.jump (pBigBase + 122)) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.jump (pBigBase + 122)) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @jump k0 =>
      have hsuccpc : ({ { (t.atJoin (M.code p_big).joinAt) with pc := pBigBase + 122 } with
        owed := some ⟨.jump (pBigBase + 122), v, tc, cell, w, false⟩ } : TCtl).pc =
        pBigBase + 122 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ pBigBase + 122 ∧ pBigBase + 122 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩)) (pcFacts_jump_next (k := pBigBase + 122) htA
        (by show v.pc ≤ pBigBase + 122; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
