module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Seg1

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the cryptographic segment of `p_big` over
  machine B (assignment K3-BB1, step 2): the size constant, the key, nonce and
  data allocations in registers `1`, `2`, `3` (each of which may fail, leaving
  the empty handle), one `crypto` with the nonce handle, one `wrap` of the key
  into the data handle, and the three frees. An allocation that fails is
  classified as an allocation failure and the successor keeps the facts with
  the empty handle.
-/

/-- Obligation at `pBigBase + 4`: `const 0 512`. -/
theorem obl_c4 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0)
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
      · intro h
        exact absurd h (by omega)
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

/-- Obligation at `pBigBase + 5`: `alloc 1 0 0 0 0`. -/
theorem obl_c5 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 5)
    (hins : (M.code p_big).instr t.pc =
      some (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i)
      t (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) := by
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
      have hsuccpc : ({ allocSucc (t.atJoin (M.code p_big).joinAt) 1 0 ⟨ba, gen, true⟩
          (t.atJoin (M.code p_big).joinAt).pc with
        owed := some ⟨.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false, v, tc, cell, w, false⟩ } :
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inl ⟨ba, gen, owner,
        dur (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false),
        (cellKindOf 0).withExec false, 0,
        joinLabel ((t.atJoin (M.code p_big).joinAt).lab 0)
          ((t.atJoin (M.code p_big).joinAt).ctlLab), ?_, hb512, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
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
        TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inl ⟨512, (cellKindOf 2).withExec false, 0,
          dur (.alloc 2 0 0 2 0 (fun _ => some (0, 1)) false), ?_, ?_⟩)), ?_⟩
      · simp only [hreg0A, cellKindOf, CellKind.withExec]
      · exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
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

end Gabbro.Core.Goal.M1.BigB
