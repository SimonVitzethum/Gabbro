module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Seg13b

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the fence, lock, mark, assert and switch
  segments of `p_big` over machine B (assignment K3-BB1, step 2): the fence,
  the lock acquisition (which may wait at its address), the unlock, the
  mark and requirement, the assertion on the constant register, and the two
  domain switches, each clearing the control.
-/

/-- Obligation at `pBigBase + 134`: `fence .sc`. -/
theorem obl_f134 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 134)
    (hins : (M.code p_big).instr t.pc = some (.fence .sc)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.fence .sc) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.fence .sc) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @fence _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.fence .sc, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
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

/-- Obligation at `pBigBase + 135`: `lock 0 0`. -/
theorem obl_l135 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 135)
    (hins : (M.code p_big).instr t.pc = some (.lock 0 0)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.lock 0 0) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.lock 0 0) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @lock _ _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.lock 0 0, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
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
    | @lockWait _ _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt) with
        owed := some ⟨.lock 0 0, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc ∧ t.pc ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_stay htA (by show v.pc ≤ t.pc; omega))

/-- Obligation at `pBigBase + 136`: `unlock 0`. -/
theorem obl_l136 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 136)
    (hins : (M.code p_big).instr t.pc = some (.unlock 0)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.unlock 0) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.unlock 0) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @unlock _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.unlock 0, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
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

/-- Obligation at `pBigBase + 137`: `mark 0`. -/
theorem obl_m137 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 137)
    (hins : (M.code p_big).instr t.pc = some (.mark 0)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.mark 0) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.mark 0) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @mark _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.mark 0, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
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

/-- Obligation at `pBigBase + 138`: `require 0`. -/
theorem obl_m138 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 138)
    (hins : (M.code p_big).instr t.pc = some (.require 0)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.require 0) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.require 0) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @require _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.require 0, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl rfl)))))))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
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

/-- Obligation at `pBigBase + 139`: `const 5 1`. -/
theorem obl_a139 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 139)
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

/-- Obligation at `pBigBase + 140`: `assert 5`. -/
theorem obl_a140 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 140)
    (hins : (M.code p_big).instr t.pc = some (.assert 5)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.assert 5) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.assert 5) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hreg5A : (t.atJoin (M.code p_big).joinAt).reg 5 = 1 := h5A (by omega)
  have hdec : decide ((t.atJoin (M.code p_big).joinAt).reg 5 ≠ 0) = true := by
    rw [hreg5A]
    rfl
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @assert _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.assert 5, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (by rw [hdec])))))))))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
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

/-- Obligation at `pBigBase + 141`: `switchDomain 1`. -/
theorem obl_w141 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 141)
    (hins : (M.code p_big).instr t.pc = some (.switchDomain 1)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.switchDomain 1) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.switchDomain 1) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @switchDomain _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).cleared with
        owed := some ⟨.switchDomain 1, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨1, ((t.atJoin (M.code p_big).joinAt).ctlLab), rfl, Or.inr rfl⟩)))))))))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_cleared (pc := t.pc) (by omega) rfl (by show v.pc ≤ t.pc + 1; omega))

/-- Obligation at `pBigBase + 142`: `switchDomain 0`. -/
theorem obl_w142 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 142)
    (hins : (M.code p_big).instr t.pc = some (.switchDomain 0)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.switchDomain 0) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.switchDomain 0) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @switchDomain _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).cleared with
        owed := some ⟨.switchDomain 0, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨0, ((t.atJoin (M.code p_big).joinAt).ctlLab), rfl, Or.inl rfl⟩)))))))))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_cleared (pc := t.pc) (by omega) rfl (by show v.pc ≤ t.pc + 1; omega))

end Gabbro.Core.Goal.M1.BigB
