module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Facts

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the branch and cryptographic segments of
  `p_big` over machine B (assignment K3-BB1, step 2): at each address the
  silent and emitting obligations of `Gen.lean` for the instruction standing
  there, from the pc-indexed facts. The branch at `pBigBase + 1` reads register
  `5`, which the constant before it sets to `1`, so it is always taken to
  `pBigBase + 3`; the cryptographic segment allocates its key, nonce and data
  cells in registers `1`, `2`, `3`, runs one `crypto` and one `wrap`, and frees
  all three.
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
    (hpw0 : hw.pageWords ≠ 0)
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
      obtain ⟨ins2, hex2⟩ := pBig_instr_exists hM (pc := t.pc + 1) (by omega)
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨ins2, hex2, ?_, hcapLabA, hmsgLabA, hctlA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        show (if q = 5 then (t.atJoin (M.code p_big).joinAt).ctlLab else
          (t.atJoin (M.code p_big).joinAt).lab q) = 0
        by_cases hq5 : q = 5
        · subst hq5
          rw [if_pos rfl]
          exact hctlLabA
        · rw [if_neg hq5]
          exact hlabA q hq
      · intro q hq
        show (if q = 5 then false else (t.atJoin (M.code p_big).joinAt).rel q) = false
        by_cases hq5 : q = 5
        · subst hq5
          rw [if_pos rfl]
        · rw [if_neg hq5]
          exact hrelA q hq
      · intro h
        have h' : pBigBase + 84 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 86 := h
        exact absurd h' (by omega)
      · intro h
        have h' : t.pc + 1 ≤ pBigBase + 4 ∨ t.pc + 1 = pBigBase + 17 ∨
            t.pc + 1 = pBigBase + 18 := h
        show (if (0 : Nat) = 5 then 1 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 0) = 0
        rw [if_neg (by omega)]
        exact h0zA (by omega)
      · intro h
        have h' : (pBigBase + 5 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 16) ∨ (pBigBase + 19 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 103) := h
        exact absurd h' (by omega)
      · intro h
        have h' : pBigBase + 104 ≤ t.pc + 1 := h
        exact absurd h' (by omega)
      · intro h
        have h' : (pBigBase + 21 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 24) ∨ (pBigBase + 28 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 31) ∨
            (pBigBase + 38 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 40) ∨ (pBigBase + 44 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 47) ∨ (pBigBase + 51 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 54) ∨ (pBigBase + 58 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 60) ∨ (pBigBase + 64 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 66) ∨ (pBigBase + 80 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 85) ∨ (pBigBase + 93 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 94) := h
        exact absurd h' (by omega)
      · intro h
        have h' : (pBigBase + 22 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 23) ∨ (pBigBase + 29 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 30) ∨ t.pc + 1 = pBigBase + 39 ∨ (pBigBase + 45 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 46) ∨ (pBigBase + 52 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 53) ∨ t.pc + 1 = pBigBase + 59 ∨ t.pc + 1 = pBigBase + 65 ∨ (pBigBase + 81 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 83) := h
        exact absurd h' (by omega)
      · intro h
        have h' : t.pc + 1 = pBigBase + 68 ∨ t.pc + 1 = pBigBase + 69 ∨ t.pc + 1 = pBigBase + 70 ∨ t.pc + 1 = pBigBase + 72 ∨ t.pc + 1 = pBigBase + 73 ∨ t.pc + 1 = pBigBase + 74 := h
        exact absurd h' (by omega)
      · intro h
        show (if (5 : Nat) = 5 then 1 % 2 ^ 64 else
          (t.atJoin (M.code p_big).joinAt).reg 5) = 1
        rw [if_pos rfl]
      · intro h
        have h' : t.pc + 1 = pBigBase + 15 ∨ (pBigBase + 20 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 24) ∨ (pBigBase + 27 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 31) ∨ t.pc + 1 = pBigBase + 34 ∨ (pBigBase + 37 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 40) ∨ (pBigBase + 43 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 47) ∨ (pBigBase + 50 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 54) ∨ (pBigBase + 57 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 60) ∨ (pBigBase + 63 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 66) ∨ (pBigBase + 69 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 70) ∨ (pBigBase + 73 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 75) ∨ (pBigBase + 78 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 84) := h
        exact absurd h' (by omega)
      · intro h
        have h' : (pBigBase + 6 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 10) ∨ (pBigBase + 92 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 94) := h
        exact absurd h' (by omega)
      · intro h
        have h' : pBigBase + 79 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 85 := h
        exact absurd h' (by omega)
      · intro h
        have h' : pBigBase + 7 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 11 := h
        exact absurd h' (by omega)
      · intro h
        have h' : pBigBase + 8 ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 12 := h
        exact absurd h' (by omega)
      · intro m hm
        exact hmsgA m hm
      · intro q hq
        have hq2 : q = ⟨.const 5 1, v, tc, cell, w, false⟩ := (Option.some.inj hq).symm
        subst hq2
        show v.pc ≤ t.pc + 1
        omega
      · intro k
        exact hcapallA k
  · intro e t' hem
    cases hem

/-- Obligation at `pBigBase + 1`: `branch 5 (pBigBase + 3)`. -/
theorem obl_b1 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0)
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
      obtain ⟨ins2, hex2⟩ := pBig_instr_exists hM (pc := pBigBase + 3) (by omega)
      refine ⟨ins2, hex2, pcFacts_branched (r := 5) (k := pBigBase + 3) htA hlab5A
        (by show v.pc ≤ pBigBase + 3; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · intro h
        exact absurd h (by omega)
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
        exact absurd h (by omega)
    | @branchNext r0 k0 hr =>
      rw [hreg5A] at hr
      cases hr
  · intro e t' hem
    cases hem

/-- Obligation at `pBigBase + 2`: `arith div 6 5 5`. -/
theorem obl_b2 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0)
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
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      obtain ⟨ins2, hex2⟩ := pBig_instr_exists hM (pc := ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc) (by omega)
      refine ⟨ins2, hex2, pcFacts_put_next (pc := t.pc) htA rfl (Or.inr hlbA)
        (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_⟩
      · intro h
        exact absurd h (by omega)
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
        exact absurd h (by omega)
  · intro e t' hem
    cases hem

/-- Obligation at `pBigBase + 3`: `arith add 6 5 5`. -/
theorem obl_b3 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0)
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
      obtain ⟨ins2, hex2⟩ := pBig_instr_exists hM (pc := t.pc + 1) (by omega)
      refine ⟨ins2, hex2, pcFacts_put_next (pc := t.pc) htA rfl (Or.inr hlbA)
        (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_⟩
      · intro h
        exact absurd h (by omega)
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
        exact absurd h (by omega)
  · intro e t' hem
    cases hem

/-- Test: instruction existence at the successor address, syntactically. -/
theorem test_b0_hex2 {M : CodeModel} (hM : M.elaborate = elaborateText) {t : TCtl}
    {v : View} {tc : Touch} {cell w : Nat} (hpc : t.pc = pBigBase + 0) :
    ∃ ins, (M.code p_big).instr ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = some ins := by
  have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
  obtain ⟨ins2, hex2⟩ := pBig_instr_exists hM (pc := ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc) (by omega)
  exact ⟨ins2, hex2⟩

/-- Test: the silent cases skeleton with successor facts as a hypothesis. -/
theorem test_b0_cases {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hashf : Nat → Nat → Nat} {c : Ctx} {n : Nat} {t : TCtl}
    (hpc : t.pc = pBigBase + 0)
    (hf2 : ∀ (v : View) (tc : Touch) (cell w : Nat),
      PBigPcFacts ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc
        { ((t.atJoin (M.code p_big).joinAt).put 5 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ }) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.const 5 1) := by
  intro t' hs v tc cell w hv
  cases hs with
  | @const r0 v0 =>
    have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
    obtain ⟨ins2, hex2⟩ := pBig_instr_exists hM (pc := ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
          ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
        owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc) (by omega)
    exact ⟨ins2, hex2, hf2 v tc cell w⟩

/-- Test: instruction existence at the successor address, term-mode range proof. -/
theorem test_b0_hex3 {M : CodeModel} (hM : M.elaborate = elaborateText) {t : TCtl}
    {v : View} {tc : Touch} {cell w : Nat} (hpc : t.pc = pBigBase + 0) :
    ∃ ins, (M.code p_big).instr ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = some ins := by
  have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
  obtain ⟨ins2, hex2⟩ := pBig_instr_exists hM (pc := ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc)
    ⟨hsuccpc.symm ▸ (by omega : pBigBase ≤ t.pc + 1),
     hsuccpc.symm ▸ (by omega : t.pc + 1 ≤ pBigBase + 109)⟩
  exact ⟨ins2, hex2⟩

/-- Test: atJoin address projection by rfl. -/
theorem test_atjoin_pc {M : CodeModel} {t : TCtl} :
    (t.atJoin (M.code p_big).joinAt).pc = t.pc := rfl

/-- Test: put address projection by rfl. -/
theorem test_put_pc {M : CodeModel} {t : TCtl} :
    ((t.atJoin (M.code p_big).joinAt).put 5 1
      ((t.atJoin (M.code p_big).joinAt).ctlLab)).pc =
    (t.atJoin (M.code p_big).joinAt).pc := rfl

/-- Test: successor address projection by rfl. -/
theorem test_succ_pc {M : CodeModel} {t : TCtl} {v : View} {tc : Touch} {cell w : Nat} :
    ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl

/-- Test: BInv packaging with instruction existence at the successor address itself. -/
theorem test_b0_pkg2 {M : CodeModel} {t : TCtl} {ins2 : Instr}
    {v : View} {tc : Touch} {cell w : Nat}
    (hex2 : (M.code p_big).instr ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc = some ins2)
    (hf2 : PBigPcFacts ({ ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } : TCtl).pc
      { ((t.atJoin (M.code p_big).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ }) :
    BInv (M.code p_big) PBigPcFacts
      { ((t.atJoin (M.code p_big).joinAt).put 5 1
        ((t.atJoin (M.code p_big).joinAt).ctlLab)).next with
      owed := some ⟨.const 5 1, v, tc, cell, w, false⟩ } :=
  ⟨ins2, hex2, hf2⟩

end Gabbro.Core.Goal.M1.BigB
