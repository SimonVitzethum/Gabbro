module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Seg14

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instruction obligations of the authentication segment and the tail of
  `p_big` over machine B (assignment K3-BB1, step 2): ask question `0`, take
  its answer (of label `0` and word payload, as every answer of `p_big` is),
  send the payload back at question `0`, and stop.
-/

/-- Obligation at `pBigBase + 143`: `ask 0`. -/
theorem obl_t143 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 143)
    (hins : (M.code p_big).instr t.pc = some (.ask 0)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.ask 0) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.ask 0) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hreg0A : (t.atJoin (M.code p_big).joinAt).reg 0 = 0 := h0tA (by omega)
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @ask _ =>
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.ask 0, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (by rw [hreg0A])))))))))))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_next (pc := t.pc) htA rfl (by show v.pc ≤ t.pc + 1; omega)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0tA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)

/-- Obligation at `pBigBase + 144`: `take 1 0`. -/
theorem obl_t144 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 144)
    (hins : (M.code p_big).instr t.pc = some (.take 1 0)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.take 1 0) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.take 1 0) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hlab0A : (t.atJoin (M.code p_big).joinAt).lab 0 = 0 := hlabA 0
  have hjoinA : joinLabel ((t.atJoin (M.code p_big).joinAt).lab 0)
      ((t.atJoin (M.code p_big).joinAt).ctlLab) = 0 := by
    simp only [hlab0A, hctlLabA, joinLabel_zero_zero]
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @take m0 q0 j0 msg0 hev _ _ _ _ =>
      have hmsgv : msg0.label = 0 ∧ msg0.payload < 2 ^ 64 := hrecv0 j0 c msg0 hev
      have hsuccpc : ({ takeSucc (t.atJoin (M.code p_big).joinAt) 1 0 j0 msg0
          (t.atJoin (M.code p_big).joinAt).pc with
        owed := some ⟨.take 1 0, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_take_next (pc := t.pc) (m := 1) (q := 0) (j := j0) (msg := msg0)
          (pd := ⟨.take 1 0, v, tc, cell, w, false⟩) htA rfl hjoinA hmsgv
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0tA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    | @takeNone m0 q0 _ =>
      have hsuccpc : ({ takeNoneSucc (t.atJoin (M.code p_big).joinAt) 1 0
          (t.atJoin (M.code p_big).joinAt).pc with
        owed := some ⟨.take 1 0, v, tc, cell, w, false⟩ } : TCtl).pc = t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_takeNone_next (pc := t.pc) (m := 1) (q := 0)
          (pd := ⟨.take 1 0, v, tc, cell, w, false⟩) htA rfl hjoinA
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0tA (by omega)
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

/-- Obligation at `pBigBase + 145`: `msgPayload 2 1`. -/
theorem obl_t145 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 145)
    (hins : (M.code p_big).instr t.pc = some (.msgPayload 2 1)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.msgPayload 2 1) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.msgPayload 2 1) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hmsg1lab : ((t.atJoin (M.code p_big).joinAt).msg 1).elim 0
      (fun p => p.2.label) = 0 := by
    cases hm1 : (t.atJoin (M.code p_big).joinAt).msg 1 with
    | none => rfl
    | some mm => exact (hmsgA mm hm1).1
  have hlbA : joinLabel (joinLabel
      (((t.atJoin (M.code p_big).joinAt).msg 1).elim 0 (fun p => p.2.label))
      ((t.atJoin (M.code p_big).joinAt).msgLab 1))
      ((t.atJoin (M.code p_big).joinAt).ctlLab) = 0 := by
    simp only [hmsg1lab, hmsgLabA 1, hctlLabA, joinLabel_zero_zero]
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs with
    | @msgPayload r0 m0 =>
      have hsuccpc : ({ ((t.atJoin (M.code p_big).joinAt).put 2
          (((t.atJoin (M.code p_big).joinAt).msg 1).elim 0 (fun p => p.2.payload))
          (joinLabel (joinLabel
            (((t.atJoin (M.code p_big).joinAt).msg 1).elim 0 (fun p => p.2.label))
            ((t.atJoin (M.code p_big).joinAt).msgLab 1))
            ((t.atJoin (M.code p_big).joinAt).ctlLab))).next with
        owed := some ⟨.msgPayload 2 1, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_put_next (pc := t.pc) htA rfl hlbA
          (by show v.pc ≤ t.pc + 1; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0tA (by omega)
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

/-- Obligation at `pBigBase + 146`: `send 0 2 0 0 false none`. -/
theorem obl_t146 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 146)
    (hins : (M.code p_big).instr t.pc = some (.send 0 2 0 0 false none)) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t (.send 0 2 0 0 false none) ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t (.send 0 2 0 0 false none) := by
  obtain ⟨ins0, hins0, hf⟩ := ht
  have htA : PBigPcFacts t.pc (t.atJoin (M.code p_big).joinAt) := pBigPcFacts_atJoin hf
  have htA0 := htA
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := htA0
  have hctlLabA : (t.atJoin (M.code p_big).joinAt).ctlLab = 0 := ctlLab_zero hctlA
  have hreg0A : (t.atJoin (M.code p_big).joinAt).reg 0 = 0 := h0tA (by omega)
  have hlab0A : (t.atJoin (M.code p_big).joinAt).lab 0 = 0 := hlabA 0
  have hlab2A : (t.atJoin (M.code p_big).joinAt).lab 2 = 0 := hlabA 2
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem with
    | @send _ _ _ _ _ _ _ hA =>
      have hai : _ = none := hA
      have hsuccpc : ({ (t.atJoin (M.code p_big).joinAt).next with
        owed := some ⟨.send 0 2 0 0 false none, v, tc, cell, w, false⟩ } : TCtl).pc =
        t.pc + 1 := rfl
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(t.atJoin (M.code p_big).joinAt).reg 2, by
          simp only [hreg0A, hlab0A, hlab2A, hctlLabA, hai, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, joinLabel_zero_zero]⟩))))))))))))))))))))))))))), ?_⟩
      refine bInv_of_pc_range hM
        (hsuccpc.symm ▸ (show pBigBase ≤ t.pc + 1 ∧ t.pc + 1 ≤ pBigBase + 147 from
          ⟨by omega, by omega⟩))
        (pcFacts_next (pc := t.pc) htA rfl (by show v.pc ≤ t.pc + 1; omega)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact h0tA (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)

/-- Obligation at `pBigBase + 147`: `stop`. -/
theorem obl_t147 {M : CodeModel} (hM : M.elaborate = elaborateText)
    {x : Execution} {hw : Hw} {hashf : Nat → Nat → Nat} {dur : Instr → Nat}
    {c : Ctx} {n i : Nat} {t : TCtl}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) (hshapei : x.shapeAt i = 0)
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpc : t.pc = pBigBase + 147)
    (hins : (M.code p_big).instr t.pc = some .stop) :
    SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hashf) (c := c) (n := n)
      t .stop ∧
    EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
      (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t .stop := by
  refine ⟨?_, ?_⟩
  · intro t' hs v tc cell w hv
    cases hs
  · intro e t' v tc cell w hem hv
    cases hem

end Gabbro.Core.Goal.M1.BigB
