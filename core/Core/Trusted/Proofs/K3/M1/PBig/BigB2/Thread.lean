module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Labels
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Seg15

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Thread classification for `p_big` over machine B (assignment K3-BB1, step
  2): the obligations of all 148 body instructions, dispatched by
  `PBigFacts.instrCases`, and the classification of every event of a thread
  starting from an invariant control, by induction on the thread derivation.
-/

/-- The instruction obligations at every address of `p_big`. -/
theorem obl_all {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {dur : Instr → Nat}
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) {N : Nat} (hshape0 : ∀ k, k < N → x.shapeAt k = 0) :
    ∀ (t : TCtl) (ins : Instr) (n i : Nat) (c : Ctx),
      BInv (M.code p_big) PBigPcFacts t → GenB x i t.pc t →
      (M.code p_big).instr t.pc = some ins → i < N →
      SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hw.hash) (c := c) (n := n)
        t ins ∧
      EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
        (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t ins := by
  intro t ins n i c ht hgenB hins hiN
  have hgencap : ∀ K, GenCapRange t.pc K → ∀ lb, x.CellLabel i (t.cap K) lb → lb = 0 :=
    fun K hK lb hl => hgenB K (Or.inl hK) lb hl
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · exact obl_b0 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_b1 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_b2 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_b3 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c4 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c5 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c6 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j7 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c8 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c9 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j10 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c11 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c12 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j13 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c14 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c15 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c16 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c17 F.elaborateEq hcell0 (hgencap 2 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c18 F.elaborateEq hcell0 (hgencap 3 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j19 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c20 F.elaborateEq hcell0 (hgencap 2 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c21 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a22 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a23 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a24 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j25 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a26 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_f27 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_f28 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a29 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a30 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a31 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j32 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a33 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a34 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a35 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a36 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a37 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s38 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s39 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s40 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j41 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s42 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s43 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s44 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s45 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s46 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a47 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a48 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a49 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j50 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a51 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_q52 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_q53 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_q54 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j55 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_q56 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_q57 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_q58 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_q59 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_e60 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_e61 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_e62 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j63 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_e64 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_e65 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_e66 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_e67 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_e68 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p69 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p70 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p71 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j72 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p73 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p74 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p75 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p76 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p77 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_o78 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_o79 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_o80 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j81 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_o82 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_o83 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_o84 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_o85 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_v86 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_v87 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_v88 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j89 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_v90 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_v91 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_v92 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_v93 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_g94 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_g95 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_g96 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j97 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_g98 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_g99 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_h100 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_h101 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_h102 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j103 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_h104 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_h105 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_h106 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k107 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k108 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k109 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j110 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k111 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k112 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j113 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k114 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k115 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k116 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k117 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k118 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      (hgencap 4 (by unfold GenCapRange GenCapRangeB; omega)) hrecv0 hpw0 (hshape0 i hiN) ht hpc hins

  · exact obl_k119 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k120 F.elaborateEq hcell0 (hgencap 4 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins

  · exact obl_j121 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k122 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_d123 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_h124 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_h125 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_h126 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_m127 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_m128 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_m129 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j130 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_m131 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_m132 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_m133 F.elaborateEq hcell0 (hgencap 1 (by unfold GenCapRange GenCapRangeB; omega))
      hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_f134 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_l135 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_l136 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_m137 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_m138 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a139 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a140 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_w141 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_w142 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_t143 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_t144 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_t145 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_t146 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_t147 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins


/-- Ticking the owed instruction keeps the pc-indexed facts. -/
theorem pcFacts_tick {t : TCtl} {pd : Pending} (hf : PBigPcFacts t.pc t)
    (hown : t.owed = some pd) :
    PBigPcFacts ({ t with owed := some { pd with ticked := true } } : TCtl).pc
      { t with owed := some { pd with ticked := true } } := by
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := hf
  refine ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, ?_, hcapallA⟩
  intro q hq
  have hq2 : q = { pd with ticked := true } := (Option.some.inj hq).symm
  subst hq2
  exact howedA pd hown

/-- Touching the owed instruction keeps the pc-indexed facts. -/
theorem pcFacts_touch {t : TCtl} (hf : PBigPcFacts t.pc t) :
    PBigPcFacts ({ t with owed := none } : TCtl).pc { t with owed := none } := by
  obtain ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, howedA, hcapallA⟩ := hf
  refine ⟨hlabA, hcapLabA, hmsgLabA, hctlA, hrelA, hrel6A, h0zA, h0sA, h0tA, h2A, h30A,
    h31A, h5A, hc1aA, hc1bA, hc4A, hc2A, hc3A, hmsgA, ?_, hcapallA⟩
  intro q hq
  cases hq

end Gabbro.Core.Goal.M1.BigB
