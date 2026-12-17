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
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) {N : Nat} (hshape0 : ∀ k, k < N → x.shapeAt k = 0) :
    ∀ (t : TCtl) (ins : Instr) (n i : Nat) (c : Ctx),
      BInv (M.code p_big) PBigPcFacts t →
      (M.code p_big).instr t.pc = some ins → i < N →
      SilentObl (M.code p_big) PBigPcFacts (x := x) (hashf := hw.hash) (c := c) (n := n)
        t ins ∧
      EmitObl (M.code p_big) PBigPcFacts (AllowedBEvBig hw.pageWords)
        (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t ins := by
  intro t ins n i c ht hins hiN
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
  · exact obl_c16 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c17 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c18 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j19 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c20 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_c21 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a22 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a23 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a24 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j25 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a26 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_f27 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_f28 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a29 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a30 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a31 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j32 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a33 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a34 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a35 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a36 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a37 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s38 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s39 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s40 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j41 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s42 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s43 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s44 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s45 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_s46 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a47 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a48 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a49 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j50 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_a51 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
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
  · exact obl_e68 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p69 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p70 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p71 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j72 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p73 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p74 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p75 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p76 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_p77 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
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
  · exact obl_k118 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k119 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k120 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_j121 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
  · exact obl_k122 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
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
  · exact obl_m133 F.elaborateEq hcell0 hrecv0 hpw0 (hshape0 i hiN) ht hpc hins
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


/-- The silent step of the thread classification for `p_big`. -/
theorem thread_big_silent {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw}
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hpw0 : hw.pageWords ≠ 0) {N : Nat} (hshape0 : ∀ k, k < N → x.shapeAt k = 0)
    {c : Ctx} {t t' : TCtl} {ins : Instr}
    {evs : List (Nat × Ev)} {dm w : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hw.hash c (nextIndex x evs) (t.atJoin (M.code p_big).joinAt) ins t')
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts
      { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2) :
    evs.Pairwise (fun p q => p.1 < q.1) →
    ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro hincr q hq hqN
  have hnN : nextIndex x evs < N := by
    cases hev : evs with
    | nil =>
      rw [hev] at hq
      cases hq
    | cons p rest =>
      rw [hev] at hincr hq
      show p.1 < N
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hqN
      · have hlt := (List.pairwise_cons.mp hincr).1 q hq'
        omega
  have hobl := (obl_all (dur := fun _ => 0) F hcell0 hrecv0 hpw0 hshape0 t ins
    (nextIndex x evs) (nextIndex x evs) c ht hins hnN).1
  exact ih hincr (bInv_silent_step hs hobl (t.view ins) (t.touchOf t' ins)
    (hw.timingCell dm) w rfl) q hq hqN

/-- A tick event is allowed. -/
theorem allowed_tick {pw : Nat} {c : Ctx} {d : Nat} {rd : Bool} :
    AllowedBEvBig pw c (.tick c d rd) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨d, rd, rfl⟩))))))))))))))))))))))))))))

/-- A touch event is allowed. -/
theorem allowed_touch {pw : Nat} {c : Ctx} {cell w : Nat} :
    AllowedBEvBig pw c (.touch c cell w) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))))))))))))))))

<<<<<<< HEAD
/-- A received answer is allowed. -/
theorem allowed_recv {pw : Nat} {c : Ctx} {m : Message} :
    AllowedBEvBig pw c (.recv c m) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))))))))))))))))))))))))))))

/-- A crash is allowed. -/
theorem allowed_crash {pw : Nat} {c : Ctx} :
    AllowedBEvBig pw c .crash :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))

/-- A transient run in the body is allowed. -/
theorem allowed_spec {pw : Nat} {c : Ctx} {pc n cell w : Nat} {sc : List TChoice}
    {ds : Nat} (hrange : pBigBase ≤ pc ∧ pc ≤ pBigBase + 147) :
    AllowedBEvBig pw c (.spec c pc n cell w sc ds) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl, hrange⟩))))))))))))))))))))))))))))))))

/-- The last seventeen allowed forms, ending a context among them. -/
theorem allowed_endCtx_tail {pw : Nat} {c : Ctx} :
    (  Ev.endCtx c = .fence c .sc ∨
  Ev.endCtx c = .lockAcquire c 0 0 ∨
  Ev.endCtx c = .lockWait c 0 ∨
  Ev.endCtx c = .lockRelease c 0 ∨
  Ev.endCtx c = .mark c 0 ∨
  Ev.endCtx c = .require c 0 ∨
  Ev.endCtx c = .clause c true ∨
  (∃ d, Ev.endCtx c = .switchDomain c d ∧ (d = 0 ∨ d = 1)) ∨
  Ev.endCtx c = .ask c 0 ∨
  (∃ v, Ev.endCtx c = .send c ⟨512, 0, v⟩ 0 true none ∧ v < 2 ^ 64) ∨
  (∃ v, Ev.endCtx c = .send c ⟨0, 0, v⟩ 0 false none) ∨
  (∃ d rd, Ev.endCtx c = .tick c d rd) ∨
  (∃ cell w, Ev.endCtx c = .touch c cell w) ∨
  (∃ m, Ev.endCtx c = .recv c m) ∨
  Ev.endCtx c = .crash ∨
  (∃ pc n cell w sc ds, Ev.endCtx c = .spec c pc n cell w sc ds ∧
    pBigBase ≤ pc ∧ pc ≤ pBigBase + 147) ∨
  Ev.endCtx c = .endCtx c) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inr (Or.inr (rfl))))))))))))))))

=======
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
/-- Ending a context is allowed. -/
theorem allowed_endCtx {pw : Nat} {c : Ctx} :
    AllowedBEvBig pw c (.endCtx c) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))

/-- The tick step of the thread classification for `p_big`. -/
theorem thread_big_tick {M : CodeModel} {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {pd : Pending} {i : Nat} {evs : List (Nat × Ev)} {N : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hown : t.owed = some pd)
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts
      { t with owed := some { pd with ticked := true } } →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .tick c (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) :: evs).Pairwise
      (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .tick c (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) :: evs,
      q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  have htick : BInv (M.code p_big) PBigPcFacts
      { t with owed := some { pd with ticked := true } } :=
    bInv_tick ht hown (pcFacts_tick (bInv_facts ht) hown)
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact allowed_tick
  · exact ih (List.pairwise_cons.mp hincr).2 htick q hq hqN

/-- The touch step of the thread classification for `p_big`. -/
theorem thread_big_touch {M : CodeModel} {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {pd : Pending} {i : Nat} {evs : List (Nat × Ev)} {N : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hown : t.owed = some pd)
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts { t with owed := none } →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .touch c pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: evs).Pairwise
      (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .touch c pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: evs,
      q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  have htoch : BInv (M.code p_big) PBigPcFacts { t with owed := none } :=
    bInv_touch ht hown (pcFacts_touch (bInv_facts ht))
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact allowed_touch
  · exact ih (List.pairwise_cons.mp hincr).2 htoch q hq hqN

/-- The transient-run step of the thread classification for `p_big`. -/
theorem thread_big_spec {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)} {N dm : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t) (hpcEq : pc = t.pc)
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts t →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs).Pairwise
      (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs,
      q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · obtain ⟨hlo, hhi⟩ := pBigBInv_pc_range F.elaborateEq ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr     (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl, by rw [hpcEq]; exact
    ⟨hlo, hhi⟩⟩))))))))))))))))))))))))))))))))
  · exact ih (List.pairwise_cons.mp hincr).2 ht q hq hqN

/-- The stop step of the thread classification for `p_big`. -/
theorem thread_big_stop {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} {dm N : Nat}
    (htail : StopTail x hw c dm t evs) :
    ∀ q ∈ (i, .endCtx c) :: evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq _
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
  · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm⟩))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨_, _, hm⟩))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨_, _, hm⟩)))))))))))))))))))))))))))))

/-- The stop-then-crash step of the thread classification for `p_big`. -/
theorem thread_big_stopCrash {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} {dm N : Nat}
    (htail : StopTail x hw c dm t evs)
    (ih : rest.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts (TCtl.init (M.code p_big) c) →
      ∀ q ∈ rest, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .endCtx c) :: (evs ++ (k, .crash) :: rest)).Pairwise
      (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .endCtx c) :: (evs ++ (k, .crash) :: rest),
      q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  have hrest : rest.Pairwise (fun p q => p.1 < q.1) :=
    (List.pairwise_cons.mp
      ((List.pairwise_append.mp (List.pairwise_cons.mp hincr).2).2.1)).2
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
  · rcases List.mem_append.mp hq with hq | hq
    · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm⟩))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨_, _, hm⟩))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨_, _, hm⟩)))))))))))))))))))))))))))))
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact ih hrest (pBigBInv_init F.elaborateEq c) q hq hqN

/-- The answer step of the thread classification for `p_big`. -/
theorem thread_big_answer {M : CodeModel} {x : Execution} {hw : Hw} {c : Ctx}
    {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)} {N : Nat}
    (ht : BInv (M.code p_big) PBigPcFacts t)
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts t →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .recv c m) :: evs).Pairwise (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .recv c m) :: evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))))))))))))))))))))))))))))
  · exact ih (List.pairwise_cons.mp hincr).2 ht q hq hqN

/-- The crash step of the thread classification for `p_big`. -/
theorem thread_big_crash {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} {c : Ctx}
    {i : Nat} {evs : List (Nat × Ev)} {N : Nat}
    (ih : evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts (TCtl.init (M.code p_big) c) →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2)
    (hincr : ((i, .crash) :: evs).Pairwise (fun p q => p.1 < q.1)) :
    ∀ q ∈ (i, .crash) :: evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro q hq hqN
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
  · exact ih (List.pairwise_cons.mp hincr).2 (pBigBInv_init F.elaborateEq c) q hq hqN

/-- Thread classification for `p_big` over machine B: every event below `N`
    of a thread starting from an invariant control is allowed, in an execution
    whose cells and answers have label `0` and whose memory shape is `0`. -/
theorem thread_big_class {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) (hpw0 : hw.pageWords ≠ 0)
    (hcell0 : ∀ h lb, x.CellLabel h lb → lb = 0)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    {N : Nat} (hshape0 : ∀ k, k < N → x.shapeAt k = 0) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code p_big) hw c t evs →
      evs.Pairwise (fun p q => p.1 < q.1) →
      BInv (M.code p_big) PBigPcFacts t →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  intro t evs hth
  induction hth with
  | done t =>
    intro _ _ q hq _
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro hincr ht q hq hqN
    exact thread_big_silent F hcell0 hrecv0 hpw0 hshape0 ht hins hs ih hincr q hq hqN
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro hincr ht q hq hqN
    have hiN : i < N := by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hqN
      · have hlt := (List.pairwise_cons.mp hincr).1 q hq'
        omega
    have hobl := (obl_all (dur := fun ins' => hw.dur ins' w (t.view ins')) F hcell0 hrecv0 hpw0
      hshape0 t ins (nextIndex x evs) i c ht hins hiN).2
    have hstep := bInv_emit_step hem hobl
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hstep.1
    · exact ih (List.pairwise_cons.mp hincr).2
        (hstep.2 (t.view ins) (t.touchOf t' ins) (hw.timingCell dm) w rfl) q hq hqN
  | @tick t pd i evs hown htk hu _ ih =>
    intro hincr ht q hq hqN
    exact thread_big_tick (x := x) ht hown ih hincr q hq hqN
  | @touch t pd i evs hown htk _ ih =>
    intro hincr ht q hq hqN
    exact thread_big_touch (x := x) ht hown ih hincr q hq hqN
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro hincr ht q hq hqN
    exact thread_big_spec (x := x) F ht hpcEq ih hincr q hq hqN
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ q hq hqN
    exact thread_big_stop htail q hq hqN
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro hincr _ q hq hqN
    exact thread_big_stopCrash F htail ih hincr q hq hqN
  | @answer t i m evs _ ih =>
    intro hincr ht q hq hqN
    exact thread_big_answer (x := x) ht ih hincr q hq hqN
  | @crash t i evs _ ih =>
    intro hincr _ q hq hqN
    exact thread_big_crash (x := x) F ih hincr q hq hqN
  | @glitch t i r v h evs hg hown _ ih =>
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.BigB
