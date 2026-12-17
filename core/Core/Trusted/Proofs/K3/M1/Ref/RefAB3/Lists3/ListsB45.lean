module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB17
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB18
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB19
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB21
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB29
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB36
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB44

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-- NV:230 aggregated: every non-built-in index of `BList` is refuted by one
    of its texts, by case on the index. -/
theorem k3m1_nv230 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : ∀ p ∈ ([r1, r11, r12, r13, r15, r16, r2, r25, r28, r29, r3, r31, r4, r6, r7, r8,
      rB1, rB10, rB11, rB12, rB13, rB14, rB2, rB3, rB4, rB5, rB6, rB7, rB8, rB9] : List String), M.accepts p = false) :
    ∀ j, j < (M.BList "" hwZero (Execution.ofList [] fun _ => 0)).length →
      j ∉ bBuiltIn →
      ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
        h.cpuFaults = false ∧
        ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD j True := by
  intro j hjlen hjbuilt
  have hj35 : j < 35 := hjlen
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
      j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨
      j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨
      j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hjbuilt (by
      simp only [bBuiltIn, List.mem_cons, List.mem_singleton, reduceCtorEq,
        eq_self_iff_true, true_or, or_true])).elim
  · exact k3m1_nv230_j1 hE (hacc rB1 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j2 hE (hacc rB2 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact (hjbuilt (by
      simp only [bBuiltIn, List.mem_cons, List.mem_singleton, reduceCtorEq,
        eq_self_iff_true, true_or, or_true])).elim
  · exact k3m1_nv230_j4 hE (hacc rB14 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j5 hE (hacc r1 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j6 hE (hacc r2 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j7 hE (hacc rB3 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j8 hE (hacc r7 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j9 hE (hacc rB10 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact (hjbuilt (by
      simp only [bBuiltIn, List.mem_cons, List.mem_singleton, reduceCtorEq,
        eq_self_iff_true, true_or, or_true])).elim
  · exact k3m1_nv230_j11 hE (hacc r3 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j12 hE (hacc r4 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j13 hE (hacc rB13 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j14 hE (hacc r11 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j15 hE (hacc r12 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j16 hE (hacc r13 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact (hjbuilt (by
      simp only [bBuiltIn, List.mem_cons, List.mem_singleton, reduceCtorEq,
        eq_self_iff_true, true_or, or_true])).elim
  · exact (hjbuilt (by
      simp only [bBuiltIn, List.mem_cons, List.mem_singleton, reduceCtorEq,
        eq_self_iff_true, true_or, or_true])).elim
  · exact k3m1_nv230_j19 hE (hacc r16 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j20 hE (hacc rB7 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j21 hE (hacc r15 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j22 hE (hacc rB5 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j23 hE (hacc r25 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j24 hE (hacc rB8 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j25 hE (hacc rB6 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j26 hE (hacc rB4 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j27 hE (hacc r28 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j28 hE (hacc r29 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j29 hE (hacc r8 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j30 hE (hacc r6 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j31 hE (hacc rB9 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j32 hE (hacc rB12 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j33 hE (hacc rB11 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))
  · exact k3m1_nv230_j34 hE (hacc r31 (by simp only [List.mem_cons, List.mem_singleton, reduceCtorEq, eq_self_iff_true,
        true_or, or_true]))

end Gabbro.Core.Goal.M1.RefAB3
