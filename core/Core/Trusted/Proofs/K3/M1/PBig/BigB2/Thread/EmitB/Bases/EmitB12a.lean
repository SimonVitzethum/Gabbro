module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB11c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB5

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic



theorem linkPairB_false_at_97 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 97) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_98 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 98) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_99 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 99) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_100 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 100) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_103 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 103) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_104 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 104) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_105 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 105) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_106 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 106) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_110 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 110) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_117 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 117) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_118 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 118) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_120 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 120) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_121 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 121) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_123 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 123) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_124 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 124) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_100 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 100) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_107 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 107) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_123 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 123) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapLink_96_98 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 98) K) :
    GenCapRangeB pBigBase (pBigBase + 96) K ∨ LinkPairB pBigBase (pBigBase + 96) K 9 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_102_104 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 104) K) :
    GenCapRangeB pBigBase (pBigBase + 102) K ∨ LinkPairB pBigBase (pBigBase + 102) K 9 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_109_111 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 111) K) :
    GenCapRangeB pBigBase (pBigBase + 109) K ∨ LinkPairB pBigBase (pBigBase + 109) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))))
  all_goals exact absurd h2 (by omega)

end Gabbro.Core.Goal.M1.BigB
