module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB10c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB4
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB16b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB17

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


theorem linkPairB_false_at_75 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 75) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_81 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 81) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_82 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 82) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_83 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 83) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_84 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 84) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_89 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 89) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_90 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 90) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_91 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 91) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_92 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 92) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_94 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 94) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_107 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 107) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_86 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 86) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_94 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 94) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapLink_80_82 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 82) K) :
    GenCapRangeB pBigBase (pBigBase + 80) K ∨ LinkPairB pBigBase (pBigBase + 80) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_88_90 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 90) K) :
    GenCapRangeB pBigBase (pBigBase + 88) K ∨ LinkPairB pBigBase (pBigBase + 88) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))
  all_goals exact absurd h2 (by omega)

end Gabbro.Core.Goal.M1.BigB
