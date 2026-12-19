module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB20
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB3
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB9b

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


theorem linkPairB_false_at_57 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 57) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_58 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 58) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_63 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 63) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_64 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 64) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_65 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 65) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_66 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 66) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_72 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 72) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_73 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 73) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_74 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 74) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_76 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 76) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_77 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 77) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_78 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 78) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_85 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 85) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_86 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 86) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_93 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 93) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_69 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 69) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_78 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 78) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapLink_62_64 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 64) K) :
    GenCapRangeB pBigBase (pBigBase + 62) K ∨ LinkPairB pBigBase (pBigBase + 62) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_71_73 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 73) K) :
    GenCapRangeB pBigBase (pBigBase + 71) K ∨ LinkPairB pBigBase (pBigBase + 71) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl, rfl⟩))))))))))
  all_goals exact absurd h2 (by omega)

end Gabbro.Core.Goal.M1.BigB
