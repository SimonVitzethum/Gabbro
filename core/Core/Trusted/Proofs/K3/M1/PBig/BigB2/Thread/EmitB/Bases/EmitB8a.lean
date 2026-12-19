module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB2
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB7b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB15

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


theorem linkPairB_false_at_25 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 25) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_26 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 26) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_32 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 32) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_33 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 33) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_34 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 34) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_35 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 35) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_38 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 38) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_45 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 45) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_47 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 47) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_52 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 52) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapRangeB_false_all_at_27 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 27) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_38 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 38) K) :
    False := by
  unfold GenCapRangeB at h
  omega



theorem genCapLink_24_26 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 26) K) :
    GenCapRangeB pBigBase (pBigBase + 24) K ∨ LinkPairB pBigBase (pBigBase + 24) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  all_goals exact absurd h2 (by omega)

theorem genCapLink_31_33 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 33) K) :
    GenCapRangeB pBigBase (pBigBase + 31) K ∨ LinkPairB pBigBase (pBigBase + 31) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
  all_goals exact absurd h2 (by omega)

end Gabbro.Core.Goal.M1.BigB
