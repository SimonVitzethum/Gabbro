module

public import Core.Trusted.Proofs.AB.Runtime.Holds
public import Core.Trusted.Proofs.AB.Runtime.McaBase

/-
  The reading of a run of A is multi-copy atomic: A is sequential, so the order of the reading orders every
  write, and a read returns the last surviving write before it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem reading_mca {dom : Ctx → Domain} {run : Run} (outside : Ctx → Bool)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).MultiCopyAtomic outside := by
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j _ _ hne => Nat.lt_or_gt_of_ne hne, fun i j _ _ hb => hfwd i j hb, ?_, ?_⟩
  · intro j h e a d w v hj _ hk hrf hv
    refine reading_latest hfwd (fun i hi => ?_) hj hk hrf hv
    rcases hi with ⟨h, e, a, d, hi, _⟩ | ⟨h, e, a, d, hi, _⟩ <;> exact ⟨h, e, a, d, hi⟩
  · intro j h e a d v hj _ hk hrf _ hwr hmt hvj
    refine Classical.byContradiction fun hnc => ?_
    obtain ⟨w, hw, _⟩ := reading_newest hj hk hwr hmt hvj hnc
    rw [hrf] at hw
    cases hw

end Gabbro.Core.AB
