module

public import Core.Trusted.Proofs.K3.M1.BigS.Class3

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The parts of the S goal of `p_big` that hold on the current text (assignment K3-W4):
  the splits of `p_big` under the (S) assumptions (`k3m1_big_splits`, in `Template2`)
  and the persistence conjunct of `ImageKept` below. The remaining conjuncts of
  `ImageKept` and the relation `SRealises` are not proved here, and on the current
  text they are false: see `Blockers` (the `Confined` leg at a give to context `1`,
  which no declaration makes an outside party, and the `MemSafe` leg at a free after
  an end of the same region). The text of `p_big` is owned by K3-W3; its repair
  (an `outside 1` declaration in the header, and no free after quarantine, protect,
  revoke or a grant without keep) changes the segment layout, so the templates,
  offsets and classification of this folder are to be realigned once that text is
  merged, and only then are `ImageKept` and `SRealises` to be proved.
-/

/-- The persistent conjunct of `ImageKept` for `p_big`: the contract backs persistently
    exactly the durable range its image declares; both sides are `false` everywhere,
    since the text declares no durable region (`durableOfText p_big = none`). This
    holds for every model `M`, with no assumption on its rules. -/
theorem k3m1_big_persistent {M : CodeModel} (x : Nat) :
    (M.scontract p_big).persistent x = S.Taint.inDurable (M.simage p_big) x := by
  have hos : osOfText p_big = 0 := pBig_text.2.2.1
  have hdur : durableOfText p_big = none := pBig_text.2.2.2.2
  have hpers : (M.scontract p_big).persistent x = false := by
    simp only [CodeModel.scontract, hos, hdur, S.osCatalogue, Option.getD_some,
      S.genericContract]
  have hdecl : (M.simage p_big).decl.durable = none := by
    simp only [CodeModel.simage, CodeModel.sdeclOf, S.Rules.image, hdur]
  rw [hpers]
  simp only [S.Taint.inDurable, hdecl]

end Gabbro.Core.Goal.M1
