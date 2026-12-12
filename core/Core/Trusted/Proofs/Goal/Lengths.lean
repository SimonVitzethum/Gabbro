module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.Platform.Start

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The A legs are 32 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem CodeModel.AList_length (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) :
    (M.AList p hw es).length = 32 := rfl

/-- The B legs are 35 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem CodeModel.BList_length (M : CodeModel) (p : String) (hw : Hw) (x : Execution) :
    (M.BList p hw x).length = 35 := rfl

/-- The model's own start of every program is catalogue-conformant: `CodeModel.start` is
    `State.empty` of the text's declared domains and durable region by definition. -/
theorem admissibleStart_codeModel_start (M : CodeModel) (p : String) :
    AdmissibleStart (CodeModel.start M p) :=
  admissibleStart_empty _ _

/-- The S run legs are 29 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem sRunList_length (tr : S.STrace) (img : S.SImage) (hw : S.SHw) (s : S.SState) :
    (sRunList tr img hw s).length = 29 := rfl

/-- The S image legs are 13 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem sImageList_length (img : S.SImage) (os : S.Os) (hw : S.SHw) :
    (sImageList img os hw).length = 13 := rfl

end Gabbro.Core.Goal
