module

public import Core.Ast.LowLevel.Exec.ModuleLoad.SeparateImages.SatRuns

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SeparateImages

/-- The complete proved statement of separate images including accelerator images (§4.9, fixed
    syntax; §4.20 dispatch on the shared machine). Every statement is proved; none of them is a
    premise of acceptance. No step halts the program. -/
theorem separateImages_aussage : SeparateImagesAussage :=
  ⟨sepPrint, sepElaborate, sepAssign, sepCrossCall, sepImplements, sepFamilies, sepLoadFor,
    sepExtract, sepDispatchSig, sepOriginInterchange, sepRetire, sepUpdateOk, sepLinkCompose,
    sepNoWritableDispatch, sepNoDispatchAfterUnload, sepSatisfiable, sepRule1_erfuellbar,
    sepRule2_erfuellbar, sepRule3_erfuellbar, sepRule4_erfuellbar, sepRule5_erfuellbar,
    sepRule6_erfuellbar, sepRuns_erfuellbar⟩

end Gabbro.Core.Ast.LowLevel.SeparateImages
