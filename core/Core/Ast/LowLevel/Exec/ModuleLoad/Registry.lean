module

public import Core.Ast.LowLevel.Exec.ModuleLoad.Linking

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ModuleLoad

open Gabbro.Core.Text

/-- Every run-time module form prints to exactly its canonical token production. -/
def ModulePrintAussage : Prop :=
  ∀ (form : ModuleForm) (tree : ModuleTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

theorem modulePrint_aussage : ModulePrintAussage :=
  fun _ tree => moduleTree_production_print tree

/-- The five run-time module forms of §4.9: load, unload, live update, interface linking and
    re-randomisation. Every statement is proved; none is a premise of acceptance. -/
def ModuleLoadAussage : Prop :=
  ModulePrintAussage ∧ LoadUnloadAussage ∧ UpdateRerandomizeAussage ∧ ModuleLinkingAussage

theorem moduleLoad_aussage : ModuleLoadAussage :=
  ⟨modulePrint_aussage, loadUnload_aussage, updateRerandomize_aussage, moduleLinking_aussage⟩

end Gabbro.Core.Ast.LowLevel.ModuleLoad
