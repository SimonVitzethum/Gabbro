module

public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Pair
public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Stores

/-
  The guarantees of a run on S that single programs break on hardware that does nothing of its own.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- Each of these guarantees fails in a run of a refused text, and nothing but the text is at fault: the hardware makes
    no fault, no undeclared access and no restore, and the image is intact. -/
theorem tidy_refuted : ∀ j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28],
    TidyRefuted j := by
  have h0 := load_runs (named_speaks load_named)
  have h1 := twice_runs (named_speaks twice_named)
  have h2 := meet_runs (named_speaks meet_named)
  have h3 := clause_runs (named_speaks clause_named)
  have h4 := send_runs (named_speaks send_named)
  have hs : List.Forall TidyRefuted [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28] :=
    ⟨h0.1, h1.1, h2.1, unlock_run (named_speaks unlock_named), forge_run (named_speaks forge_named),
      share_run (named_speaks share_named), keep_run (named_speaks keep_named), quit_run (named_speaks quit_named),
      h1.2, nosy_run (named_speaks nosy_named), h3.1, h3.2, hold_run (named_speaks hold_named),
      crash_run (named_speaks crash_named), h4.1, h4.2, again_run, lone_run (named_speaks lone_named),
      spill_run (named_speaks spill_named), stale_run (named_speaks stale_named), h0.2, h2.2⟩
  exact List.forall_iff_forall_mem.mp hs

end Gabbro.Core.Lang.M0a
