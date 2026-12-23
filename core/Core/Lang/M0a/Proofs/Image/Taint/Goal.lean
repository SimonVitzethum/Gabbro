module

public import Core.Lang.M0a.Proofs.Goal.MachineS
public import Core.Lang.M0a.Proofs.Image.Taint.Program

/-
  The legs on S that read the labels and answers of a run, as the goal takes them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include ha hr ho

theorem runs_noDownFlow : OnRuns M fun tr img _ _ => S.NoDownFlow tr img :=
  fun _ ht _ hh _ hos _ _ hrun hout _ => (OnS.image_taint M ha hr ho ht hos hh hrun hout).noDownFlow

theorem runs_storesWithinLabel : OnRuns M fun tr img _ _ => S.StoresWithinLabel tr img :=
  fun _ ht _ hh _ hos _ _ hrun hout _ => (OnS.image_taint M ha hr ho ht hos hh hrun hout).storesWithinLabel

theorem runs_answersCurrent : OnRuns M fun tr img _ _ => S.AnswersCurrent tr img :=
  fun _ ht _ hh _ hos _ _ hrun hout _ => (OnS.image_taint M ha hr ho ht hos hh hrun hout).answersCurrent

end Gabbro.Core.Lang.M0a
