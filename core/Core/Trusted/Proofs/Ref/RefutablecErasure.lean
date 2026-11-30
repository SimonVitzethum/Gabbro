module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- Erasure order is refuted by taking back a high cell that still holds data. -/
theorem erasureOrder_refutable : ∃ init run, ¬ ErasureOrder init run := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .data, purpose := 0, state := .live }
  let step : Step := .takeBack 0 cap
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 1 then some cell else none,
      word := fun l => if l = 1 then 5 else 0 }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [takeBackOrderAt] at h
  have hb := h cell rfl (by decide)
  change 5 = 0 at hb
  cases hb

end Gabbro.Core.Ref
