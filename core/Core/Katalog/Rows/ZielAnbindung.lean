module
public import Core.Katalog.Ziel
public import Core.Katalog.Rows.Typen

@[expose] public section

namespace Gabbro.Core.Katalog

/-- The added timing field does not constrain an existing platform row: every current target
    declares no shared timing state at all. -/
theorem Plattform.timing_leer (p : Plattform) : p.ziel.timing = [] := by
  cases p <;> rfl

theorem Plattform.timing_gut (p : Plattform) : TimingRow.gut p.ziel.timing := by
  rw [Plattform.timing_leer p]
  unfold TimingRow.gut
  refine ⟨?_, ?_⟩
  · simp only [List.map_nil, List.nodup_nil]
  · exact List.forall_mem_nil (fun s : SharedTimingState => s.name ≠ "")

end Gabbro.Core.Katalog
