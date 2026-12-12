module

public import Core.Trusted.Platform.S.Trace

@[expose] public section

namespace Gabbro.Core.S

/-- An ending step lies in the trace: `ends` at `i` already bounds `i`, so a `Fin`-indexed form would
    add nothing; thread indices stay `Nat`, threads being an unbounded slot map. -/
theorem STrace.ends_lt {tr : STrace} {i k : Nat} (h : tr.ends i k) : i < tr.length := by
  have hi : ∃ s e, tr[i]? = some (s, e) := by
    rcases h with ⟨s, _, _, _, _, _, hi, -, -⟩ | ⟨s, _, hi, -, -⟩
    · exact ⟨s, _, hi⟩
    · exact ⟨s, _, hi⟩
  obtain ⟨_, _, hi⟩ := hi
  by_contra hc
  have hge : tr.length ≤ i := by omega
  rw [List.getElem?_eq_none_iff.mpr hge] at hi
  cases hi

end Gabbro.Core.S
