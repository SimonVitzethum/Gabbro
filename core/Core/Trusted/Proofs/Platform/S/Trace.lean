module

public import Core.Trusted.Platform.S.Trace

@[expose] public section

namespace Gabbro.Core.S

/-- An ending step lies in the trace: `ends` at `i` already bounds `i`, so a `Fin`-indexed form would
    add nothing; thread indices stay `Nat`, threads being an unbounded slot map. -/
theorem STrace.ends_lt {tr : STrace} {i k : Nat} (h : tr.ends i k) : i < tr.length := by
  obtain ⟨s, k', n, args, r, ps, hi, -, -⟩ := h
  by_contra hc
  have hge : tr.length ≤ i := by omega
  rw [List.getElem?_eq_none_iff.mpr hge] at hi
  cases hi

end Gabbro.Core.S
