module

public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Platform.S.IdealS

/-
  What a thread leaves behind on machine S: an exit never leaves a region somebody ended without that end being ordered
  before it, the durable region included (`NoLeak.ended_ordered`); and a completed flush touches only bytes that
  persist (`flush_touches`).
-/

@[expose] public section

namespace Gabbro.Core.S

/-- A region ended between its allocation and an exit of a thread that holds it has an end that happens before the
    exit, whether the region is durable or not. -/
theorem NoLeak.ended_ordered {tr : STrace} {img : SImage} {s : SState} (h : NoLeak tr img s) {i k base : Nat}
    (he : (tr.ends i k ∨ tr.endsEnd s i k) ∧ (tr.thread i = some k ∨ ∃ s kt, tr[i]? = some (s, SEv.trap kt)) ∨
      ∃ d, tr.thread i = some k ∧ tr.op img i = some (.switchDomain d)) (hh : HoldsAt tr img k base i) {c f z l : Nat}
    (ha : Allocates tr img c base z l) (hl : ∀ m s' l', c < m → m < i → ¬ Allocates tr img m base s' l') (hc : c < f)
    (hf : f < i) (hr : EndsRegion tr img f base) : ∃ g, c < g ∧ EndsRegion tr img g base ∧ SHb tr img g i := by
  obtain ⟨c', z', l', h1, h2, h3, h4⟩ := h.1 i k base he hh
  have hcc : c' = c := by
    rcases Nat.lt_trichotomy c' c with h5 | h5 | h5
    · exact (h3 c z l h5 (Nat.lt_trans hc hf) ha).elim
    · exact h5
    · exact (hl c' z' l' h5 h2 h1).elim
  rw [hcc] at h4
  rcases h4 with ⟨g, h5⟩ | ⟨-, h5, -⟩
  · exact ⟨g, h5⟩
  · exact ⟨f, hc, hr, h5 f hc hf hr⟩

theorem flush_touches {img : SImage} {os : Os} {hw : SHw} {u : SState} {k addr v a : Nat}
    {ws : List (Nat × Nat × Nat)} (h : (implS img os hw).touches u (some (.flushDone k addr, ws)) a = true ∨
      (implS img os hw).touches u (some (.flushTorn k addr v, ws)) a = true) : os.persistent a = true := by
  rcases h with h | h <;> exact (decide_eq_true_iff.mp h).2.2

end Gabbro.Core.S
