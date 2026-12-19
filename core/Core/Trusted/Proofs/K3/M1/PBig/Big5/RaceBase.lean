module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Disjoint
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Classification corollaries and happens-before helpers for the race freedom of a
  `p_big` run (assignment K3-BA2).
-/

/-- A classified step is performed by context `0` or by context `1`. -/
theorem pBig_formX_ctx {h : Hw} {s : State} {st : Step} (hf : PBigFormX h s st) :
    st.ctx = 0 ∨ st.ctx = 1 := by
  rcases hf.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, hc⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq <;>
    first
      | exact Or.inl hc
      | exact Or.inl rfl
      | exact Or.inr rfl

/-- A classified step using a handle is performed by context `0` without a hardware
    fault, or by context `1`. -/
theorem pBig_formX_capUsed {h : Hw} {s : State} {st : Step} (hf : PBigFormX h s st)
    {u : Cap} (hu : st.capUsed = some u) :
    (st.ctx = 0 ∧ st.ofHw = false) ∨ st.ctx = 1 := by
  rcases hf.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, hc⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq <;>
    first
      | exact Or.inl ⟨hc, rfl⟩
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr rfl
      | cases hu

/-- A classified step ending a cell is performed by context `0` without a hardware
    fault. -/
theorem pBig_formX_capEnded {h : Hw} {s : State} {st : Step} (hf : PBigFormX h s st)
    {e : Cap} (he : st.capEnded = some e) :
    st.ctx = 0 ∧ st.ofHw = false := by
  rcases hf.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, hc⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq <;>
    first
      | exact ⟨hc, rfl⟩
      | exact ⟨rfl, rfl⟩
      | cases he

/-- A classified mark step is by context `0` at point `0`. -/
theorem pBig_formX_mark_ctx {h : Hw} {s : State} {c : Ctx} {p : Nat}
    (hf : PBigFormX h s (.mark c p)) : c = 0 ∧ p = 0 := by
  rcases hf.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, hc⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, rfl⟩

/-- A classified requirement step is by context `0` at point `0`. -/
theorem pBig_formX_require_ctx {h : Hw} {s : State} {c : Ctx} {p : Nat}
    (hf : PBigFormX h s (.require c p)) : c = 0 ∧ p = 0 := by
  rcases hf.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, hc⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, rfl⟩

/-- A classified step ending a context is by context `0`. -/
theorem pBig_formX_endCtx_ctx {h : Hw} {s : State} {c : Ctx}
    (hf : PBigFormX h s (.endCtx c shp)) : c = 0 := by
  rcases hf.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, hc⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq
  exact rfl

/-- Program order gives happens-before. -/
theorem pBig_hb_po {run : Run} {i j : Nat} {a b : Step} (hij : i < j)
    (hi : run[i]? = some a) (hj : run[j]? = some b) (hctx : a.ctx = b.ctx)
    (h1 : a.ofHw = false) (h2 : b.ofHw = false) : StepHb run i j :=
  StepHb.po hij hi hj hctx h1 h2

/-- A step happens before a later crash. -/
theorem pBig_hb_before_crash {run : Run} {i k : Nat} {a : Step} (hik : i < k)
    (hi : run[i]? = some a) (hk : run[k]? = some Step.crash) : StepHb run i k :=
  StepHb.sync ⟨hik, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a, hi⟩, hk⟩)))⟩

/-- A crash happens before a later step. -/
theorem pBig_hb_after_crash {run : Run} {k j : Nat} {b : Step} (hkj : k < j)
    (hk : run[k]? = some Step.crash) (hj : run[j]? = some b) : StepHb run k j :=
  StepHb.sync ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, ⟨b, hj⟩⟩))))⟩

/-- A crash between two steps orders them. -/
theorem pBig_hb_crash_between {run : Run} {i k j : Nat} {a b : Step}
    (hik : i < k) (hkj : k < j) (hk : run[k]? = some Step.crash)
    (hi : run[i]? = some a) (hj : run[j]? = some b) : StepHb run i j :=
  StepHb.trans (pBig_hb_before_crash hik hi hk) (pBig_hb_after_crash hkj hk hj)


end Gabbro.Core.Goal.M1
