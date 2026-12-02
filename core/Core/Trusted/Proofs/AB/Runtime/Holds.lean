module

public import Core.Trusted.Proofs.AB.Runtime.Lock

/-
  The runtime of B holds for the reading of a crash-free code run that keeps A's guarantees: second part of
  the proof that A's runs are B's executions.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The reading of a crash-free code run that keeps A's guarantees satisfies every runtime axiom of B. -/
theorem reading_runtime {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw)) (hnc : ∀ r ∈ run, r ≠ .crash)
    (hg : RunGuarantees decl (State.empty dom) run) :
    Runtime (Execution.ofList (readRun (State.empty dom) [] run) dom) :=
  ⟨reading_disjoint dom hg.memorySafe, reading_freshGen _ run dom,
    reading_readsFrom horig hnc hg.confinement hg.outsideCleared hg.faithful,
    reading_coherent horig hnc hg.confinement hg.outsideCleared hg.faithful,
    reading_lockExclusive hg.lockDiscipline dom, reading_asked horig⟩

end Gabbro.Core.AB
