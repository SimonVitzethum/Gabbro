module

public import Core.Trusted.Proofs.AB.Runtime.Seen

/-
  The runtime of B holds for the reading of a code run that keeps A's guarantees, crashes included: second
  part of the proof that A's runs are B's executions.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The happens-before order of the reading of a code run that keeps A's guarantees goes forward. -/
theorem reading_hb_forward {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw)) (hg : RunGuarantees decl (State.empty dom) run) :
    ∀ i j, Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) i j → i < j :=
  fun _ _ hb => hb_forward_of (ofList_po_forward _ dom)
    (reading_sw_forward dom horig rfl hg.confinement hg.outsideCleared hg.faithful) hb

/-- The reading of a code run that keeps A's guarantees satisfies every runtime axiom of B. -/
theorem reading_runtime {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw))
    (hg : RunGuarantees decl (State.empty dom) run) :
    Runtime (Execution.ofList (readRun (State.empty dom) [] run) dom) :=
  ⟨reading_disjoint dom hg.memorySafe, reading_freshGen _ run dom,
    reading_readsFrom horig hg.memorySafe (reading_hb_forward horig hg),
    reading_coherent hg.memorySafe (reading_hb_forward horig hg) (reading_freshGen _ run dom),
    reading_lockExclusive hg.lockDiscipline dom, reading_asked horig (reading_hb_forward horig hg),
    reading_fresh hg.memorySafe (reading_hb_forward horig hg) (reading_freshGen _ run dom),
    reading_crashTotal _ dom⟩

end Gabbro.Core.AB
