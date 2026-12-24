module

public import Core.Trusted.Runs.Fair
public import Core.Trusted.Axiomatic.Liveness

/-
  What the row `lineDelivered` (54) leaves open. It promises that no controller is taken over by its bus side and that
  the controllers are scheduled fairly, nothing more: a machine that delivers a line later, more than once or without a
  cause meets it as well (`LinesKept.late` on A, `LinesKept.lateB` on B).
-/

public section

namespace Gabbro.Core

/-- **On A a machine may deliver late and more than once.** The steps of a run that keeps its controllers may come in
    any order, each any number of times, with silence and any other step of the outside between them, a raise of a line
    without a cause among them: the controllers are still kept. -/
theorem Ref.LinesKept.late {decl : Ref.Decl} {hw : Ref.Hw} {label label' : Nat → Option Ref.CEv}
    (h : Ref.LinesKept decl hw label)
    (hl : ∀ n, label' n = none ∨ (∃ m, label' n = label m) ∨
      ∃ r, label' n = some (.env r) ∧ ∀ c c' shp, r ≠ .preempt c c' shp) : Ref.LinesKept decl hw label' := by
  intro h54 n c shp hc hn
  rcases hl n with h1 | ⟨m, h1⟩ | ⟨r, h1, h2⟩
  · cases h1.symm.trans hn
  · exact h h54 m c shp hc (h1.symm.trans hn)
  · cases h1.symm.trans hn
    exact h2 _ _ _ rfl

/-- **On B a machine may deliver late and more than once**, as on A. -/
theorem Axiomatic.LinesKept.lateB {xs xs' : Nat → Axiomatic.Execution} {delivers : Ref.Ctx → Bool} {delivered : Bool}
    (h : Axiomatic.LinesKept xs delivers delivered)
    (hl : ∀ n i e, (xs' n).event i = some e → (∃ m j, (xs m).event j = some e) ∨
      ∀ c c' hs shp, e ≠ .preempt c c' hs shp) : Axiomatic.LinesKept xs' delivers delivered := by
  intro h54 n i c hs shp hc hn
  rcases hl n i _ hn with ⟨m, j, h1⟩ | h1
  · exact h h54 m j c hs shp hc h1
  · exact h1 _ _ _ _ rfl

end Gabbro.Core
