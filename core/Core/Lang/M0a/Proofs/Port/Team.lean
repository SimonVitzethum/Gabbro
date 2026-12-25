module

public import Core.Lang.M0a.Proofs.Front.Held
public import Core.Lang.M0a.Proofs.Decls.Rows
public import Core.Lang.M0a.Proofs.Port.OnA
public import Core.Lang.M0a.Proofs.Port.OnB

/-
  Portability of a program with any number of contexts: each run of it on one hardware choice has one on another choice
  of the same world in which every context does the same, on machine A (`Prog.sameA`) and on machine B (`Prog.sameB`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.AB

variable {p : Prog} {hw hw' : Hw}

/-- On machine A, from any state. -/
theorem Prog.sameA (hp : p.Ok) (W : Port.SameWorld hw hw') {u v : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u es v) :
    ∃ es' v', ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw') u es' v' ∧
      ∀ c, Port.thread c (readRun u.ref [] (emitted CEv.emit es)) =
        Port.thread c (readRun u.ref [] (emitted CEv.emit es')) :=
  Port.port_run W (fun _ _ h => (Prog.heldForm h).team) hp.headed.random h (Port.ButClock.refl _) rfl fun _ => rfl

/-- On machine B. -/
theorem Prog.sameB (hp : p.Ok) (W : Port.SameWorld hw hw') (hf : hw.faults = false) {x : Execution}
    (hd : x.durRegion = none) (X : ExecutionOf (elaborateText p.text) hw (Decl.ofText p.text).outside
      (Decl.ofText p.text).device (Decl.ofText p.text).clearance (domainsOfText p.text) x) :
    ∃ y, ExecutionOf (elaborateText p.text) hw' (Decl.ofText p.text).outside (Decl.ofText p.text).device
      (Decl.ofText p.text).clearance (domainsOfText p.text) y ∧ y.durRegion = none ∧ SameThreads Ev.untimed x y := by
  obtain ⟨y, _, _, P, Y⟩ := Port.port_execution W hf (fun _ _ h => (Prog.heldForm h).team) hp.headed.device hd X
  exact ⟨y, Y, P.dury, Port.sameThreads_ported P⟩

end Gabbro.Core.Lang.M0a
