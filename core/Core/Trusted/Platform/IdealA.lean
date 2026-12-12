module

public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Ideal

/-
  Machine A read as an implementation of the ideal run (PERFECT-MODEL §8 step M4): which steps
  another context or the outside can see, and the refinement statement for A. The classification
  follows `implS` for S, adapted to A's events: an `act` step is made by its context and shown
  exactly when `visibleTo` marked its reference step visible at the state before it; an outside
  step is made by the environment and shown (an answer arriving, an outside write, a host
  allocation, a grant or share, a write-back, a crash), except a fault of memory, which is an
  error step, shown as an error; a transient run is the hardware's, made by the environment,
  invisible, and not a probe (it changes the timing cell); the outside touching a shared timing
  cell is shown (other contexts' clocks read it); a glitch is an error step of the environment
  striking the context whose register it changes. A `preempt` reference step inside an `act`
  forces the preempted context out. A crash ends every context. There are no probes and no
  peeks on A: no environment step reads a context's or the shared state without changing it
  (outside reads are not steps of A, and a clock read is the reading context's own step).
  The refinement statement `RefinesIdealA` is stated here as the target of the Sim
  reduction for A (the next M4 step); the generic construction does not refine for arbitrary
  machines (`race_not_refines`), so its proof is a proof about A's steps, not a corollary.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The implementation machine A of a code, its declarations and a hardware choice, read as an
    `IdealRun.Impl` for the ideal construction. -/
def implA (code : Code) (decl : Decl) (hw : Hw) : IdealRun.Impl where
  State := CSys
  Label := CEv
  step u l v := CStep code decl hw u l v
  actor _ l := match l with
    | some (.act c ..) => some c
    | _ => none
  visible l := match l with
    | some (.act _ _ vis ..) => vis
    | some (.env (.fault ..)) => false
    | some (.env _) => true
    | some (.noise ..) => true
    | _ => false
  error l := match l with
    | some (.glitch ..) => true
    | some (.env (.fault ..)) => true
    | _ => false
  probe := fun _ => none
  strikes l := match l with
    | some (.glitch c ..) => some c
    | _ => none
  forces l := match l with
    | some (.act c (some (.preempt _ c')) ..) => if c' = c then none else some c'
    | _ => none
  endsAll l := match l with
    | some (.env .crash) => true
    | _ => false
  peek := fun _ => false

theorem implA_step {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} {l : Option CEv} :
    (implA code decl hw).step u l v ↔ CStep code decl hw u l v :=
  Iff.rfl

theorem implA_actor_act {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx}
    {r : Option Step} {vis : Bool} {d cell w : Nat} :
    (implA code decl hw).actor u (some (.act c r vis d cell w)) = some c :=
  rfl

theorem implA_actor_env {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {r : Step} :
    (implA code decl hw).actor u (some (.env r)) = none :=
  rfl

theorem implA_visible_act {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx}
    {r : Option Step} {vis : Bool} {d cell w : Nat} :
    (implA code decl hw).visible (some (.act c r vis d cell w)) = vis :=
  rfl

theorem implA_visible_spec {code : Code} {decl : Decl} {hw : Hw} {c : Ctx}
    {pc n cell w : Nat} {sc : List TChoice} :
    (implA code decl hw).visible (some (.spec c pc n cell w sc)) = false :=
  rfl

theorem implA_error_glitch {code : Code} {decl : Decl} {hw : Hw} {c : Ctx}
    {pc : Nat} {r : Reg} {v : Nat} {cap : Cap} :
    (implA code decl hw).error (some (.glitch c pc r v cap)) = true :=
  rfl

theorem implA_error_fault {code : Code} {decl : Decl} {hw : Hw} {l : Loc} {v : Nat} :
    (implA code decl hw).error (some (.env (.fault l v))) = true :=
  rfl

theorem implA_strikes_glitch {code : Code} {decl : Decl} {hw : Hw} {c : Ctx}
    {pc : Nat} {r : Reg} {v : Nat} {cap : Cap} :
    (implA code decl hw).strikes (some (.glitch c pc r v cap)) = some c :=
  rfl

theorem implA_endsAll_crash {code : Code} {decl : Decl} {hw : Hw} :
    (implA code decl hw).endsAll (some (.env .crash)) = true :=
  rfl

theorem implA_forces_preempt {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c c' : Ctx}
    {vis : Bool} {d cell w : Nat} :
    (implA code decl hw).forces (some (.act c (some (.preempt c c')) vis d cell w)) =
      (if c' = c then none else some c') :=
  rfl

/-- Refinement on A (statement): from every starting state, every run of the code shows the
    visible steps of an ideal run of `implA` that leaves suspended only contexts the run leaves
    inside a unit, takes the same glitch and memory faults in the units they struck in, and
    ends every context at a crash. The proof is the Sim reduction for A, the next M4 step. -/
def RefinesIdealA (code : Code) (decl : Decl) (hw : Hw) : Prop :=
  ∀ s, IdealRun.RefinesIdeal (implA code decl hw) s

end Gabbro.Core.Ref
