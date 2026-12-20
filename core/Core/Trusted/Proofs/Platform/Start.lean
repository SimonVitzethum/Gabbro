module

public import Core.Trusted.Platform.Start
public import Core.Trusted.Axiomatic.Thread.Base
public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Goal.Legs2

@[expose] public section

namespace Gabbro.Core.Ref

/-- A start is catalogue-conformant exactly when it is the start at its declared domains and
    durable region with its own durable contents: free contents in the region, zero outside. -/
theorem admissibleStart_iff (s : State) :
    AdmissibleStart s ↔ s = State.at s.dom s.durRegion s.durable := by
  constructor
  · intro h
    obtain ⟨hcells, hword, hheld, hended, hevents, helapsed, hnonces, hkeysUsed,
      hkeysOnce, hlocks, hasked, hmarked, hdurable, hdirty, hreceived, hprompted, haskedBy,
      hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
      hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner,
      hforced, hshapeLab, harchElapsed, hdevCache, hdevPending, hfreshFree⟩ := h
      hforced, hshapeLab, harchElapsed, hdevCache, hdevPending, hcopies, hphysSeen, hcapCtxs⟩ := h
    cases s
    simp only [State.at, State.empty, State.mk.injEq]
    exact ⟨hcells, hword, hheld, trivial, hended, hevents, helapsed, hnonces, hkeysUsed,
      hkeysOnce, hlocks, hasked, hmarked, hdurable, hdirty, hreceived, hprompted, haskedBy,
      hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
      hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner, hforced,
      trivial, hshapeLab, harchElapsed, hdevCache, hdevPending, hfreshFree⟩
  · intro h
    rw [h]
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      trivial, hshapeLab, harchElapsed, hdevCache, hdevPending, hcapCtxs, hcopies, hphysSeen⟩
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · funext l
      show (if (State.empty s.dom s.durRegion).inDurable l then s.durable l else 0) =
        (if (State.empty s.dom s.durRegion).inDurable l then
          (if (State.empty s.dom s.durRegion).inDurable l then s.durable l else 0) else 0)
      split <;> first | rfl | (split <;> rfl)
    · funext l
      show (if (State.empty s.dom s.durRegion).inDurable l then s.durable l else 0) =
        (if (State.empty s.dom s.durRegion).inDurable l then
          (if (State.empty s.dom s.durRegion).inDurable l then s.durable l else 0) else 0)
      split <;> first | rfl | (split <;> rfl)

/-- Every declared empty start is catalogue-conformant. -/
theorem admissibleStart_empty (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    AdmissibleStart (State.empty dom dur) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · funext l
    show (0 : Nat) = (if (State.empty dom dur).inDurable l then 0 else 0)
    cases hb : (State.empty dom dur).inDurable l <;> simp only [hb, Bool.false_eq_true, if_false, if_true]
  · funext l
    show (0 : Nat) = (if (State.empty dom dur).inDurable l then 0 else 0)
    cases hb : (State.empty dom dur).inDurable l <;> simp only [hb, Bool.false_eq_true, if_false, if_true]

/-- A catalogue-conformant start exists (for every declaration of domains and durable region). -/
theorem admissibleStart_satisfiable (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    ∃ s : State, AdmissibleStart s :=
  ⟨State.empty dom dur, admissibleStart_empty dom dur⟩

/-- The loader row of the catalogue: a loading function from a boot input (the declared
    domains and durable region) to a start, or failure, that drops no legal boot input —
    every declared start is delivered as the empty start at exactly its declared domains and
    durable region. The quantification is over all typed boot inputs; the text-declared ones
    (the `Decl.TextWords` readers) are among them. The skeleton's boot input is only
    (domains, durable region): start assignment and initial outside state (PERFECT-MODEL §2)
    enter with the `E`/`H` parameters. -/
def LoaderOk (load : (Ctx → Domain) → Option (Nat × Nat) → Option State) : Prop :=
  ∀ dom dur, load dom dur = some (State.empty dom dur)

/-- The loader that hands the declared start over unchanged. -/
def canonicalLoader (dom : Ctx → Domain) (dur : Option (Nat × Nat)) : Option State :=
  some (State.empty dom dur)

/-- Every declared start is delivered by a loader that drops nothing, as an admissible start. -/
theorem LoaderOk.delivers {load : (Ctx → Domain) → Option (Nat × Nat) → Option State}
    (h : LoaderOk load) (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    ∃ s, load dom dur = some s ∧ AdmissibleStart s :=
  ⟨State.empty dom dur, h dom dur, admissibleStart_empty dom dur⟩

/-- The loader row holds: the canonical loader drops no declared start. -/
theorem canonicalLoader_ok : LoaderOk canonicalLoader :=
  fun dom dur => rfl

/-- The free loader row holds: the canonical free loader drops no declared start. -/
theorem canonicalLoaderFree_ok : LoaderOkFree canonicalLoaderFree :=
  fun dom dur img => rfl

/-- The free loader row for state and controls holds of the canonical loader. -/
theorem canonicalLoaderFreeCtl_ok : LoaderOkFreeCtl canonicalLoaderFreeCtl :=
  fun code dom dur img => rfl

/-- The free entry controls are admissible: values zero, labels top. -/
theorem admissibleCtl_freeInit (code : Code) : AdmissibleCtl code (Ctl.freeInit code) := by
  intro c
  refine ⟨rfl, fun r => ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl⟩
  · exact Nat.two_pow_pos 64
  · exact Nat.two_pow_pos 64

/-- The free entry controls on B are admissible. -/
theorem admissibleTCtl_freeInit (code : Code) :
    Gabbro.Core.Axiomatic.AdmissibleTCtl code (Gabbro.Core.Axiomatic.TCtl.freeInit code) := by
  intro c
  refine ⟨rfl, fun r => ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl, rfl⟩
  · exact Nat.two_pow_pos 64
  · exact Nat.two_pow_pos 64

/-- The free loader delivers the empty start at zero contents. -/
theorem State.at_zero (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    State.at dom dur (fun _ => 0) = State.empty dom dur := by
  have hAdm : AdmissibleStart (State.at dom dur (fun _ => 0)) := by
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · funext l
      show (if (State.empty dom dur).inDurable l then (0 : Nat) else 0) =
        (if (State.empty dom dur).inDurable l then
          (if (State.empty dom dur).inDurable l then (0 : Nat) else 0) else 0)
      cases hb : (State.empty dom dur).inDurable l <;> simp only [hb, Bool.false_eq_true, if_false, if_true]
    · funext l
      show (if (State.empty dom dur).inDurable l then (0 : Nat) else 0) =
        (if (State.empty dom dur).inDurable l then
          (if (State.empty dom dur).inDurable l then (0 : Nat) else 0) else 0)
      cases hb : (State.empty dom dur).inDurable l <;> simp only [hb, Bool.false_eq_true, if_false, if_true]
  have h1 := (admissibleStart_iff (State.at dom dur (fun _ => 0))).mp hAdm
  have h2 := (admissibleStart_iff (State.empty dom dur)).mp (admissibleStart_empty dom dur)
  rw [h1]
  show State.at dom dur (fun l => if (State.empty dom dur).inDurable l then (fun _ => 0) l else 0) =
    State.empty dom dur
  have hF : (fun l => if (State.empty dom dur).inDurable l then (fun _ => 0) l else 0) =
      (fun _ => 0) := by
    funext l
    cases hb : (State.empty dom dur).inDurable l <;> simp only [hb, Bool.false_eq_true, if_false, if_true]
  rw [hF]
  exact h2.symm ▸ rfl

/-- The free-start premise bundle is satisfiable at every code, domains and durable region:
    the empty start, the free entry controls on A and B and the zero timing state. -/
theorem freeStartBundle_erfuellbar (code : Code) (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    ∃ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → Gabbro.Core.Axiomatic.TCtl),
      AdmissibleStart s ∧ s.dom = dom ∧ s.durRegion = dur ∧ AdmissibleCtl code ctl ∧
        Gabbro.Core.Axiomatic.AdmissibleTCtl code t0 :=
  ⟨State.empty dom dur, Ctl.freeInit code, fun _ => 0, Gabbro.Core.Axiomatic.TCtl.freeInit code,
    admissibleStart_empty dom dur, rfl, rfl, admissibleCtl_freeInit code, admissibleTCtl_freeInit code⟩

/-- A crash restart control exists on A (the free entry controls, per context). -/
theorem restartCtlOk_erfuellbar (code : Code) : ∃ ctl : Ctx → Ctl, RestartCtlOk code ctl :=
  ⟨Ctl.freeInit code, fun c => Or.inl (admissibleCtl_freeInit code c)⟩

/-- A mixed crash restart exists on A: context `0` canonical, every other free (or the reverse),
    so the per-context restart choice is not vacuous. -/
theorem restartCtlMixed_erfuellbar (code : Code) :
    ∃ ctl : Ctx → Ctl, RestartCtlOk code ctl ∧ ctl 0 = Ctl.init code 0 ∧
      AdmissibleCtlOne code 1 (ctl 1) :=
  ⟨fun c => if c = 0 then Ctl.init code c else Ctl.freeInit code c, fun c => by
    show AdmissibleCtlOne code c (if c = 0 then Ctl.init code c else Ctl.freeInit code c) ∨
      (if c = 0 then Ctl.init code c else Ctl.freeInit code c) = Ctl.init code c
    by_cases hc : c = 0
    · exact Or.inr (by rw [if_pos hc])
    · exact Or.inl (by rw [if_neg hc]; exact admissibleCtl_freeInit code c),
    by
      show (if (0 : Ctx) = 0 then Ctl.init code 0 else Ctl.freeInit code 0) = Ctl.init code 0
      rw [if_pos rfl],
    by
      show AdmissibleCtlOne code 1 (if (1 : Ctx) = 0 then Ctl.init code 1 else Ctl.freeInit code 1)
      rw [if_neg (by decide : ¬ ((1 : Ctx) = 0))]
      exact admissibleCtl_freeInit code 1⟩

/-- The free-start bundle with a B start image (`img`, `ua0`) is satisfiable, with the coupling
    relations exposed (`img = s.durable`, `ua0 = ua`, `CtlAgrees ctl t0`): the empty start, the
    free entry controls on A and B, zero durable contents and zero timing cells witness it. -/
theorem freeStartBundleImg_erfuellbar (code : Code) (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    ∃ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → Gabbro.Core.Axiomatic.TCtl)
      (img ua0 : Nat → Nat),
      AdmissibleStart s ∧ s.dom = dom ∧ s.durRegion = dur ∧ AdmissibleCtl code ctl ∧
        Gabbro.Core.Axiomatic.AdmissibleTCtl code t0 ∧ img = s.durable ∧ ua0 = ua ∧
        Gabbro.Core.Goal.CtlAgrees ctl t0 :=
  ⟨State.empty dom dur, Ctl.freeInit code, fun _ => 0, Gabbro.Core.Axiomatic.TCtl.freeInit code,
    fun _ => 0, fun _ => 0,
    admissibleStart_empty dom dur, rfl, rfl, admissibleCtl_freeInit code, admissibleTCtl_freeInit code,
    rfl, rfl, fun c => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl⟩⟩

/-- A crash restart control exists on B (the free entry controls). -/
theorem restartTCtlOk_erfuellbar (code : Code) (c : Ctx) :
    ∃ t' : Gabbro.Core.Axiomatic.TCtl, Gabbro.Core.Axiomatic.RestartTCtlOk code c t' :=
  ⟨Gabbro.Core.Axiomatic.TCtl.freeInit code c,
    Or.inl ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.two_pow_pos 64, Nat.two_pow_pos 64⟩, rfl, rfl⟩⟩

end Gabbro.Core.Ref
