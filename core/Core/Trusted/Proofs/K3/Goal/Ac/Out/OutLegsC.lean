module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutLegsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.OutNV

/-!
  The last A legs of `p_out` from a free start (and canonically): crash
  consistency and images, bounds, budgets, ask-once, spawn-once, lock
  exclusivity, declared releases, reaches, protocols, declared switches, and
  the last four conjuncts of race freedom.
-/

/-- Crash consistency of a free-start `p_out` run: recovery holds everywhere. -/
theorem k3m1_out_crashConsistentFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    CrashConsistent (M.decl p_out) s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> first
        | exact True.intro
        | (intro img _; exact out_decl_recover_true img))

/-- Crash consistency of a canonical `p_out` run. -/
theorem k3m1_out_crashConsistent {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    CrashConsistent (M.decl p_out) (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_crashConsistentFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Crash images of a free-start `p_out` run satisfy recovery. -/
theorem k3m1_out_crashImagesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    CrashImages (M.decl p_out) s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k _ img _
  exact out_decl_recover_true img

/-- Crash images of a canonical `p_out` run satisfy recovery. -/
theorem k3m1_out_crashImages {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    CrashImages (M.decl p_out) (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_crashImagesFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Declared bounds in a free-start `p_out` run. -/
theorem k3m1_out_boundsFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    BoundsMet (M.decl p_out) s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact out_boundsMetAt

/-- Declared bounds in a canonical `p_out` run. -/
theorem k3m1_out_bounds {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    BoundsMet (M.decl p_out) (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_boundsFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Budgets in a free-start `p_out` run: none is declared. -/
theorem k3m1_out_budgetsFree {M : CodeModel} (_hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    BudgetsMet (M.decl p_out).budget s (emitted CEv.emit es) := by
  intro h _ _ _ s ctl _ _ _ _ es u _ d b hb
  change (Decl.ofText p_out).budget d = some b at hb
  rw [out_decl_budget_none] at hb
  cases hb

/-- Budgets in a canonical `p_out` run: none is declared. -/
theorem k3m1_out_budgets {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    BudgetsMet (M.decl p_out).budget (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_budgetsFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Ask-once in a free-start `p_out` run: no question is asked. -/
theorem k3m1_out_askOnceFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    AskOnceRun s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- Ask-once in a canonical `p_out` run. -/
theorem k3m1_out_askOnce {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    AskOnceRun (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_askOnceFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Spawn-once in a free-start `p_out` run: no context is spawned. -/
theorem k3m1_out_spawnOnceFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    SpawnOnceRun s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- Spawn-once in a canonical `p_out` run. -/
theorem k3m1_out_spawnOnce {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    SpawnOnceRun (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_spawnOnceFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Lock exclusivity in a free-start `p_out` run: no lock is acquired. -/
theorem k3m1_out_lockExclusiveFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    LockExclusiveRun (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr i j c c' l r r' _ hi
  have hallowed := out_hallowed hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  exact absurd rfl (out_free_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi)))

/-- Lock exclusivity in a canonical `p_out` run. -/
theorem k3m1_out_lockExclusive {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    LockExclusiveRun (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_lockExclusiveFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Declared releases in a free-start `p_out` run: every send is unreleased. -/
theorem k3m1_out_releasesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    ReleasesDeclared (M.decl p_out) s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> first
        | exact True.intro
        | (intro hrel; cases hrel))

/-- Declared releases in a canonical `p_out` run. -/
theorem k3m1_out_releases {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    ReleasesDeclared (M.decl p_out) (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_releasesFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Declared reaches in a free-start `p_out` run: no reach is declared. -/
theorem k3m1_out_reachFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    ReachKept { (M.decl p_out) with outside :=
      fun c => (M.decl p_out).outside c || deviceCtx p_out c }
      s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> first
        | exact True.intro
        | (intro rr hrr; change (Decl.ofText p_out).reach _ = some rr at hrr;
            rw [out_decl_reach_none] at hrr; cases hrr))

/-- Declared reaches in a canonical `p_out` run. -/
theorem k3m1_out_reach {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    ReachKept { (M.decl p_out) with outside :=
      fun c => (M.decl p_out).outside c || deviceCtx p_out c }
      (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_reachFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Protocols in a free-start `p_out` run: none is declared. -/
theorem k3m1_out_protocolsFree {M : CodeModel} (_hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    ProtocolsKept (M.decl p_out).protocol (emitted CEv.emit es) := by
  intro h _ _ _ s ctl _ _ _ _ es u _ ch ts hch
  change (Decl.ofText p_out).protocol ch = some ts at hch
  rw [out_decl_protocol_none] at hch
  cases hch

/-- Protocols in a canonical `p_out` run: none is declared. -/
theorem k3m1_out_protocols {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    ProtocolsKept (M.decl p_out).protocol (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_protocolsFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Declared domain switches in a free-start `p_out` run: none occurs. -/
theorem k3m1_out_switchesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    SwitchesDeclared (M.decl p_out) s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- Declared domain switches in a canonical `p_out` run. -/
theorem k3m1_out_switches {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    SwitchesDeclared (M.decl p_out) (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_switchesFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- The last four conjuncts of race freedom in a free-start `p_out` run. -/
theorem k3m1_out_raceRestFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    (∀ i f c cap e shp, (emitted CEv.emit es)[i]? = some (.endCtx c shp) →
      cap ∈ (s.after ((emitted CEv.emit es).take i)).held c →
      ((emitted CEv.emit es)[f]?).bind Step.capEnded = some e → e.loc = cap.loc →
        e.gen = cap.gen → f < i →
        StepHb (emitted CEv.emit es) f i) ∧
    (∀ i c d' z cz e shp, (emitted CEv.emit es)[i]? = some (.switchDomain c d' shp) →
      (emitted CEv.emit es)[z]? = some (.erase cz e) → z < i →
      (∃ l b g, ((s.after ((emitted CEv.emit es).take i)).dom c, l, b, g) ∈
        (s.after ((emitted CEv.emit es).take z)).secretWrites ∧ e.loc ≤ l ∧
        l < e.loc + (((s.after ((emitted CEv.emit es).take z)).cells e.loc).elim
          1 Cell.size)) →
      StepHb (emitted CEv.emit es) z i) ∧
    (∀ w z c v ev a d cz e, (emitted CEv.emit es)[w]? = some (.access c v ev a d) →
      ev.kind.writes = true → (emitted CEv.emit es)[z]? = some (.erase cz e) →
      w < z → e.loc ≤ ev.loc →
      ev.loc < e.loc + (((s.after ((emitted CEv.emit es).take z)).cells e.loc).elim
        1 Cell.size) →
      (∀ k, w < k → k < z → (emitted CEv.emit es)[k]? ≠ some .crash) →
      StepHb (emitted CEv.emit es) w z) ∧
    ∀ i f c d' cap e shp, (emitted CEv.emit es)[i]? = some (.switchDomain c d' shp) →
      cap ∈ (s.after ((emitted CEv.emit es).take i)).held c →
      ((emitted CEv.emit es)[f]?).bind Step.capEnded = some e → e.loc = cap.loc →
        e.gen = cap.gen → f < i → StepHb (emitted CEv.emit es) f i := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  have hallowed := out_hallowed hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  refine ⟨fun i f c cap e _shp hi _ _ _ _ _ =>
      absurd rfl (out_free_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
    fun i c d' z cz e _shp hi _ _ _ =>
      absurd rfl (out_free_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
    fun w z c v ev a d cz e _ _ hj _ _ _ _ =>
      absurd rfl (out_free_ne_erase (hallowed _ (List.mem_of_getElem? hj))),
    fun i f c d' cap e _shp hi _ _ _ _ _ =>
      absurd rfl (out_free_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩

/-- The last four conjuncts of race freedom in a canonical `p_out` run. -/
theorem k3m1_out_raceRest {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    (∀ i f c cap e shp, (emitted CEv.emit es)[i]? = some (.endCtx c shp) →
      cap ∈ ((M.start p_out).after ((emitted CEv.emit es).take i)).held c →
      ((emitted CEv.emit es)[f]?).bind Step.capEnded = some e → e.loc = cap.loc →
        e.gen = cap.gen → f < i →
        StepHb (emitted CEv.emit es) f i) ∧
    (∀ i c d' z cz e shp, (emitted CEv.emit es)[i]? = some (.switchDomain c d' shp) →
      (emitted CEv.emit es)[z]? = some (.erase cz e) → z < i →
      (∃ l b g, (((M.start p_out).after ((emitted CEv.emit es).take i)).dom c, l, b, g) ∈
        ((M.start p_out).after ((emitted CEv.emit es).take z)).secretWrites ∧ e.loc ≤ l ∧
        l < e.loc + ((((M.start p_out).after ((emitted CEv.emit es).take z)).cells
          e.loc).elim 1 Cell.size)) →
      StepHb (emitted CEv.emit es) z i) ∧
    (∀ w z c v ev a d cz e, (emitted CEv.emit es)[w]? = some (.access c v ev a d) →
      ev.kind.writes = true → (emitted CEv.emit es)[z]? = some (.erase cz e) →
      w < z → e.loc ≤ ev.loc →
      ev.loc < e.loc + ((((M.start p_out).after ((emitted CEv.emit es).take z)).cells
        e.loc).elim 1 Cell.size) →
      (∀ k, w < k → k < z → (emitted CEv.emit es)[k]? ≠ some .crash) →
      StepHb (emitted CEv.emit es) w z) ∧
    ∀ i f c d' cap e shp, (emitted CEv.emit es)[i]? = some (.switchDomain c d' shp) →
      cap ∈ ((M.start p_out).after ((emitted CEv.emit es).take i)).held c →
      ((emitted CEv.emit es)[f]?).bind Step.capEnded = some e → e.loc = cap.loc →
        e.gen = cap.gen → f < i → StepHb (emitted CEv.emit es) f i :=
  fun h hrows hf hc {es u} hr => k3m1_out_raceRestFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr



end Gabbro.Core.Goal.M1.Ac
