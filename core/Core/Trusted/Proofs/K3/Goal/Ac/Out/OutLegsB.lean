module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutLegsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.OutNV

/-!
  The remaining A legs of `p_out` from a free start (and canonically): the
  per-step legs that hold at every allowed step, disjointness' companions
  (bounds, budgets, crash images, protocols), lock exclusivity, and the last
  four conjuncts of race freedom (vacuous: no end, switch or erasure occurs).
-/

/-- The bounds of `p_out` hold at every step: no memory or hold limit is
    declared, so every clause of `boundsMetAt` is vacuous. -/
theorem out_boundsMetAt {s : State} {r : Step} :
    boundsMetAt (Decl.ofText p_out) s r := by
  refine ⟨?_, ?_, ?_⟩
  · intro d lim hlim
    rw [out_decl_memLimit_none] at hlim
    cases hlim
  · intro l lim c rank hlim _
    rw [out_decl_holdLimit_none] at hlim
    cases hlim
  · intro c d _shp _ l lim rank hlim
    rw [out_decl_holdLimit_none] at hlim
    cases hlim

/-- Every step of a free-start `p_out` run satisfies the per-step predicate `Pc`
    when every allowed step does. -/
theorem out_allowed_leg {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_out h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart s)
    (hdom : s.dom = M.initDom p_out) (hdurr : s.durRegion = durableOfText p_out)
    (hctl : AdmissibleCtl (M.code p_out) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u)
    {Pc : State → Step → Prop}
    (hPc : ∀ (st : State) (r : Step), AllowedOutFree h r → Pc st r) :
    AllSteps s (emitted CEv.emit es) Pc :=
  allSteps_allowed_gen (out_hallowed hE h hrows hf hc s ctl hs hdom hdurr hctl hr) hPc

/-- TOCTOU freedom of a free-start `p_out` run. -/
theorem k3m1_out_toctouFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    ToctouFree s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- TOCTOU freedom of a canonical `p_out` run. -/
theorem k3m1_out_toctou {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    ToctouFree (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_toctouFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Erasure in a free-start `p_out` run. -/
theorem k3m1_out_erasureFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    Erasure (M.decl p_out).outside s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- Erasure in a canonical `p_out` run. -/
theorem k3m1_out_erasure {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    Erasure (M.decl p_out).outside (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_erasureFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Lock discipline of a free-start `p_out` run. -/
theorem k3m1_out_lockDisciplineFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    LockDiscipline s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- Lock discipline of a canonical `p_out` run. -/
theorem k3m1_out_lockDiscipline {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    LockDiscipline (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_lockDisciplineFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Answer provenance in a free-start `p_out` run. -/
theorem k3m1_out_askProvFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    AskProvenance s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- Answer provenance in a canonical `p_out` run. -/
theorem k3m1_out_askProv {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    AskProvenance (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_askProvFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Constant-time comparisons in a free-start `p_out` run. -/
theorem k3m1_out_constTimeFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    ConstTime (M.decl p_out).constDuration s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- Constant-time comparisons in a canonical `p_out` run. -/
theorem k3m1_out_constTime {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    ConstTime (M.decl p_out).constDuration (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_constTimeFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Declared clauses in a free-start `p_out` run. -/
theorem k3m1_out_clausesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    ClausesHold s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  exact out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- Declared clauses in a canonical `p_out` run. -/
theorem k3m1_out_clauses {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    ClausesHold (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_clausesFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Requirements in a free-start `p_out` run: none occurs. -/
theorem k3m1_out_requiredFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    Required s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  have hallowed := out_hallowed hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  refine ⟨out_allowed_leg hE hrows hf hc hs hdom hdurr hctl hr (by
    intro st r hr
    rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
      ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
      ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
      ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
    fun i c p hi => absurd rfl (out_free_ne_require
      (hallowed _ (List.mem_of_getElem? hi)))⟩

/-- Requirements in a canonical `p_out` run: none occurs. -/
theorem k3m1_out_required {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    Required (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_requiredFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

end Gabbro.Core.Goal.M1.Ac
