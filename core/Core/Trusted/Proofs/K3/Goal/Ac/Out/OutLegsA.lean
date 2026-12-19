module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutPredA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.OutNV

/-!
  The A legs of `p_out` from a free start (and, by the canonical start being a free
  start, canonically): the state-reading legs from the combined predicate
  `OutStepPred`, the remaining per-step legs from the allowed-step classification,
  disjointness from the reference invariant after every prefix, and the vacuous
  legs from the declarations (no budget, limit or protocol; recovery everywhere).
  Confinement holds of every emitted step: the outside preemption, the one step
  the combined predicate excepts, carries `noSignals = false` in its classification
  (`out_free_preempt_noSignals`) while row `22` of `p_out` gives `noSignals = true`,
  so it never occurs in a run of `p_out` (without row `22` it would break
  confinement, see `OutRefuteA`). The first conjunct of race freedom is in
  `OutRaceB`.
-/

/-- The combined predicate on the emitted run of a free-start `p_out` run. -/
theorem out_allSteps_pred {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    AllSteps s (emitted CEv.emit es) (OutStepPred h) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  obtain ⟨hconf1, hpw, -, hdma, hflush, -⟩ := out_rowsFacts hE hrows
  have hstepEq : M.step p_out h =
      CStep (elaborateText p_out) (Decl.ofText p_out) h := by
    simp only [CodeModel.step, CodeModel.decl, out_code_eq hE]
  rw [hstepEq] at hr
  have hinit : InvOutFree h ⟨s, ctl, fun _ => 0, []⟩ :=
    invOutFree_init hE hs hdom hdurr hctl
  exact (out_allSteps_reaches hpw hconf1 hdma hflush hf hc
    (fun hu hstep => outStepPred_event hpw hconf1 hdma hflush hf hc hu hstep)
    hinit hr).2

/-- The emitted steps of a free-start `p_out` run are allowed steps. -/
theorem out_hallowed {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    ∀ st ∈ emitted CEv.emit es, AllowedOutFree h st := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  obtain ⟨hconf1, hpw, -, hdma, hflush, -⟩ := out_rowsFacts hE hrows
  have hstepEq : M.step p_out h =
      CStep (elaborateText p_out) (Decl.ofText p_out) h := by
    simp only [CodeModel.step, CodeModel.decl, out_code_eq hE]
  rw [hstepEq] at hr
  have hinit : InvOutFree h ⟨s, ctl, fun _ => 0, []⟩ :=
    invOutFree_init hE hs hdom hdurr hctl
  exact (out_class_reaches hpw hconf1 hdma hflush hf hc hinit hr).2.2

/-- The outside preemption of `p_out`, where an allowed step is one, carries
    `noSignals = false`: its classification has it, because an outside `preempt`
    step occurs only on hardware without row `22`. -/
theorem out_free_preempt_noSignals {hw : Hw} {r : Step} (hr : AllowedOutFree hw r)
    {shp : Label} (hpre : r = .preempt 1 0 shp) : hw.noSignals = false := by
  rw [hpre] at hr
  rcases hr with ⟨b, d, h⟩ | ⟨d, h⟩ | ⟨b, g, d, h⟩ | ⟨b, g, h⟩ | ⟨b, g, h⟩ |
    ⟨b, g, shp, h⟩ | ⟨q, h⟩ | ⟨cap, ev, h, -⟩ | ⟨m, h, -⟩ | ⟨loc, gen, h⟩ |
    ⟨⟨_shp, h⟩, hsig⟩ | ⟨base, size, pup, h, -⟩ | ⟨dd, cap, h, -⟩ |
    ⟨dd, cap, h, -⟩ | ⟨d, rd, h⟩ | ⟨cell, w, h⟩ | h | ⟨l, h⟩ |
    ⟨pc, n, cell, w, sc, ds, h⟩ | ⟨cell, w, h⟩ <;> first
      | exact hsig
      | simp only [reduceCtorEq] at h

/-- An allowed step of `p_out` is no wrap. -/
theorem out_free_ne_wrap {hw : Hw} {r : Step} (hr : AllowedOutFree hw r) {c : Ctx}
    {key : Cap} {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step of `p_out` is no requirement. -/
theorem out_free_ne_require {hw : Hw} {r : Step} (hr : AllowedOutFree hw r) {c : Ctx}
    {p : Nat} : r ≠ .require c p := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step of `p_out` is no lock acquisition. -/
theorem out_free_ne_lockAcquire {hw : Hw} {r : Step} (hr : AllowedOutFree hw r)
    {c : Ctx} {l rk : Nat} : r ≠ .lockAcquire c l rk := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step of `p_out` ends no context. -/
theorem out_free_ne_endCtx {hw : Hw} {r : Step} (hr : AllowedOutFree hw r) {c : Ctx} :
    r ≠ .endCtx c shp := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step of `p_out` switches no domain. -/
theorem out_free_ne_switchDomain {hw : Hw} {r : Step} (hr : AllowedOutFree hw r)
    {c : Ctx} {d : Domain} : r ≠ .switchDomain c d shp := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step of `p_out` is no erasure. -/
theorem out_free_ne_erase {hw : Hw} {r : Step} (hr : AllowedOutFree hw r) {c : Ctx}
    {via : Cap} : r ≠ .erase c via := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step of `p_out` spawns no context. -/
theorem out_free_ne_spawn {hw : Hw} {r : Step} (hr : AllowedOutFree hw r)
    {c c' dom : Nat} : r ≠ .spawn c c' dom := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step of `p_out` is no comparison or cryptographic step. -/
theorem out_free_ne_ctEq {hw : Hw} {r : Step} (hr : AllowedOutFree hw r) {c : Ctx}
    {a b : Cap} {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step of `p_out` reads no word by comparison, nonce or wrap. -/
theorem out_free_not_readsMem {hw : Hw} {r : Step} (hr : AllowedOutFree hw r)
    {l : Loc} : ¬ r.ReadsMem l := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> exact h

/-- An allowed step of `p_out` writes no word by wrapping. -/
theorem out_free_not_writesMem {hw : Hw} {r : Step} (hr : AllowedOutFree hw r)
    {l : Loc} : ¬ r.WritesMem l := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, shp, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨_shp, rfl⟩, -⟩ | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> exact h

/-- Memory safety of a free-start `p_out` run. -/
theorem k3m1_out_memorySafeFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    MemorySafe s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr k st hk).1

/-- Memory safety of a canonical `p_out` run. -/
theorem k3m1_out_memorySafe {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    MemorySafe (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_memorySafeFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- No downward flow in a free-start `p_out` run. -/
theorem k3m1_out_noDownFlowFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    NoDownFlow s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr k st hk).2.1

/-- No downward flow in a canonical `p_out` run. -/
theorem k3m1_out_noDownFlow {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    NoDownFlow (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_noDownFlowFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Faithfulness of a free-start `p_out` run. -/
theorem k3m1_out_faithfulFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    Faithful s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr k st hk).2.2.2.1

/-- Faithfulness of a canonical `p_out` run. -/
theorem k3m1_out_faithful {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    Faithful (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_faithfulFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Typing of a free-start `p_out` run. -/
theorem k3m1_out_typedFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    TypedRun s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr k st hk).2.2.2.2.1

/-- Typing of a canonical `p_out` run. -/
theorem k3m1_out_typed {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    TypedRun (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_typedFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Stores of a free-start `p_out` run stay within the label of their cell. -/
theorem k3m1_out_storesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    StoresWithinLabelRun s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr
    k st hk).2.2.2.2.2.1

/-- Stores of a canonical `p_out` run stay within the label of their cell. -/
theorem k3m1_out_stores {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    StoresWithinLabelRun (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_storesFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Reads of a free-start `p_out` run are from real writes. -/
theorem k3m1_out_readsFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    ReadsFromRealRun s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr
    k st hk).2.2.2.2.2.2.1

/-- Reads of a canonical `p_out` run are from real writes. -/
theorem k3m1_out_reads {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    ReadsFromRealRun (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_readsFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Outside clearance in a free-start `p_out` run. -/
theorem k3m1_out_outsideClearedFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    OutsideCleared (M.decl p_out) h s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr
    k st hk).2.2.2.2.2.2.2.1

/-- Outside clearance in a canonical `p_out` run. -/
theorem k3m1_out_outsideCleared {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    OutsideCleared (M.decl p_out) h (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_outsideClearedFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Every emitted step of a free-start `p_out` run satisfies confinement: the
    outside preemption the combined predicate excepts never occurs, because its
    classification needs `noSignals = false` and row `22` gives `true`. -/
theorem k3m1_out_confinementFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    Confinement s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  rcases (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr
    k st hk).2.2.2.2.2.2.2.2.1 with hconf | hpre
  · exact hconf
  · exfalso
    obtain ⟨-, -, -, -, -, hnosig⟩ := out_rowsFacts hE hrows
    obtain ⟨shp, hpre⟩ := hpre
    have hsig := out_free_preempt_noSignals
      (out_hallowed hE h hrows hf hc s ctl hs hdom hdurr hctl hr st
        (List.mem_of_getElem? hk)) hpre
    rw [hnosig] at hsig
    cases hsig

/-- Confinement of a canonical `p_out` run. -/
theorem k3m1_out_confinement {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    Confinement (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_confinementFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Every share of a free-start `p_out` run passes a usable handle. -/
theorem k3m1_out_sharesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    SharesConfinedRun s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr
    k st hk).2.2.2.2.2.2.2.2.2.1

/-- Every share of a canonical `p_out` run passes a usable handle. -/
theorem k3m1_out_shares {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    SharesConfinedRun (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_sharesFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Leak freedom of a free-start `p_out` run. -/
theorem k3m1_out_leakFreeFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    LeakFree s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  exact (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr
    k st hk).2.2.2.2.2.2.2.2.2.2.1

/-- Leak freedom of a canonical `p_out` run. -/
theorem k3m1_out_leakFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    LeakFree (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_leakFreeFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Crash scoping of a free-start `p_out` run. -/
theorem k3m1_out_crashScopedFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    CrashScoped (durableOfText p_out) (M.decl p_out).outside s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr k st hk
  have hp := out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr hctl hr k st hk
  exact ⟨hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Crash scoping of a canonical `p_out` run. -/
theorem k3m1_out_crashScoped {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    CrashScoped (durableOfText p_out) (M.decl p_out).outside (M.start p_out)
      (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_crashScopedFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Cryptographic hygiene of a free-start `p_out` run. -/
theorem k3m1_out_cryptoFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    CryptoHygienic s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  have hallowed := out_hallowed hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  refine ⟨fun k st hk => (out_allSteps_pred hE h hrows hf hc s ctl hs hdom hdurr
      hctl hr k st hk).2.2.1,
    fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
      absurd rfl (out_free_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
    fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
      absurd rfl (out_free_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
    fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
      absurd rfl (out_free_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩

/-- Cryptographic hygiene of a canonical `p_out` run. -/
theorem k3m1_out_crypto {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    CryptoHygienic (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_cryptoFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

/-- Disjointness of a free-start `p_out` run. -/
theorem k3m1_out_disjointFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_out →
      s.durRegion = durableOfText p_out → AdmissibleCtl (M.code p_out) ctl →
    ∀ {es u}, ReachesBy (M.step p_out h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    DisjointRun s (emitted CEv.emit es) := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  obtain ⟨hconf1, hpw, -, hdma, hflush, -⟩ := out_rowsFacts hE hrows
  have hstepEq : M.step p_out h =
      CStep (elaborateText p_out) (Decl.ofText p_out) h := by
    simp only [CodeModel.step, CodeModel.decl, out_code_eq hE]
  rw [hstepEq] at hr
  have hinit : InvOutFree h ⟨s, ctl, fun _ => 0, []⟩ :=
    invOutFree_init hE hs hdom hdurr hctl
  refine ⟨fun n hn b cell hcell => ?_, fun n hn b b' cell cell' hb hb' hne hst hst' => ?_⟩
  · have hinv := outRefInv_after_take_emitted hpw hconf1 hdma hflush hf hc hinit hr hn
    obtain ⟨hsz, hbnd, -, -, -, -, -, -, -⟩ :=
      hinv.2.2.2.2.2.2.2.2.2.1 b cell hcell
    exact ⟨hsz, hbnd⟩
  · have hinv := outRefInv_after_take_emitted hpw hconf1 hdma hflush hf hc hinit hr hn
    exact hinv.2.2.2.2.2.2.2.2.2.2.1 b b' cell cell' hb hb' hne hst hst'

/-- Disjointness of a canonical `p_out` run. -/
theorem k3m1_out_disjoint {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_out h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_out h) (M.init p_out) es u →
    DisjointRun (M.start p_out) (emitted CEv.emit es) :=
  fun h hrows hf hc {es u} hr => k3m1_out_disjointFree hE h hrows hf hc _ _
    (admissibleStart_codeModel_start _) rfl rfl (admissibleCtl_init _) hr

end Gabbro.Core.Goal.M1.Ac
