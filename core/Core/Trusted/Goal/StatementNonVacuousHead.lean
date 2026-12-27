module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Goal.StatementBase

/- The head of `CodeModel.NonVacuous` (see `Goal.StatementNonVacuous`): premise witnesses and every
    proven and refuted occurrence up to the image-list refuter. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The head of `CodeModel.NonVacuous`: accepted programs exist and selected rows hold; every S/A/B event,
    step and transient kind occurs in an accepted run up to the image-list refuter. -/
def CodeModel.NonVacuousHead (M : CodeModel) : Prop :=
  (∃ p, M.accepts p) ∧
  -- The crypto bundle is not vacuous for an accepted text: some accepted text with a keyed
  -- operation or allocation stands under hardware whose selected rows hold (row 23 included).
  (∃ p h, M.accepts p ∧ CryptoTrigger M p ∧ M.rowsHold p h) ∧
  -- The determinism witness carries runs: two distinct A runs of a deterministic accepted text whose allocator
  -- instance bases differ only by the renaming `θ` (`x ≠ y`, so it moves an allocation base); an allocation and a send
  -- occur, and the course of a context is non-empty, so `DeterministicRuns` meets its premise with a real course.
  (∃ p h x y θ, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧
    h.cpuFaults = false ∧ M.execsA p h x ∧ M.execsA p h y ∧ x ≠ y ∧ Function.Injective θ ∧
    y.size = x.size ∧ (∀ i, y.event i = (x.event i).map (Ev.renamed θ)) ∧
    y.po = x.po ∧ y.handoff = x.handoff ∧ y.domain0 = x.domain0 ∧
    (∃ i c b s g o l k pu d ly shp, x.event i = some (.alloc c b s g o l k pu d ly shp)) ∧
    (∃ i c m ch r a, x.event i = some (.send c m ch r a)) ∧
    (∃ c n es, x.CourseIn (M.decl p).outside c n es ∧ es ≠ [])) ∧
  (∃ p h ℓ tr, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    Trace (M.step p h) (M.init p) tr ∧
    ¬ (M.readOf p tr).SecretsZero (M.decl p).outside (M.decl p).clearance ℓ ∧ ∃ c ch q v t,
      (Obs.sent c ch q v, t) ∈ (M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
        (M.decl p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ) ∧
  (∃ p h ℓ x, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧ M.execsB p h x ∧
    ¬ x.SecretsZero (M.decl p).outside (M.decl p).clearance ℓ ∧
    ∃ c ch q v t, (Obs.sent c ch q v, t) ∈ x.lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
      (M.decl p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ) ∧
  (∃ p os hw ℓ tr, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧
    (∃ y ∈ S.inputs (M.simage p) false ℓ tr, y.2.1 ≠ 0) ∧
    ∃ ch q v b t, S.SObs.out ch q v b t ∈ S.observe (M.simage p) hw ℓ tr) ∧
  (∃ p h k pt, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ h.faults = true ∧ 0 < k ∧
    ∃ x, M.execsA p h x ∧ x.FaultsAtMost k ∧ ∃ i l v, x.event i = some (.fault l v)) ∧
  (∃ p os hw k pt, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ (M.decl p).faults = some (k, pt) ∧
    hw.faults = true ∧ 0 < k ∧ ∃ tr, S.Runs (M.simage p) os hw tr ∧ 0 < S.faultsIn tr ∧ S.faultsIn tr ≤ k) ∧
  (∃ p h state label n c, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧ h.crashes = false ∧
    h.fair = true ∧ 0 < h.fairBound ∧ 19 ∈ M.rowsOf p ∧
    (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
      (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
      (∀ c pc r v cap npc, label m ≠ some (.glitchPc c pc r v cap npc)) ∧
      label m ≠ some (.env .crash) ∧ label m ≠ some (.env .crashWarm)) ∧
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
    FairRun (M.code p) (M.decl p) h state label ∧ (state n).ref.started c = true ∧ (M.decl p).outside c = false ∧
      deviceCtx p c = false ∧
    (state n).ref.ended c = false) ∧
  -- The SC witness carries a real program write (not only the empty execution): a write access
  -- by a context that is no outside party, so `NoOutsideWrites` is non-vacuous here.
  (∃ p h x, M.accepts p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧ M.execsB p h x ∧
    x.NoOutsideWrites (M.decl p).outside ∧
    ∃ i hh e a d, x.event i = some (.access hh e a d) ∧ e.kind.writes = true ∧
      (M.decl p).outside e.ctx = false) ∧
  (∃ p h x, M.accepts p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧ M.execsB p h x ∧
    h.mca = true ∧ ¬ x.NoOutsideWrites (M.decl p).outside) ∧
  -- The portability witness binds the step: `h` and `h'` agree on every field the leg pins and differ in `dur` at an
  -- instruction a reachable state of `M.step p h` is about to execute (`pc` its address, `w`/`v` the timing-cell state
  -- and control view of that step), whose tick carries `h`'s duration: the untimed portability leg is exercised on a
  -- pair whose difference the step observes.
  (∃ p h h', M.accepts p ∧ M.rowsHold p h ∧ M.rowsHold p h' ∧ h ≠ h' ∧ h.confined = h'.confined ∧ h.hash = h'.hash ∧
    h.mac = h'.mac ∧ h.keyOf = h'.keyOf ∧
    h.faults = h'.faults ∧ h.cpuFaults = h'.cpuFaults ∧ h.crashes = h'.crashes ∧ h.pageWords = h'.pageWords ∧
    (h'.mca = true → h.mca = true) ∧ Code.ClockFree (M.code p) ∧
    (∃ pc ins w v s t e c, (M.code p).instr pc = some ins ∧ (s.ctl c).pc = pc ∧
      w = s.uarch (h.timingCell (s.ref.dom c)) ∧ v = ctlView s.ref (s.ctl c) ins ∧
      h.dur ins w v ≠ h'.dur ins w v ∧ Reaches (M.step p h) (M.init p) s ∧
      M.step p h s (some e) t ∧ Step.tick c (h.dur ins w v) ins.readsArrival ∈ CEv.emit e)) ∧
  -- The A-to-B coupling is witnessed jointly: one accepted text and hardware stand under an A
  -- run with an event and under the B execution that run couples to (the same execution).
  (∃ p h x, M.accepts p ∧ M.rowsHold p h ∧ M.execsA p h x ∧ M.execsB p h x ∧
    ∃ i e, x.event i = some e) ∧
  -- The composition witnesses carry the composition legs' fault gate (`faults = false ∧
  -- cpuFaults = false` for every composed program's hardware, `GabbroGoal` on A and B; the S
  -- chain witness carries the same gate on its `SHw`), so they meet the legs as stated.
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    state 0 = ((fun k => M.init (ps.getD k "")), []) ∧
    (∀ t, SysStep (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w (state t) (label t)
      (state (t + 1))) ∧
    SystemFair (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w state label ∧
    (∀ k, k < ps.length → (hs k).fair = true ∧ 0 < (hs k).fairBound) ∧
    (∀ t, ¬ Broken w ps.length state label t) ∧
    LinksFlow (fun k => M.decl (ps.getD k "")) w ∧
    ∃ t k, (deliver (w.out k) (label t k)).isSome) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (xs : Nat → Execution) (dlv : DlvB),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w
      ∧
    SysExecB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => (M.decl (ps.getD k "")).qlabel)
      (fun k => (hs k).authenticLink) ps.length w xs dlv ∧
      SysIntactB w ps.length xs dlv ∧
    LinksFlow (fun k => M.decl (ps.getD k "")) w ∧ ∃ k i j, dlv k i j = true) ∧
  (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink) (trs : Nat → S.STrace)
    (dlv : Nat → Nat → Option Nat), w ≠ [] ∧
    (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧
      S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    (∀ k, k < ps.length → (hws k).faults = false ∧ (hws k).cpuFaults = false) ∧
    S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧ (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
    S.SysRun (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlv ∧
    ∃ l ∈ w, ∃ e ∈ l.ends, ∃ i j v, dlv e.1 i = some j ∧ S.SendsOn (M.simage (ps.getD e.1 "")) (trs e.1) i e.2.1 v ∧
    ∃ kk tt th, S.AtEndS (fun k => M.simage (ps.getD k "")) oss hws trs kk tt th ∧ th.done = false ∧
      ∀ k, k < ps.length → ∀ (i : Nat) (s : S.SState), (trs k)[i]? ≠ some (s,
        S.SEv.crash) ∧ (trs k)[i]? ≠ some (s, S.SEv.crashWarm)) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (xs : Nat → Nat → Execution) (dlvs : Nat → DlvB),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    SysChainB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => (M.decl (ps.getD k "")).qlabel)
      (fun k => (hs k).authenticLink) ps.length w xs dlvs ∧
    SystemFairB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => (M.decl (ps.getD k "")).qlabel)
      (fun k => (hs k).authenticLink) ps.length w xs dlvs ∧
    (∀ t k i, k < ps.length → (xs t k).event i ≠ some .crash ∧ (xs t k).event i ≠ some .crashWarm) ∧
    (∀ k, k < ps.length → (hs k).fair = true ∧ 0 < (hs k).fairBound)) ∧
  (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink) (trs : Nat → Nat → S.STrace)
    (dlvs : Nat → Nat → Nat → Option Nat), w ≠ [] ∧
    (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧
      S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧ (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
    (∀ k, k < ps.length → (hws k).faults = false ∧ (hws k).cpuFaults = false) ∧
    S.SysChainS (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlvs ∧
    S.FairSysS (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlvs ∧
    (∀ t k (i : Nat) (s : S.SState), k < ps.length → (trs t k)[i]? ≠ some (s,
      S.SEv.crash) ∧ (trs t k)[i]? ≠ some (s, S.SEv.crashWarm)) ∧
    (∀ k, k < ps.length → (oss k).fairSched = true ∧ 0 < (oss k).fairBound)) ∧
  M.WaitsGroupWitnessA ∧ M.WaitsGroupWitnessB ∧ M.WaitsGroupWitnessS ∧
  (∃ p h k state label i c n, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.crashes = false ∧
    h.cpuFaults = false ∧
    h.fair = true ∧ k = h.fairBound ∧ 19 ∈ M.rowsOf p
    ∧ IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
    0 < k ∧ BoundedFairRun (M.code p) (M.decl p) h k state label ∧ (∃ N', ∀ m,
      N' ≤ m → label m ≠ some (.env .crash) ∧ label m ≠ some (.env .crashWarm)) ∧
    (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
      (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
      (∀ c pc r v cap npc, label m ≠ some (.glitchPc c pc r v cap npc))) ∧
    (state i).ref.started c = true ∧
    (M.decl p).outside c = false ∧ deviceCtx p c = false ∧ (state i).ref.ended c = false ∧ (M.decl p).share ((state
      i).ref.dom c) = some n ∧ 0 < n) ∧
  (∃ p h xs n c, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧ h.crashes = false ∧
    h.fair = true ∧ 0 < h.fairBound ∧ 19 ∈ M.rowsOf p ∧ ChainB
    (M.execsB p h) xs ∧
    FairChainB (M.execsB p h) xs ∧ (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
      (∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) ∧
      (∀ c pc r v h npc, chainEvent xs m ≠ some (.glitchPc c pc r v h npc)) ∧
      chainEvent xs m ≠ some .crash ∧ chainEvent xs m ≠ some .crashWarm) ∧
    (M.decl p).outside c = false ∧ deviceCtx p c = false ∧ (xs n).StartedThisStart c ∧ (xs n).NotEnded c) ∧
  (∃ p h b xs k c d n, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.crashes = false ∧ h.cpuFaults = false ∧
    h.fair = true ∧ b = h.fairBound ∧ 19 ∈ M.rowsOf p ∧ ChainB (M.execsB p h) xs ∧
    0 < b ∧ BoundedFairChainB (M.execsB p h) (fun d => ((M.decl p).outside d || deviceCtx p d) && !(deviceCtx p d)) b xs
      ∧ (∃ N', ∀ m, N' ≤ m → chainEvent xs m ≠ some .crash ∧
        chainEvent xs m ≠ some .crashWarm) ∧ (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some
        (.fault l v)) ∧ (∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) ∧
        (∀ c pc r v h npc, chainEvent xs m ≠ some (.glitchPc c pc r v h npc))) ∧
    (M.decl p).outside c = false ∧ deviceCtx p c = false ∧ (M.decl p).share d = some n ∧ 0 < n ∧
    (xs k).StartedThisStart c ∧ (xs k).LastDomain c d ∧ (xs k).NotEnded c) ∧
  (∃ p os hw st lb n k t, M.accepts p ∧ M.hwOkS p hw ∧ hw.faults = false ∧ hw.cpuFaults = false ∧ S.OsOk (M.scontract p)
    os ∧ os.fairSched = true ∧ 0 < os.fairBound ∧ 19 ∈ M.rowsOfS p ∧
    S.InfRun (M.simage p) os hw st lb ∧ S.Fair (M.simage p) os hw st lb ∧
    (∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ (∀ k r v, lb m ≠ .glitch k r v) ∧
      (∀ k r v npc fl, lb m ≠ .glitchPc k r v npc fl) ∧ lb m ≠ .crash ∧ lb m ≠ .crashWarm) ∧
    (st n).threads k = some t ∧
    t.done = false) ∧
  (∃ p os hw b st lb n k t d sh, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    os.fairSched = true ∧ b = os.fairBound ∧ 19 ∈ M.rowsOfS p ∧
    S.InfRun (M.simage p) os hw st lb ∧ S.BoundedFair (M.simage p) os hw b st lb ∧
    (∃ N, ∀ m, N ≤ m → lb m ≠ .crash ∧ lb m ≠ .crashWarm) ∧
    (∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ (∀ k r v, lb m ≠ .glitch k r v) ∧
      (∀ k r v npc fl, lb m ≠ .glitchPc k r v npc fl)) ∧ (st n).threads k = some t ∧
    t.done = false ∧ (M.simage p).decl.share d = some sh ∧ S.DomainAt (S.prefixOf st lb (n + 1)) (M.simage p) k n d) ∧
  (∀ e : S.SEv, (∀ k r v, e ≠ .glitch k r v) → (∀ k, e ≠ .trap k) →
    (∀ party a v, e ≠ .undWrite party a v) → (∀ party a, e ≠ .undRead party a) →
    (∀ k r v, e ≠ .undSet k r v) → (∀ k npc, e ≠ .undRip k npc) →
    (∀ k r v, e ≠ .undRegRead k r v) → (∀ k v, e ≠ .undFlagsRead k v) →
    (∀ k v, e ≠ .undFlagsSet k v) → (∀ vp ps sz, e ≠ .aliasPage vp ps sz) →
    (∀ k rip nxt, e ≠ .physObsCF k rip nxt) → (∀ a v, e ≠ .copyOut a v) →
    (∀ a v, e ≠ .physObs a v) → e ≠ .restore → e ≠ .crashWarm → (∀ v, e ≠ .clockJump v) → (∀ k, e ≠ .resetDev k) →
    (∀ k v, e ≠ .hwFlip k v) → e ≠ .fork → (∀ k r v npc fl, e ≠ .glitchPc k r v npc fl) →
    ∃ p os hw, ∃ tr : S.STrace, ∃ (i : Nat) (st : S.SState)
    (e' : S.SEv), M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧
    tr[i]? = some (st, e') ∧ e'.ctorIdx = e.ctorIdx) ∧
  (∀ ch : S.SpecStep, (∀ q v, ch ≠ .divFault q v) → ∃ p os hw, ∃ tr : S.STrace, ∃ (i k : Nat) (st : S.SState) (t :
    S.Thread) (ch' : S.SpecStep)
      (sc : List S.SpecStep) (obs : List (Nat × Nat × Nat)), M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, .spec k (ch' :: sc) obs) ∧ st.threads k = some t ∧
    ch'.Fits (M.simage p).code hw (st.sampleOf hw k) st.starts t st.mem ∧ ch'.ctorIdx = ch.ctorIdx) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ (i k a : Nat) (st : S.SState) (sc : List S.SpecStep) (obs : List (Nat × Nat × Nat)),
    M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧
    tr[i]? = some (st, .spec k sc obs) ∧ (1, a, 0) ∈ obs) ∧
  (∀ src : S.Src, ∃ p os hw, ∃ tr : S.STrace, ∃ (i : Nat) (st : S.SState) (src' : S.Src), M.accepts p ∧
    M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧ src'.ctorIdx = src.ctorIdx ∧
    ((∃ v, tr[i]? = some (st, .sampled src' v)) ∨
      ∃ k t sc obs, tr[i]? = some (st, .spec k (.sample src' :: sc) obs) ∧ st.threads k = some t ∧
        (S.SpecStep.sample src').Fits (M.simage p).code hw (st.sampleOf hw k) st.starts t st.mem)) ∧
  -- `physCF` shows only on hardware without row 26, which every accepted text selects; `NonVacuous` has its run.
  (∀ o : S.SObs, (∀ a v t, o ≠ .hostRead a v t) → (∀ t, o ≠ .trap t) → (∀ k r n t, o ≠ .physCF k r n t) →
    ∃ p os hw ℓ, ∃ tr : S.STrace, ∃ o' : S.SObs, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ o' ∈ S.observe (M.simage p) hw ℓ tr ∧ o'.ctorIdx = o.ctorIdx) ∧
  (∀ o : S.SOpV, ∃ p os hw, ∃ tr : S.STrace, ∃ i, ∃ o' : S.SOpV, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os
    ∧
    S.Runs (M.simage p) os hw tr ∧ tr.op (M.simage p) i = some o' ∧ o'.ctorIdx = o.ctorIdx) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ i k ch q v, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr.output (M.simage p) i k ch q v) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ i k ch q v, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr.output (M.simage p) i k ch q v ∧
    (M.simage p).io.blind = true ∧ ¬ S.DeclaredRelease tr (M.simage p) i k ch ∧
    ¬ S.LFlows (tr.outLabel (M.simage p) i k) 0) ∧
  (∀ j, j < (M.AList "" hwZero []).length → j ∉ aBuiltIn → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
    h.faults = false ∧ h.cpuFaults = false ∧ h.noUndeclaredAccess = true ∧ h.noRestore = true ∧ h.imageIntact = true ∧
    ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧ ¬ (M.AList p h es).getD j True) ∧
  (∀ j, j < (M.BList "" hwZero (Execution.ofList [] fun _ => 0)).length → j ∉ bBuiltIn → ∃ p h, ¬ M.accepts p ∧
    WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧ h.noUndeclaredAccess = true ∧
    h.noRestore = true ∧ h.imageIntact = true ∧ ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD j True) ∧
  (∀ j, j < (sRunList [] (M.simage "") S.shwZero (S.SState.start S.genericOs)).length → ∃ p os hw tr s, ¬ M.accepts p ∧
    WellFormedText p ∧ M.hwOkS p hw ∧
    S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧ S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧
    S.OutsideKeeps tr (M.simage p) hw hw.confined ∧ ¬
      (sRunList tr (M.simage p) hw s).getD j True) ∧
  (∀ j, j < (sImageList (M.simage "") ⟨fun _ _ _ _ _ _ _ => False, fun _ _ _ => none, fun _ => false,
    fun _ => false, fun _ => 0, ⟨false, false, false, false, false, false⟩, fun _ _ _ _ _ => 0,
    fun _ _ _ _ => ⟨false, false, false,
    false, false, false⟩, fun _ _ => none,
      fun _ _ => 0, fun _ => ⟨false, false, false, false, false, false⟩, fun _ _ regs _ => regs, fun _ _ _ f =>
        f, fun _ _ => false, fun _ _ _ => none, fun _ => false, true, 1, true, fun _ => 0, true, true,
      fun _ _ => false, fun _ _ => none, fun _ _ => false, [], fun _ _ => none⟩
      ⟨false, false, none, false, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0,
        false, false, false, false,
        false, false, fun _ => false, 4096,
          false, false, false, true, true, true, true, false, false, false, fun _ => false, false, true,
          false, false, false, fun _ => false, fun _ _ => false⟩).length →
    ∃ p os hw, ¬ M.accepts p ∧ WellFormedText p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
      ¬ (sImageList (M.simage p) os hw).getD j True)

end Gabbro.Core.Goal
