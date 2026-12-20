module

public import Core.Trusted.Proofs.K3.Goal.FreeMem.FreeMemCrashA
public import Core.Trusted.Proofs.K3.M1.Inout2.MemGuaranteesA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees for `p_mem` from a free start: the canonical assembly of
  `MemGuaranteesA` over the free-start classification, with the state-reading
  predicates from `FreeMemPredA` and crash scoping from `FreeMemCrashA`; the
  allowed-step helpers are reused unchanged.
-/

/-- Disjointness of a `p_mem` run: after every prefix the reference invariant gives
    one live 512-word cell at most. -/
theorem disjointRun_memFree {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s0 : CSys} (hinit : MemInvFree base s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) s0 es u) :
    DisjointRun s0.ref (emitted CEv.emit es) := by
  refine ⟨fun n hn b cell hcell => ?_, fun n hn b b' cell cell' hb hb' hne hst hst' => ?_⟩
  · have hinv := memRefInvFree_after_take_emitted F hf hc hinit hr hn
    obtain ⟨hsize, -, -, -, -, -, -, hbound, -⟩ := hinv.2.2.2.2.2.1 b cell hcell
    exact ⟨by rw [hsize]; omega, by rw [hsize]; exact hbound⟩
  · have hinv := memRefInvFree_after_take_emitted F hf hc hinit hr hn
    have h6 := hinv.2.2.2.2.2.1
    have h7 := hinv.2.2.2.2.2.2.1
    have hlive : cell.state = .live := by
      rcases (h6 b cell hb).2.2.2.2.2.2.2.2 with hstate | hstate
      · exact hstate
      · exact absurd hstate hst
    have hlive' : cell'.state = .live := by
      rcases (h6 b' cell' hb').2.2.2.2.2.2.2.2 with hstate | hstate
      · exact hstate
      · exact absurd hstate hst'
    exact absurd (h7 b b' cell cell' hb hlive hb' hlive') hne

/-- No question is asked in a `p_mem` run. -/
theorem askOnceRun_memFree {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s0 : CSys} (hinit : MemInvFree base s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) s0 es u) :
    AskOnceRun s0.ref (emitted CEv.emit es) := by
  obtain ⟨-, -, hallowed⟩ := a_class_memFree F hf hc hinit hr
  exact allSteps_allowed_mem hallowed (by
    intro s r hr
    rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
      ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)

/-- Ask provenance in a `p_mem` run: no ask and no effect cites an answer. -/
theorem askProvenance_memFree {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s0 : CSys} (hinit : MemInvFree base s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) s0 es u) :
    AskProvenance s0.ref (emitted CEv.emit es) := by
  obtain ⟨-, -, hallowed⟩ := a_class_memFree F hf hc hinit hr
  exact allSteps_allowed_mem hallowed (by
    intro s r hr
    rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
      ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)

/-- The A guarantees conjunct of `GabbroGoal` for `p_mem`: every run keeps every
    guarantee. -/
theorem k3m1_memFam_aGuaranteesFree {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom txt →
      s.durRegion = durableOfText txt → AdmissibleCtl (M.code txt) ctl →
    ∀ {es u}, ReachesBy (M.step txt h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom txt h s es := by
  intro h _ hf hc s ctl hs hdom hdurr hctl es u hr
  have hinit : MemInvFree base ⟨s, ctl, fun _ => 0, []⟩ :=
    memInvFree_init F hs hdom (hdurr.trans F.durableF) hctl
  have hP0 : ∀ b g, ((⟨s, ctl, fun _ => 0, []⟩ : CSys).ctl 0).cap 1 = ⟨b, g, true⟩ →
      ∀ cell, (⟨s, ctl, fun _ => 0, []⟩ : CSys).ref.cells b = some cell →
        cell.state = .live → b ∈ (⟨s, ctl, fun _ => 0, []⟩ : CSys).ref.sinceStart := by
    intro b g _ cell hc _
    change s.cells b = some cell at hc
    rw [congrFun hs.1 b] at hc
    cases hc
  have hproto := F.protocolF
  have hreach := F.reachF
  have hbudget := F.budgetF
  have hmem := F.memLimitF
  have hhold := F.holdLimitF
  have hrecover := F.recoverF
  obtain ⟨-, -, hallowed⟩ := a_class_memFree F hf hc hinit hr
  have hask : AskOnceRun s (emitted CEv.emit es) :=
    askOnceRun_memFree F hf hc hinit hr
  have hdisj : DisjointRun s (emitted CEv.emit es) :=
    disjointRun_memFree F hf hc hinit hr
  refine ⟨?_, ⟨hdisj, ?_, ?_, hask, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨memorySafe_memFree F hf hc hinit hr,
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      noDownFlow_memFree F hf hc hinit hr,
      ⟨cryptoHygienicAt_memFree F hf hc hinit hr,
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (allowed_ne_wrap_mem (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (allowed_ne_wrap_mem (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (allowed_ne_wrap_mem (hallowed _ (List.mem_of_getElem? hi)))⟩,
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      askProvenance_memFree F hf hc hinit hr,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, faithful_memFree F hf hc hinit hr, ?_⟩
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_endCtx_mem (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (allowed_ne_switchDomain_mem (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e _ _ hj _ _ _ =>
        absurd rfl (allowed_ne_erase_mem (hallowed _ (List.mem_of_getElem? hj))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_switchDomain_mem (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, hj, hconf, -, -, -⟩ |
        ⟨u1, e1, hu1, he1, -, -, -, -⟩ | ⟨c, key, dest, e1, hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e1, -, hj, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, hi, hri, -, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e1, hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e1, hi, -, -, -, -⟩ |
        ⟨ri, l, c', e1, -, -, hj, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, l, cw, vw, ew, hi, hj, -, -, hfind, -, -, -⟩ |
        ⟨l, cw, vw, ew, c, v, ev, a, d, hi, hj, -, -, hfind, -, -, -⟩ |
        ⟨c, v, ev, c', e1, -, hj, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c', e1, hi, hj, hfind, -, -, -, -, -⟩)
      · exact hconf.2.1 ((allowed_access_ctx_mem
          (hallowed _ (List.mem_of_getElem? hi))).2.trans
          (allowed_access_ctx_mem (hallowed _ (List.mem_of_getElem? hj))).2.symm)
      · exact allowed_bind_capEnded_false_mem hallowed he1
      · exact allowed_ne_wrap_mem (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase_mem (hallowed _ (List.mem_of_getElem? hj)) rfl
      · rcases hri with hr1 | hr1
        · exact allowed_not_readsMem_mem (hallowed _ (List.mem_of_getElem? hi)) hr1
        · exact allowed_not_writesMem_mem (hallowed _ (List.mem_of_getElem? hi)) hr1
      · exact allowed_not_writesMem_mem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact allowed_ne_ctEq_mem (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_crypto_mem (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase_mem (hallowed _ (List.mem_of_getElem? hj)) rfl
      · have hlen := (List.getElem?_eq_some_iff.mp hj).1
        have hinv := memRefInvFree_after_take_emitted F hf hc hinit hr (n := j) (by omega)
        have hpend : (s.after ((emitted CEv.emit es).take j)).devPending = [] :=
          hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpend] at hfind
        cases hfind
      · have hlen := (List.getElem?_eq_some_iff.mp hi).1
        have hinv := memRefInvFree_after_take_emitted F hf hc hinit hr (n := i) (by omega)
        have hpend : (s.after ((emitted CEv.emit es).take i)).devPending = [] :=
          hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpend] at hfind
        cases hfind
      · exact allowed_ne_erase_mem (hallowed _ (List.mem_of_getElem? hj)) rfl
      · have hlen := (List.getElem?_eq_some_iff.mp hi).1
        have hinv := memRefInvFree_after_take_emitted F hf hc hinit hr (n := i) (by omega)
        have hpend : (s.after ((emitted CEv.emit es).take i)).devPending = [] :=
          hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpend] at hfind
        cases hfind
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowed_ne_require_mem
          (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> first | exact True.intro |
          exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allSteps_allowed_mem hallowed (by
        intro s r hr
        rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
          ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
  · intro i j c c' l r r' _ hi
    exact absurd rfl (allowed_ne_lockAcquire_mem (hallowed _ (List.mem_of_getElem? hi)))
  · exact typed_memFree F hf hc hinit hr
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
  · exact storesWithinLabel_memFree F hf hc hinit hr
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
  · exact readsFromReal_memFree F hf hc hinit hr
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> first | exact True.intro |
        exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> first | exact True.intro |
        exact fun rr hr' => by
          change (M.decl txt).reach 0 = some rr at hr'
          rw [hreach 0] at hr'
          cases hr')
  · exact mem_crashScopedFree F hf hc hinit hP0 hr
  · exact allSteps_allowed_mem hallowed (by
      intro s r hr
      rcases hr with ⟨b, d, _, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
        ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)

/-- The free-start A guarantees conjunct at `p_mem`. -/
theorem k3m1_mem_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_mem →
      s.durRegion = durableOfText p_mem → AdmissibleCtl (M.code p_mem) ctl →
    ∀ {es u}, ReachesBy (M.step p_mem h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_mem h s es :=
  k3m1_memFam_aGuaranteesFree (memFacts_p_mem hE)

end Gabbro.Core.Goal.M1.Inout
