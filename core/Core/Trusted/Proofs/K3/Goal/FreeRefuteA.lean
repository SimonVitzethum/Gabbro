module

public import Core.Trusted.Proofs.K3.Goal.FreeBadRuns
public import Core.Trusted.Proofs.K3.GuaranteesA
public import Core.Trusted.Proofs.Platform.Start

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The free-start refuter of the `NonVacuous` conjunct of the free-start A leg: the refused
  witness `p0bad` (`FreeBadText`) sends register `0` at its entry without writing it. From
  the model's empty start that register is `0` at label `0`, the send is public and every
  canonical guarantee holds (`p0bad_aGuarantees`, the classification of `FreeBadRuns` fed
  into the same allowed-step argument as `k3_aGuarantees`). From a catalogue-conformant
  free start with every register `1` at the top label, the same send carries the top label
  to channel `0`, which no downward flow permits, so `AGuaranteesFrom` fails. The witness
  is refused by `M0` exactly for this: were the free-start leg weakened away, the canonical
  clause of the conjunct would still hold of it while the free clause would not be broken.
-/

/-- Every canonical run of the witness from the empty start keeps every A guarantee. -/
theorem p0bad_aGuarantees {h : Hw} (hrows : M0.rowsHold p0bad h) (hf : h.faults = false)
    (hc : h.cpuFaults = false) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M0.step p0bad h) (M0.init p0bad) es u) :
    M0.AGuarantees p0bad h es := by
  obtain ⟨-, -, hproto, hreach, hbudget, hmem, hhold, hrecover, -, -, -⟩ := p0bad_declAt
  obtain ⟨-, -, hallowed⟩ := a_class_bad hf hc badInv_init hr
  have hdisj : DisjointRun (M0.start p0bad) (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after (init := M0.start p0bad) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := cells_none_after (init := M0.start p0bad) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact rfl),
      ⟨allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩)
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_bind_capUsed_false hallowed hu
      · exact allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact allowed_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
          first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)
  · refine ⟨hdisj, fun i j c c' l r r' _ hi =>
      absurd rfl (allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi))),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)⟩
  · exact allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        first | exact True.intro |
          exact fun rr hr' => by
            change (M0.decl p0bad).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap), fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)


/-- The free entry controls of the witness with every register holding `1`. -/
def p0badFreeCtl : Ctx → Ctl := fun c => { Ctl.freeInit (M0.code p0bad) c with reg := fun _ => 1 }

/-- Those controls are admissible: entry addresses, top labels, values below `2 ^ 64`. -/
theorem p0badFreeCtl_admissible : AdmissibleCtl (M0.code p0bad) p0badFreeCtl := by
  intro c
  have h12 : (2 : Nat) ≤ 2 ^ 64 := Nat.le_self_pow (by omega) 2
  refine ⟨rfl, fun r => ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl⟩
  · show (1 : Nat) < 2 ^ 64
    exact lt_of_lt_of_le (by omega) h12
  · show (0 : Nat) < 2 ^ 64
    exact Nat.two_pow_pos 64

/-- The label of the entry send from the free controls is the top label. -/
theorem p0badFreeCtl_sendLabel :
    joinLabel (joinLabel (joinLabel 0 (1 <<< 64)) (1 <<< 64)) 0 = 1 <<< 64 := by
  have h1 : (0 : Nat) ||| (1 <<< 64) = 1 <<< 64 := by
    rw [Nat.or_comm]
    exact Nat.or_zero _
  simp only [joinLabel, h1, Nat.or_self, Nat.or_zero]

/-- The free-start conjunct at `M0` is not vacuous: the refused witness keeps every
    canonical leg from the empty start, and one step from the free start above breaks
    `AGuaranteesFrom` at `NoDownFlow`. -/
theorem m0_freeStart_refuter :
    ∃ p h s ctl, ¬ M0.accepts p ∧ WellFormedText p ∧ M0.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      AdmissibleStart s ∧ s.dom = M0.initDom p ∧ s.durRegion = durableOfText p ∧
      AdmissibleCtl (M0.code p) ctl ∧
      (∀ {es u}, ReachesBy (M0.step p h) (M0.init p) es u → M0.AGuarantees p h es) ∧
      ∃ es u, ReachesBy (M0.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u ∧
        ¬ M0.AGuaranteesFrom p h s es := by
  obtain ⟨h, hrows⟩ := p0bad_rowsHold_witness
  obtain ⟨hf, hc⟩ := p0bad_rowsHold_faultfree hrows
  set u0 : CSys := ⟨M0.start p0bad, p0badFreeCtl, fun _ => 0, []⟩ with hu0def
  have hpc : (u0.ctl 0).pc = 3 := by
    show (p0badFreeCtl 0).pc = 3
    simp only [p0badFreeCtl, Ctl.freeInit, Ctl.init, p0bad_code_entry]
  have haj := ctl_atJoin_fields (show (p0badFreeCtl 0).ctl = [] from rfl) (M0.code p0bad)
  have hregA : ((u0.ctl 0).atJoin (M0.code p0bad)).reg 0 = 1 := (haj.2.1 0).trans rfl
  have hlabA : ((u0.ctl 0).atJoin (M0.code p0bad)).lab 0 = 1 <<< 64 := (haj.2.2.1 0).trans rfl
  have hctlLabA : ((u0.ctl 0).atJoin (M0.code p0bad)).ctlLab = 0 := by
    show ((p0badFreeCtl 0).atJoin (M0.code p0bad)).ctlLab = 0
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (M0.code p0bad).instr (u0.ctl 0).pc = some (.send 0 0 0 0 false none) := by
    rw [hpc, p0bad_code_instr]
    simp only [↓reduceIte]
  have hexec : Exec h u0.ref 0 ((u0.ctl 0).atJoin (M0.code p0bad))
      (h.dur (.send 0 0 0 0 false none) (u0.uarch (h.timingCell (u0.ref.dom 0)))
        (ctlView (u0.ctl 0) (.send 0 0 0 0 false none))) u0.wallTimeline
      (.send 0 0 0 0 false none)
      (some (.send 0 ⟨((u0.ctl 0).atJoin (M0.code p0bad)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u0.ctl 0).atJoin (M0.code p0bad)).lab 0))
          (if false && ((u0.ctl 0).atJoin (M0.code p0bad)).rel 0 then 0
            else ((u0.ctl 0).atJoin (M0.code p0bad)).lab 0))
          (((u0.ctl 0).atJoin (M0.code p0bad)).ctlLab),
        ((u0.ctl 0).atJoin (M0.code p0bad)).reg 0⟩ 0
        (false && ((u0.ctl 0).atJoin (M0.code p0bad)).rel 0)
        (authMsg u0.ref 0 ((u0.ctl 0).atJoin (M0.code p0bad)) none)))
      (((u0.ctl 0).atJoin (M0.code p0bad)).next) :=
    Exec.send 0 0 0 0 false none
  have hstarted : u0.ref.started 0 = true := rfl
  have hended : u0.ref.ended 0 = false := rfl
  have hnotfinal : ¬ CodeFinal (M0.decl p0bad) u0 :=
    fun hfinal => Bool.false_ne_true (hfinal 0 hstarted (p0bad_declAt.1 0))
  have hstep0 := CStep.act hnotfinal (p0bad_declAt.1 0) hstarted hended hinstr hexec
  have hr : (some (.send 0 ⟨((u0.ctl 0).atJoin (M0.code p0bad)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u0.ctl 0).atJoin (M0.code p0bad)).lab 0))
          (if false && ((u0.ctl 0).atJoin (M0.code p0bad)).rel 0 then 0
            else ((u0.ctl 0).atJoin (M0.code p0bad)).lab 0))
          (((u0.ctl 0).atJoin (M0.code p0bad)).ctlLab),
        ((u0.ctl 0).atJoin (M0.code p0bad)).reg 0⟩ 0
        (false && ((u0.ctl 0).atJoin (M0.code p0bad)).rel 0)
        (authMsg u0.ref 0 ((u0.ctl 0).atJoin (M0.code p0bad)) none)) : Option Step) =
      some (.send 0 ⟨1, 1 <<< 64, 1⟩ 0 false none) := by
    simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, ite_false,
      p0badFreeCtl_sendLabel, authMsg, Option.some.injEq, reduceCtorEq]
  rw [hr] at hstep0
  refine ⟨p0bad, h, M0.start p0bad, p0badFreeCtl, m0_not_accepts_p0bad, p0bad_wellformed.2.1,
    hrows, hf, hc, admissibleStart_empty _ _, rfl, rfl, p0badFreeCtl_admissible,
    fun hr0 => p0bad_aGuarantees hrows hf hc hr0, _, _,
    ReachesBy.cons _ hstep0 (ReachesBy.refl _), ?_⟩
  intro hg
  have hflow := hg.1.noDownFlow 0 (.send 0 ⟨1, 1 <<< 64, 1⟩ 0 false none) (by
    simp only [emitted, CEv.emit, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.getElem?_cons_zero])
  have hpos : 0 < 1 <<< 64 := by
    rw [Nat.one_shiftLeft]
    exact Nat.two_pow_pos 64
  simp only [noDownFlowAt, State.after, List.take_zero, List.foldl_nil] at hflow
  have hzero : (1 <<< 64) &&& (0 : Nat) = 0 := Nat.and_zero _
  omega

end Gabbro.Core.Goal
