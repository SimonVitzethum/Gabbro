module

public import Core.Trusted.Proofs.K3.SRe.Common
public import Core.Trusted.Proofs.K3.SRe.Os
public import Core.Trusted.Proofs.K3.S.ContinuesS
public import Core.Trusted.Proofs.K3.A.StepsA
public import Core.Trusted.Proofs.K3.A.ReplayA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The backward direction of `SRealises` at `p0` (assignment K3-SRE): every run of A at
  `p0` whose outside answers only questions asked is done by a run of the image on S
  under the concrete host `os0`. A send of A is done by the register moves and the output
  call, a jump by the jump back, a crash by a crash, and write-backs, transient runs and
  noise take no step of S (an answer arriving would need a question `p0` never asks, so
  no run of A at `p0` answering only asked questions contains one).
-/

/-- From an invariant state at address at most `6`, the remaining moves and the output
    call are a run exchanging exactly the zero message, ending at address `7`. -/
theorem segment_to_call {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) :
    ∀ (fuel : Nat) {s : S.SState} {t : S.Thread}, p0Inv s → s.threads 0 = some t →
      t.rip ≤ 6 → 6 - t.rip ≤ fuel →
      ∃ tr s', S.SRun (M0.simage p0) os hw s tr s' ∧ p0Inv s' ∧
        (∃ t', s'.threads 0 = some t' ∧ t'.rip = 7) ∧
        S.exchangesAll (M0.simage p0) tr = [(0, true, 0, 0, 0, [])] ∧
        (∀ q ∈ tr, (∀ party a v, q.2 ≠ .outside party a v) ∧
          ∀ party a, q.2 ≠ .outsideRead party a) := by
  have hcall : ∀ {s : S.SState} {t : S.Thread}, p0Inv s → s.threads 0 = some t →
      t.rip = 6 →
      ∃ tr s', S.SRun (M0.simage p0) os hw s tr s' ∧ p0Inv s' ∧
        (∃ t', s'.threads 0 = some t' ∧ t'.rip = 7) ∧
        S.exchangesAll (M0.simage p0) tr = [(0, true, 0, 0, 0, [])] ∧
        (∀ q ∈ tr, (∀ party a v, q.2 ≠ .outside party a v) ∧
          ∀ party a, q.2 ≠ .outsideRead party a) := by
    intro s t hinv ht hrip
    obtain ⟨-, -, -, -, -, hrdx, hrdi, hrsi, -, hr8, -⟩ := hinv.2.1 t ht
    have hg0 : t.args.getD 0 0 = 0 := hrdi (by omega)
    have hg1 : t.args.getD 1 0 = 0 := hrsi (by omega)
    have hg2 : t.args.getD 2 0 = 0 := hrdx (by omega)
    have hg4 : t.args.getD 4 0 = 0 := hr8 (by omega)
    obtain ⟨s', r, hstep, hinv'⟩ := step_call_one hos hhw hinv ht hrip
    refine ⟨[(s, .call 0 1 t.args r [])], s', S.SRun.cons hstep (S.SRun.nil s'), hinv',
      call_succ_ripS hinv hstep, ?_, ?_⟩
    · rw [exchangesAll_eq_filterMap]
      simp only [List.filterMap_cons, call_entry_p0 hinv ht hrip hg0 hg1 hg2 hg4,
        Option.toList_some, List.filterMap_nil, List.append_nil]
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      constructor
      · intro party a v he
        cases he
      · intro party a he
        cases he
  intro fuel
  induction fuel with
  | zero =>
      intro s t hinv ht hrip6 _
      exact hcall hinv ht (by omega)
  | succ fuel ih =>
      intro s t hinv ht hrip6 hfuel
      by_cases h6 : t.rip = 6
      · exact hcall hinv ht h6
      · obtain ⟨i, hi⟩ := p0_simage_code_some (show t.rip ≤ 7 by omega)
        have hmov : ∃ d imm, (M0.simage p0).code t.rip = some (.movRI d imm) := by
          rcases p0_simage_code_cases t.rip i hi with
            (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
            ⟨h6', -⟩ | ⟨h7', -⟩)
          · exact ⟨_, _, hi⟩
          · exact ⟨_, _, hi⟩
          · exact ⟨_, _, hi⟩
          · exact ⟨_, _, hi⟩
          · exact ⟨_, _, hi⟩
          · exact ⟨_, _, hi⟩
          · exact (h6 h6').elim
          · exact absurd h7' (by omega)
        obtain ⟨d, imm, hcode⟩ := hmov
        obtain ⟨s1, hstep1, hinv1, ht1⟩ := step_exec_mov hos hhw hinv ht hcode
        have hrip1 : ((t.set d imm).next).rip = t.rip + 1 := rfl
        obtain ⟨tr', s', hrun', hinv', hex', hexch', hout'⟩ :=
          ih hinv1 ht1 (by omega) (by omega)
        refine ⟨(s, .exec 0 t.rip) :: tr', s', S.SRun.cons hstep1 hrun', hinv', hex',
          ?_, ?_⟩
        · have hnone : S.exchangesAll (M0.simage p0) ((s, .exec 0 t.rip) :: tr') =
              S.exchangesAll (M0.simage p0) tr' := by
            rw [exchangesAll_eq_filterMap, exchangesAll_eq_filterMap]
            simp only [List.filterMap_cons, sExchEntry, Option.toList_none,
              List.nil_append]
          rw [hnone]
          exact hexch'
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · constructor
            · intro party a v he
              cases he
            · intro party a he
              cases he
          · exact hout' q hq

/-- The backward simulation: a run of A from a coupled state is done by a run of the
    image from the coupled state, with the same exchanges. -/
theorem backward_aux {h : Hw} {hw : S.SHw} (hhw : M0.hwOkS p0 hw)
    (hcrash : hw.crashes = h.crashes) (hfaults : hw.faults = h.faults)
    (hcpu : hw.cpuFaults = h.cpuFaults) :
    ∀ {u0 : CSys} {es : List (Option CEv)} {u1 : CSys},
      ReachesBy (M0.step p0 h) u0 es u1 → ∀ {s0 : S.SState}, p0Inv s0 → Phase s0 u0 →
        P0Inv u0 → (∀ st ∈ emitted CEv.emit es, ∀ c m, st ≠ .recv c m) →
        ∃ tr s1, S.SRun (M0.simage p0) os0 hw s0 tr s1 ∧ p0Inv s1 ∧ Phase s1 u1 ∧
          S.exchangesAll (M0.simage p0) tr =
            (aExchangesAll (emitted CEv.emit es)).filter
              (fun e => !(M0.sdeclOf p0).device e.1) ∧
          (∀ q ∈ tr, (∀ party a v, q.2 ≠ .outside party a v) ∧
            ∀ party a, q.2 ≠ .outsideRead party a) := by
  obtain ⟨hcpuF, hfaultF, -, -, -⟩ := p0_hwOkS_facts hhw
  have hf : h.faults = false := hfaults.symm.trans hfaultF
  have hc : h.cpuFaults = false := hcpu.symm.trans hcpuF
  intro u0 es u1 hreach
  induction hreach with
  | refl s =>
      intro s0 hinv hphase _ _
      exact ⟨[], s0, S.SRun.nil s0, hinv, hphase, rfl, fun q hq => by cases hq⟩
  | cons e hstepA _ ih =>
      rename_i srcSt midSt finSt esLst runRest
      intro sS hinvS hphaseS huA hnoRecv
      obtain ⟨hinvA1, hform, -⟩ := cstep_p0_class hf hc huA hstepA
      obtain ⟨t, ht, hphaseCase⟩ := hphaseS
      have hnoRecv_tail : ∀ st ∈ emitted CEv.emit esLst, ∀ c m, st ≠ .recv c m := by
        intro st hst c m hEq
        exact hnoRecv st (List.mem_append_right _ hst) c m hEq
      have hout_append : ∀ {tr1 tr2 : S.STrace},
          (∀ q ∈ tr1, (∀ party a v, q.2 ≠ .outside party a v) ∧
            ∀ party a, q.2 ≠ .outsideRead party a) →
          (∀ q ∈ tr2, (∀ party a v, q.2 ≠ .outside party a v) ∧
            ∀ party a, q.2 ≠ .outsideRead party a) →
          ∀ q ∈ tr1 ++ tr2, (∀ party a v, q.2 ≠ .outside party a v) ∧
            ∀ party a, q.2 ≠ .outsideRead party a := by
        intro tr1 tr2 h1 h2 q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact h1 q hq
        · exact h2 q hq
      rcases hform with ⟨d, cell, w, rfl, hpc0⟩ | ⟨d, cell, w, rfl, hpc1⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩
      · obtain ⟨hrip6, -⟩ := hphaseCase.resolve_right
          (fun hc2 => absurd hc2.2 (by omega))
        obtain ⟨trSeg, sMid, hrunSeg, hinvMid, ⟨tMid, htMid, hripMid7⟩, hexchSeg,
          houtSeg⟩ := segment_to_call os0_ok hhw (6 - t.rip) hinvS ht hrip6 (le_refl _)
        have hpcMid : (midSt.ctl 0).pc = 1 := act_send_pc_p0 hf hc huA hstepA hpc0
        have hphaseMid : Phase sMid midSt :=
          ⟨tMid, htMid, Or.inr ⟨hripMid7, hpcMid⟩⟩
        obtain ⟨trRest, s1, hrunRest, hinv1, hphase1, hexchRest, houtRest⟩ :=
          ih hinvMid hphaseMid hinvA1 hnoRecv_tail
        refine ⟨trSeg ++ trRest, s1, srun_append hrunSeg hrunRest, hinv1, hphase1, ?_,
          hout_append houtSeg houtRest⟩
        rw [exchangesAll_append, hexchSeg, hexchRest, aExch_emitted_cons, aExch_send,
          List.filter_append, filter_device_singleton (p0_sdecl_device 0)]
      · obtain ⟨hrip7, -⟩ := hphaseCase.resolve_left
          (fun hc1 => absurd hc1.1 (by omega))
        obtain ⟨sMid, hstepS, hinvMid, ⟨tMid, htMid, hripMid0⟩⟩ :=
          step_exec_jmp os0_ok hhw hinvS ht hrip7
        have hpcMid : (midSt.ctl 0).pc = 0 := act_jump_pc_p0 hf hc huA hstepA
        have hphaseMid : Phase sMid midSt :=
          ⟨tMid, htMid, Or.inl ⟨by omega, hpcMid⟩⟩
        obtain ⟨trRest, s1, hrunRest, hinv1, hphase1, hexchRest, houtRest⟩ :=
          ih hinvMid hphaseMid hinvA1 hnoRecv_tail
        have houtSeg : ∀ q ∈ ([(sS, .exec 0 t.rip)] : S.STrace),
            (∀ party a v, q.2 ≠ .outside party a v) ∧
            ∀ party a, q.2 ≠ .outsideRead party a := by
          intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          constructor
          · intro party a v he
            cases he
          · intro party a he
            cases he
        refine ⟨[(sS, .exec 0 t.rip)] ++ trRest, s1,
          srun_append (S.SRun.cons hstepS (S.SRun.nil sMid)) hrunRest, hinv1, hphase1,
          ?_, hout_append houtSeg houtRest⟩
        have hsegExch : S.exchangesAll (M0.simage p0) [(sS, .exec 0 t.rip)] = [] := by
          rw [exchangesAll_eq_filterMap]
          simp only [List.filterMap_cons, sExchEntry, Option.toList_none,
            List.filterMap_nil, List.append_nil]
        rw [exchangesAll_append, hsegExch, hexchRest, aExch_emitted_cons, aExch_jump,
          List.filter_append, List.filter_nil, List.nil_append]
      · exact (hnoRecv (.recv 0 m) List.mem_cons_self 0 m rfl).elim
      · have hcr1 : h.crashes = true := by
          cases hstepA with
          | env _ hout2 => exact hout2
        have hwhw : hw.crashes = true := hcrash.trans hcr1
        have hstepCrash : S.SStep (M0.simage p0).code os0 hw sS .crash _ :=
          SStep.crash hwhw
        have hpcMid : (midSt.ctl 0).pc = 0 := by
          cases hstepA with
          | env _ _ =>
              show (Ctl.init (M0.code p0) 0).pc = 0
              simp only [Ctl.init, p0_code_entry]
        obtain ⟨tMid, htMid, hripMid0, -⟩ := crash_thread0 hstepCrash
        have hphaseMid : Phase _ midSt :=
          ⟨tMid, htMid, Or.inl ⟨by omega, hpcMid⟩⟩
        obtain ⟨trRest, s1, hrunRest, hinv1, hphase1, hexchRest, houtRest⟩ :=
          ih (s_step_class os0_ok hhw hinvS hstepCrash).1 hphaseMid hinvA1
            hnoRecv_tail
        have houtSeg : ∀ q ∈ ([(sS, .crash)] : S.STrace),
            (∀ party a v, q.2 ≠ .outside party a v) ∧
            ∀ party a, q.2 ≠ .outsideRead party a := by
          intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          constructor
          · intro party a v he
            cases he
          · intro party a he
            cases he
        refine ⟨[(sS, .crash)] ++ trRest, s1,
          srun_append (S.SRun.cons hstepCrash (S.SRun.nil _)) hrunRest, hinv1,
          hphase1, ?_, hout_append houtSeg houtRest⟩
        have hsegExch : S.exchangesAll (M0.simage p0) [(sS, .crash)] =
            [(0, false, 1, 0, 0, [])] := by
          rw [exchangesAll_eq_filterMap]
          simp only [List.filterMap_cons, sExchEntry, Option.toList_some,
            List.filterMap_nil, List.append_nil]
        rw [exchangesAll_append, hsegExch, hexchRest, aExch_emitted_cons, aExch_crash,
          List.filter_append, filter_device_singleton (p0_sdecl_device 0)]
      · have hpcpres : (midSt.ctl 0).pc = (srcSt.ctl 0).pc :=
          pc_preserved_p0 hf hc huA hstepA
            (fun r vv d cell w rd hEq => by cases hEq)
            (fun hEq => by cases hEq)
        have hphaseMid : Phase sS midSt := by
          rcases hphaseCase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨t, ht, Or.inl ⟨h1, hpcpres.trans h2⟩⟩
          · exact ⟨t, ht, Or.inr ⟨h1, hpcpres.trans h2⟩⟩
        obtain ⟨trRest, s1, hrunRest, hinv1, hphase1, hexchRest, houtRest⟩ :=
          ih hinvS hphaseMid hinvA1 hnoRecv_tail
        refine ⟨trRest, s1, srun_append (S.SRun.nil sS) hrunRest, hinv1, hphase1, ?_,
          houtRest⟩
        rw [hexchRest, aExch_emitted_cons, aExch_writeBack, List.filter_append,
          List.filter_nil, List.nil_append]
      · have hpcpres : (midSt.ctl 0).pc = (srcSt.ctl 0).pc :=
          pc_preserved_p0 hf hc huA hstepA
            (fun r vv d cell w rd hEq => by cases hEq)
            (fun hEq => by cases hEq)
        have hphaseMid : Phase sS midSt := by
          rcases hphaseCase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨t, ht, Or.inl ⟨h1, hpcpres.trans h2⟩⟩
          · exact ⟨t, ht, Or.inr ⟨h1, hpcpres.trans h2⟩⟩
        obtain ⟨trRest, s1, hrunRest, hinv1, hphase1, hexchRest, houtRest⟩ :=
          ih hinvS hphaseMid hinvA1 hnoRecv_tail
        refine ⟨trRest, s1, srun_append (S.SRun.nil sS) hrunRest, hinv1, hphase1, ?_,
          houtRest⟩
        rw [hexchRest, aExch_emitted_cons, aExch_spec, List.filter_append,
          List.filter_nil, List.nil_append]
      · have hpcpres : (midSt.ctl 0).pc = (srcSt.ctl 0).pc :=
          pc_preserved_p0 hf hc huA hstepA
            (fun r vv d cell w rd hEq => by cases hEq)
            (fun hEq => by cases hEq)
        have hphaseMid : Phase sS midSt := by
          rcases hphaseCase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨t, ht, Or.inl ⟨h1, hpcpres.trans h2⟩⟩
          · exact ⟨t, ht, Or.inr ⟨h1, hpcpres.trans h2⟩⟩
        obtain ⟨trRest, s1, hrunRest, hinv1, hphase1, hexchRest, houtRest⟩ :=
          ih hinvS hphaseMid hinvA1 hnoRecv_tail
        refine ⟨trRest, s1, srun_append (S.SRun.nil sS) hrunRest, hinv1, hphase1, ?_,
          houtRest⟩
        rw [hexchRest, aExch_emitted_cons, aExch_noise, List.filter_append,
          List.filter_nil, List.nil_append]

/-- The backward direction of `SRealises` at `p0`: a run of A answered only where it asked
    is done by a run of the image under the concrete host, with the same exchanges and
    marks and agreeing ends. -/
theorem backward_p0 {h : Hw} {es : List (Option CEv)} {u : CSys}
    (hrows : M0.rowsHold p0 h) (hreach : ReachesBy (M0.step p0 h) (M0.init p0) es u)
    (hAns : AnswersAsked (emitted CEv.emit es))
    {hw : S.SHw} (hhw : M0.hwOkS p0 hw)
    (hcrash : hw.crashes = h.crashes) (hfaults : hw.faults = h.faults)
    (hcpu : hw.cpuFaults = h.cpuFaults) :
    ∃ os tr s, S.OsOk (M0.scontract p0) os ∧
      S.SRun (M0.simage p0) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M0.simage p0) hw hw.confined ∧
      S.exchangesAll (M0.simage p0) tr =
        (aExchangesAll (emitted CEv.emit es)).filter
          (fun e => !(M0.sdeclOf p0).device e.1) ∧
      (∀ party, (M0.decl p0).outside party = true ∨
        (M0.sdeclOf p0).device party = true →
        sOutsideBytes tr party = (aOutsideWrites (emitted CEv.emit es) party).flatMap
          wordBytes) ∧
      (∀ c, (M0.decl p0).outside c = false → (M0.sdeclOf p0).device c = false →
        sMarksOf (M0.simage p0) tr c = aMarksOf (emitted CEv.emit es) c) ∧
      M0.EndRel p0 tr s u := by
  have hnoAsk : ∀ st ∈ emitted CEv.emit es, ∀ c q, st ≠ .ask c q := by
    intro st hst c q hEq
    have hall := (a_class_p0 hrows hreach).2.2 st hst
    rw [hEq] at hall
    simp only [AllowedStep] at hall
    rcases hall with heq | heq | heq | heq | heq | heq | heq | heq <;>
      first
        | exact Step.noConfusion heq
        | (obtain ⟨a1, a2, a3, a4, a5, a6, h2⟩ := heq; exact Step.noConfusion h2)
        | (obtain ⟨a1, h2, a3, a4⟩ := heq; exact Step.noConfusion h2)
        | (obtain ⟨a1, a2, h2⟩ := heq; exact Step.noConfusion h2)
        | (obtain ⟨a1, h2⟩ := heq; exact Step.noConfusion h2)
  have hnoRecv : ∀ st ∈ emitted CEv.emit es, ∀ c m, st ≠ .recv c m := by
    intro st hst c m hEq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hst
    obtain ⟨j, -, hj, -⟩ := hAns.1 i c m (hi.trans (congrArg Option.some hEq))
    exact hnoAsk _ (List.mem_iff_getElem?.mpr ⟨j, hj⟩) c m.qid rfl
  have hpcinit : ((M0.init p0).ctl 0).pc = 0 := by
    show (Ctl.init (M0.code p0) 0).pc = 0
    simp only [Ctl.init, p0_code_entry]
  have hphase0 : Phase (S.SState.start os0) (M0.init p0) :=
    ⟨S.Thread.start os0.startRegs os0.startFlags, rfl, Or.inl ⟨Nat.zero_le 6, hpcinit⟩⟩
  obtain ⟨tr, s, hrun, hinvEnd, hphaseEnd, hexch, hout⟩ :=
    backward_aux hhw hcrash hfaults hcpu hreach (p0_inv_start os0) hphase0 p0Inv_init
      hnoRecv
  refine ⟨os0, tr, s, os0_ok, hrun, ?_, hexch, ?_, ?_, ?_⟩
  · constructor
    · intro i st party a v hi
      exact ((hout _ (List.mem_iff_getElem?.mpr ⟨i, hi⟩)).1 party a v rfl).elim
    · intro i st party a hi
      exact ((hout _ (List.mem_iff_getElem?.mpr ⟨i, hi⟩)).2 party a rfl).elim
  · intro party hparty
    rcases hparty with hparty | hparty
    · rw [p0_declAt.1 party] at hparty
      cases hparty
    · rw [p0_sdecl_device party] at hparty
      cases hparty
  · intro c _ _
    rw [p0_sMarksOf_nil, aMarksOf_nil_of_allowed (a_class_p0 hrows hreach).2.2 c]
  · obtain ⟨t, ht, -⟩ := hphaseEnd
    exact endRel_p0 hinvEnd ⟨t, ht⟩ (a_class_p0 hrows hreach).1

end Gabbro.Core.Goal
