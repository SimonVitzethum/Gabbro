module

public import Core.Trusted.Proofs.K3.SRe.Common
public import Core.Trusted.Proofs.K3.S.RunsS
public import Core.Trusted.Proofs.K3.A.StepsA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The forward direction of `SRealises` at `p0` (assignment K3-SRE): every run of the image
  of `p0` on S, coupled by `Phase` with a run of A, is explained by a run of A in which
  each output call is the send of context `0`, each jump back is the jump of context `0`,
  each crash is a crash, and the moves, transient runs, samples and evictions take no step
  of A. The exchanges, marks and ends of the two runs then agree.
-/

/-- The thread an execution step is of stands at the address the step names. -/
theorem exec_thread_rip {os : S.Os} {hw : S.SHw} {s u : S.SState} {k rip : Nat}
    (hstep : S.SStep (M0.simage p0).code os hw s (.exec k rip) u) :
    ∃ t, s.threads k = some t ∧ t.rip = rip := by
  cases hstep with
  | exec hk _ _ _ _ _ _ _ _ _ => exact ⟨_, hk, rfl⟩

/-- A filterMap that is nowhere defined is empty. -/
theorem filterMap_nil_of_forallS {α β : Type} {f : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = none) : l.filterMap f = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filterMap_cons, h a List.mem_cons_self, Option.toList_none,
        List.nil_append, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- A filter that holds nowhere is empty. -/
theorem filter_nil_of_forallS {α : Type} {pr : α → Bool} {l : List α}
    (h : ∀ x ∈ l, pr x = false) : l.filter pr = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, h a List.mem_cons_self, Bool.false_eq_true,
        ↓reduceIte, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- The forward simulation: a run of the image from a coupled state is explained by a run
    of A from the coupled state, with the same exchanges, no step of A but sends, jumps
    and crashes, and the phase kept at the end. -/
theorem forward_aux {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {h : Hw} (hcrash : h.crashes = hw.crashes)
    (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s0 : S.SState} {tr : S.STrace} {s1 : S.SState},
      S.SRun (M0.simage p0) os hw s0 tr s1 → ∀ {u0 : CSys}, p0Inv s0 → Phase s0 u0 →
        P0Inv u0 →
        (∀ q ∈ tr, (∀ party a v, q.2 ≠ .outside party a v) ∧
          ∀ party a, q.2 ≠ .outsideRead party a) →
        ∃ es u, ReachesBy (M0.step p0 h) u0 es u ∧ P0Inv u ∧ p0Inv s1 ∧ Phase s1 u ∧
          S.exchangesAll (M0.simage p0) tr =
            (aExchangesAll (emitted CEv.emit es)).filter
              (fun e => !(M0.sdeclOf p0).device e.1) ∧
          ∀ e ∈ es, (∃ d cell w, e = some (.act 0
              (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false)) ∨
            (∃ d cell w rd, e = some (.act 0 none false d cell w rd)) ∨
            e = some (.env .crash) := by
  intro s0 tr s1 hrun
  induction hrun with
  | nil s =>
      intro u0 hinv hphase hu _
      refine ⟨[], u0, ReachesBy.refl u0, hu, hinv, hphase, rfl, fun e he => by
        cases he⟩
  | cons hstep _ ih =>
      rename_i srcSt midSt finSt evSt restLst runRest
      intro u0 hinv hphase hu hout
      obtain ⟨hinv1, hclass⟩ := s_step_class hos hhw hinv hstep
      obtain ⟨t, ht, hphaseCase⟩ := hphase
      have hout_head := hout (srcSt, evSt) List.mem_cons_self
      have hout_tail : ∀ q ∈ restLst, (∀ party a v, q.2 ≠ .outside party a v) ∧
          ∀ party a, q.2 ≠ .outsideRead party a :=
        fun q hq => hout q (List.mem_cons_of_mem _ hq)
      have hnone_exch : ∀ {e0 : S.SEv}, sExchEntry (srcSt, e0) = none →
          S.exchangesAll (M0.simage p0) ((srcSt, e0) :: restLst) =
            S.exchangesAll (M0.simage p0) restLst := by
        intro e0 he0
        rw [exchangesAll_eq_filterMap, exchangesAll_eq_filterMap]
        simp only [List.filterMap_cons, he0, Option.toList_none, List.nil_append]
      have hsome_exch : ∀ {e0 : S.SEv} {x : Nat × Bool × Nat × Nat × Nat × List Nat},
          sExchEntry (srcSt, e0) = some x →
          S.exchangesAll (M0.simage p0) ((srcSt, e0) :: restLst) =
            [x] ++ S.exchangesAll (M0.simage p0) restLst := by
        intro e0 x hx
        rw [exchangesAll_eq_filterMap, exchangesAll_eq_filterMap]
        simp only [List.filterMap_cons, hx, Option.toList_some, List.cons_append,
          List.nil_append]
      cases evSt with
      | exec k rip =>
          simp only [sClassP0] at hclass
          obtain ⟨rfl, hform⟩ := hclass
          obtain ⟨tRip, htRip, htRipEq⟩ := exec_thread_rip hstep
          have htt : tRip = t := Option.some.inj (htRip.symm.trans ht)
          have htrip : t.rip = rip := by
            rw [← htt]
            exact htRipEq
          rcases hform with ⟨d, imm, hcode⟩ | ⟨hrip7, hcode⟩
          · have hrip5 : rip ≤ 5 := by
              rcases p0_simage_code_cases rip (.movRI d imm) hcode with
                (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hc⟩ |
                ⟨-, hc⟩) <;> first | omega | cases hc
            obtain ⟨-, hpc0⟩ := hphaseCase.resolve_right
              (fun hc2 => absurd (htrip.symm.trans hc2.1) (by omega))
            obtain ⟨t', ht', hrip'⟩ := mov_succ_ripS hstep hcode
            have hphase' : Phase midSt u0 := ⟨t', ht', Or.inl ⟨by omega, hpc0⟩⟩
            obtain ⟨es, u, hreach, hu', hinv2, hphase2, hexch, hesform⟩ :=
              ih hinv1 hphase' hu hout_tail
            exact ⟨es, u, hreach, hu', hinv2, hphase2,
              by rw [hnone_exch rfl]; exact hexch, hesform⟩
          · have htrip7 : t.rip = 7 := htrip.trans hrip7
            obtain ⟨-, hpc1⟩ := hphaseCase.resolve_left
              (fun hc1 => absurd hc1.1 (by omega))
            obtain ⟨d, cell, w, v, hstepA, hinvA, hpcA⟩ := jump_step_p0 hf hc hu hpc1
            obtain ⟨t', ht', hrip'⟩ := jmp_succ_ripS hstep hcode
            have hphase' : Phase midSt v := ⟨t', ht', Or.inl ⟨by omega, hpcA⟩⟩
            obtain ⟨es, u, hreach, hu', hinv2, hphase2, hexch, hesform⟩ :=
              ih hinv1 hphase' hinvA hout_tail
            refine ⟨some (.act 0 none false d cell w false) :: es, u,
              ReachesBy.cons _ hstepA hreach, hu', hinv2, hphase2, ?_, ?_⟩
            · rw [hnone_exch rfl, hexch, aExch_emitted_cons, aExch_jump,
                List.filter_append, List.filter_nil, List.nil_append]
            · intro e' he'
              simp only [List.mem_cons] at he'
              rcases he' with rfl | he'
              · exact Or.inr (Or.inl ⟨d, cell, w, false, rfl⟩)
              · exact hesform e' he'
      | call k n args r ps =>
          simp only [sClassP0] at hclass
          obtain ⟨rfl, rfl, rfl, hg0, hg1, hg2, hg4⟩ := hclass
          obtain ⟨t2, ht2, ht2rip⟩ := call_rip6S hstep
          have htt2 : t2 = t := Option.some.inj (ht2.symm.trans ht)
          have ht6 : t.rip = 6 := by
            rw [← htt2]
            exact ht2rip
          obtain ⟨-, hpc0⟩ := hphaseCase.resolve_right
            (fun hc2 => absurd (ht6.symm.trans hc2.1) (by omega))
          obtain ⟨d, cell, w, v, hstepA, hinvA, hpcA⟩ := send_step_p0 hf hc hu hpc0
          obtain ⟨t', ht', hrip'⟩ := call_succ_ripS hinv hstep
          have hphase' : Phase midSt v := ⟨t', ht', Or.inr ⟨hrip', hpcA⟩⟩
          obtain ⟨es, u, hreach, hu', hinv2, hphase2, hexch, hesform⟩ :=
            ih hinv1 hphase' hinvA hout_tail
          refine ⟨some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w
              false) :: es, u, ReachesBy.cons _ hstepA hreach, hu', hinv2, hphase2, ?_,
            ?_⟩
          · rw [hsome_exch (call_entry_p0 hinv ht ht6 hg0 hg1 hg2 hg4), hexch,
              aExch_emitted_cons, aExch_send, List.filter_append,
              filter_device_singleton (p0_sdecl_device 0)]
          · intro e' he'
            simp only [List.mem_cons] at he'
            rcases he' with rfl | he'
            · exact Or.inl ⟨d, cell, w, rfl⟩
            · exact hesform e' he'
      | spec k sc obs =>
          simp only [sClassP0] at hclass
          subst hclass
          have hphase' : Phase midSt u0 :=
            ⟨t, by rw [spec_threadsS hstep]; exact ht, hphaseCase⟩
          obtain ⟨es, u, hreach, hu', hinv2, hphase2, hexch, hesform⟩ :=
            ih hinv1 hphase' hu hout_tail
          exact ⟨es, u, hreach, hu', hinv2, hphase2,
            by rw [hnone_exch rfl]; exact hexch, hesform⟩
      | sampled src v =>
          have hphase' : Phase midSt u0 :=
            ⟨t, by rw [sampled_threads hstep]; exact ht, hphaseCase⟩
          obtain ⟨es, u, hreach, hu', hinv2, hphase2, hexch, hesform⟩ :=
            ih hinv1 hphase' hu hout_tail
          exact ⟨es, u, hreach, hu', hinv2, hphase2,
            by rw [hnone_exch rfl]; exact hexch, hesform⟩
      | evict w =>
          have hphase' : Phase midSt u0 :=
            ⟨t, by rw [evict_threadsS hstep]; exact ht, hphaseCase⟩
          obtain ⟨es, u, hreach, hu', hinv2, hphase2, hexch, hesform⟩ :=
            ih hinv1 hphase' hu hout_tail
          exact ⟨es, u, hreach, hu', hinv2, hphase2,
            by rw [hnone_exch rfl]; exact hexch, hesform⟩
      | crash =>
          have hwhw : hw.crashes = true := by
            cases hstep with
            | crash hc2 => exact hc2
          have hcr1 : h.crashes = true := hcrash.trans hwhw
          have hstepA : CStep (M0.code p0) (M0.decl p0) h u0 (some (.env .crash))
              ⟨Step.apply u0.ref .crash, afterOutside (M0.code p0) .crash u0.ctl,
                u0.uarch, u0.timeline⟩ :=
            CStep.env (Or.inr (Or.inl rfl))
              (show OutsideStep (M0.decl p0) h h.confined h.faults h.crashes u0.ref
                .crash from hcr1)
          have hinvA : P0Inv ⟨Step.apply u0.ref .crash,
              afterOutside (M0.code p0) .crash u0.ctl, u0.uarch, u0.timeline⟩ :=
            (cstep_p0_class hf hc hu hstepA).1
          have hpcA : ((⟨Step.apply u0.ref .crash,
              afterOutside (M0.code p0) .crash u0.ctl, u0.uarch,
              u0.timeline⟩ : CSys).ctl 0).pc = 3 := by
            show (Ctl.init (M0.code p0) 0).pc = 3
            simp only [Ctl.init, p0_code_entry]
          obtain ⟨t', ht', hrip', -⟩ := crash_thread0 hstep
          have hphase' : Phase midSt ⟨Step.apply u0.ref .crash,
              afterOutside (M0.code p0) .crash u0.ctl, u0.uarch, u0.timeline⟩ :=
            ⟨t', ht', Or.inl ⟨by omega, hpcA⟩⟩
          obtain ⟨es, u, hreach, hu', hinv2, hphase2, hexch, hesform⟩ :=
            ih hinv1 hphase' hinvA hout_tail
          refine ⟨some (.env .crash) :: es, u, ReachesBy.cons _ hstepA hreach, hu',
            hinv2, hphase2, ?_, ?_⟩
          · rw [hsome_exch rfl, hexch, aExch_emitted_cons, aExch_crash,
              List.filter_append, filter_device_singleton (p0_sdecl_device 0)]
          · intro e' he'
            simp only [List.mem_cons] at he'
            rcases he' with rfl | he'
            · exact Or.inr (Or.inr rfl)
            · exact hesform e' he'
      | outside party a v => exact (hout_head.1 party a v rfl).elim
      | outsideRead party a => exact (hout_head.2 party a rfl).elim
      | drain k p => simp only [sClassP0] at hclass
      | flush k a => simp only [sClassP0] at hclass
      | fault a v => simp only [sClassP0] at hclass
      | glitch k r v => simp only [sClassP0] at hclass
      | trap k => simp only [sClassP0] at hclass
      | flushDone k a => simp only [sClassP0] at hclass
      | wait k => simp only [sClassP0] at hclass
      | offer k n => simp only [sClassP0] at hclass
      | stopNow j k => simp only [sClassP0] at hclass

/-- The forward direction of `SRealises` at `p0`: a run of the image under a host keeping
    its contract and hardware its rows admit is explained by a run of A with the same
    exchanges and marks, at most as many faults, the same glitches, and agreeing ends. -/
theorem forward_p0 {os : S.Os} {hw : S.SHw} {tr : S.STrace} {s : S.SState}
    (hos : S.OsOk (M0.scontract p0) os) (hhw : M0.hwOkS p0 hw)
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s)
    (hkeep : S.OutsideKeeps tr (M0.simage p0) hw hw.confined) :
    (∀ (i : Nat) st k rip t c, tr[i]? = some (st, S.SEv.exec k rip) →
      st.threads k = some t → (M0.simage p0).decl.ctxOf t.entry = some c →
      (M0.sdeclOf p0).device c = false) ∧
    ∃ h es u, M0.rowsHold p0 h ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧
      h.keyOf = hw.keyOf ∧ h.crashes = hw.crashes ∧ h.faults = hw.faults ∧
      h.cpuFaults = hw.cpuFaults ∧ hw.pageBytes = 8 * h.pageWords ∧
      ReachesBy (M0.step p0 h) (M0.init p0) es u ∧
      ((emitted CEv.emit es).filter (fun r => match r with | .fault .. => true | _ => false)).length ≤
        (tr.filter fun q => match q.2 with | .fault .. => true | _ => false).length ∧
      (es.filterMap fun e => match e with | some (.glitch c ..) => some c | _ => none) =
        (tr.filterMap fun q => match q.2 with
          | .glitch k _ _ => (q.1.threads k).bind fun t => (M0.simage p0).decl.ctxOf t.entry
          | _ => none) ∧
      S.exchangesAll (M0.simage p0) tr =
        (aExchangesAll (emitted CEv.emit es)).filter
          (fun e => !(M0.sdeclOf p0).device e.1) ∧
      (∀ c, (M0.decl p0).outside c = false → (M0.sdeclOf p0).device c = false →
        sMarksOf (M0.simage p0) tr c = aMarksOf (emitted CEv.emit es) c) ∧
      M0.EndRel p0 tr s u := by
  obtain ⟨h, hrows, hhash, hmac, hkey, hcrash, hfaults, hcpu, hpage⟩ := forward_hw hhw
  obtain ⟨hcpuF, hfaultF, -, -, -⟩ := p0_hwOkS_facts hhw
  have hf : h.faults = false := hfaults.trans hfaultF
  have hc : h.cpuFaults = false := hcpu.trans hcpuF
  have hout : ∀ q ∈ tr, (∀ party a v, q.2 ≠ .outside party a v) ∧
      ∀ party a, q.2 ≠ .outsideRead party a := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨st, e⟩ := q
    constructor
    · intro party a v he
      exact absurd (hi.trans (congrArg Option.some (congrArg (Prod.mk st) he)))
        ((s_no_outside (os := os) hkeep).1 i st party a v)
    · intro party a he
      exact absurd (hi.trans (congrArg Option.some (congrArg (Prod.mk st) he)))
        ((s_no_outside (os := os) hkeep).2 i st party a)
  have hpcinit : ((M0.init p0).ctl 0).pc = 3 := by
    show (Ctl.init (M0.code p0) 0).pc = 3
    simp only [Ctl.init, p0_code_entry]
  have hphase0 : Phase (S.SState.start os) (M0.init p0) :=
    ⟨S.Thread.start os.startRegs os.startFlags, rfl, Or.inl ⟨Nat.zero_le 6, hpcinit⟩⟩
  obtain ⟨es, u, hreach, hu', hinvEnd, hphaseEnd, hexch, hesform⟩ :=
    forward_aux hos hhw hcrash hf hc hrun (p0_inv_start os) hphase0 p0Inv_init hout
  refine ⟨fun i st k rip t c _ _ _ => p0_sdecl_device c, h, es, u, hrows, hhash, hmac,
    hkey, hcrash, hfaults, hcpu, hpage, hreach, ?_, ?_, hexch, ?_, ?_⟩
  · have hflt : ∀ r ∈ emitted CEv.emit es,
        (match r with | .fault .. => true | _ => false) = false := by
      intro r hr
      simp only [emitted, List.mem_flatMap] at hr
      obtain ⟨e, he, hr⟩ := hr
      rcases hesform e he with ⟨d, cell, w, rfl⟩ | ⟨d, cell, w, rd, rfl⟩ | rfl <;>
        simp only [CEv.emit, Option.toList_some, Option.toList_none, List.nil_append,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hr <;>
        first
          | (rcases hr with rfl | rfl | rfl) <;> rfl
          | (rcases hr with rfl | rfl) <;> rfl
          | (rcases hr with rfl) <;> rfl
    calc ((emitted CEv.emit es).filter
          (fun r => match r with | .fault .. => true | _ => false)).length
        = 0 := by rw [filter_nil_of_forallS hflt, List.length_nil]
      _ ≤ (tr.filter fun q => match q.2 with | .fault .. => true | _ => false).length :=
          Nat.zero_le _
  · have hleft : es.filterMap (fun e => match e with
        | some (.glitch c ..) => some c | _ => none) = [] := by
      apply filterMap_nil_of_forallS
      intro e he
      rcases hesform e he with ⟨d, cell, w, rfl⟩ | ⟨d, cell, w, rd, rfl⟩ | rfl <;> rfl
    have hright : tr.filterMap (fun q => match q.2 with
        | .glitch k _ _ => (q.1.threads k).bind fun t =>
            (M0.simage p0).decl.ctxOf t.entry
        | _ => none) = [] := by
      apply filterMap_nil_of_forallS
      intro q hq
      obtain ⟨-, hclass⟩ := (s_run_class hos hhw hrun (p0_inv_start os)).2 q hq
      obtain ⟨st, e⟩ := q
      cases e <;> first | rfl | simp only [sClassP0] at hclass
    exact hleft.trans hright.symm
  · intro c _ _
    rw [p0_sMarksOf_nil, aMarksOf_nil_of_allowed (a_class_p0 hrows hreach).2.2 c]
  · obtain ⟨t, ht, -⟩ := hphaseEnd
    exact endRel_p0 hinvEnd ⟨t, ht⟩ hu'

end Gabbro.Core.Goal
