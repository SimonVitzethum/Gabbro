module

public import Core.Trusted.Proofs.K3.TaintS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The flow legs of a run of the image of `p0` on S (assignment A8), from the taint invariant: every
  output sends data of label `0` on channel `0` and reads an empty range, and no value of any step
  depends on an answer, so acted-on answers are current.
-/

/-- No downward flow for runs of the image of `p0`: every output sends data of label `0` on
    channel `0`, and the only call ever made is an output. -/
theorem k3_s_noDownFlow {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.NoDownFlow tr (M0.simage p0) := by
  have hτ : ∀ i, taintInv (tr.taint (M0.simage p0) i) := taintInv_take hos hhw hrun
  constructor
  · intro i k ch q v houtput
    obtain ⟨st, n, args, r, ps, hi, hkout⟩ := houtput
    obtain ⟨hinvst, hclass⟩ := (s_trace_class hos hhw hrun).2 i st (.call k n args r ps) hi
    obtain ⟨hk0, rfl, -, hg0, -, -, hg4⟩ := hclass
    subst hk0
    have houteq : (M0.simage p0).io.output 1 args = some (ch, q, v) := hkout
    have hout1 : (M0.simage p0).io.output 1 args =
        some (args.getD 0 0, args.getD 1 0, args.getD 2 0) := congrFun p0_io_one.1 args
    rw [hout1] at houteq
    simp only [Option.some.injEq, Prod.mk.injEq] at houteq
    obtain ⟨hch, -, -⟩ := houteq
    have hch0 : ch = 0 := by rw [hch]; exact hg0
    have hreads1 : (M0.simage p0).io.reads 1 args =
        some (args.getD 3 0, args.getD 4 0) := p0_io_one.2.2.2.2.2.2.2.1 args
    obtain ⟨hreg, -, -, -, -, -, -, -, -, -, -, -⟩ := hτ 0
    obtain ⟨hregi, -, -, -, -, -, -, -, -, -, -, -⟩ := hτ i
    have hargs0 : (tr.taint (M0.simage p0) i).args 0 = 0 :=
      (taintInv_args (hτ i) 0).1
    have hargsBut0 : (tr.taint (M0.simage p0) i).argsBut 0
        (M0.simage p0).io.payloadArg 1 = 0 := by
      show ((([GReg.rdi, .rsi, .rdx, .r10, .r8, .r9].zip (List.range 6)).filter
        fun p => decide (some p.2 ≠ (M0.simage p0).io.payloadArg 1)).foldl
        (fun l p => l ||| (tr.taint (M0.simage p0) i).reg 0 p.1)
        ((tr.taint (M0.simage p0) i).pc 0 ||| (tr.taint (M0.simage p0) i).reg 0 .rax)) = 0
      obtain ⟨hpc00, -⟩ := taintInv_pc (hτ i) 0
      rw [hpc00, hregi 0 .rax, Nat.zero_or]
      exact or_fold_zero _ _ (fun p _ => hregi 0 p.1)
    have hexst : (st.threads 0).isSome = true :=
      (s_trace_thread0 hos hhw hrun).2 i st (.call 0 1 args r ps) hi
    obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.1 hexst
    constructor
    · intro _
      have hout : tr.outLabel (M0.simage p0) i 0 = 0 := by
        simp only [STrace.outLabel, hi, ht0, hreads1, hg4, hargs0, S.Taint.range,
          List.range_zero, List.foldl_nil, Nat.or_zero]
      show S.LFlows (tr.outLabel (M0.simage p0) i 0) ch
      rw [hout, hch0]
      show (0 &&& 0) = 0
      rfl
    · have hrel : tr.releaseLabel (M0.simage p0) i 0 = 0 := by
        simp only [STrace.releaseLabel, hi, ht0, hreads1, hg4, hargsBut0, S.Taint.range,
          List.range_zero, List.foldl_nil, Nat.or_zero]
      show S.LFlows (tr.releaseLabel (M0.simage p0) i 0) ch
      rw [hrel, hch0]
      show (0 &&& 0) = 0
      rfl
  · intro i st k n args r ps hi houtnone
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i st (.call k n args r ps) hi
    obtain ⟨-, rfl, -, -, -, -, -⟩ := hclass
    have hout1 : (M0.simage p0).io.output 1 args =
        some (args.getD 0 0, args.getD 1 0, args.getD 2 0) := congrFun p0_io_one.1 args
    rw [hout1] at houtnone
    cases houtnone

/-- Answers acted on are current for runs of the image of `p0`: no value depends on any answer. -/
theorem k3_s_answersCurrent {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.AnswersCurrent tr (M0.simage p0) := by
  intro i k hthread q j hmem
  have hexists : ∃ st e, tr[i]? = some (st, e) ∧ p0Inv st ∧ sClassP0 e := by
    cases hi : tr[i]? with
    | none =>
        simp only [STrace.thread, hi] at hthread
        cases hthread
    | some p =>
        obtain ⟨st, e⟩ := p
        obtain ⟨hinvst, hclass⟩ := (s_trace_class hos hhw hrun).2 i st e hi
        exact ⟨st, e, hi, hinvst, hclass⟩
  obtain ⟨st, e, hi, hinvst, hclass⟩ := hexists
  have hτ := taintInv_take hos hhw hrun i
  cases e with
  | exec k' rip =>
      obtain ⟨-, hclass2⟩ := hclass
      rcases hclass2 with ⟨d, imm, hcode⟩ | ⟨-, hcode⟩ <;>
        simp only [hi, hcode, p0_simage_ann_none, List.nil_append, List.not_mem_nil] at hmem
  | call k' n args r ps =>
      obtain ⟨-, rfl, -, -, -, -, hg4⟩ := hclass
      have hreads1 : (M0.simage p0).io.reads 1 args = some (args.getD 3 0, 0) := by
        rw [p0_io_one.2.2.2.2.2.2.2.1 args, hg4]
      have hargsAns0 : (tr.taint (M0.simage p0) i).argsAns k' = [] :=
        (taintInv_args hτ k').2
      cases htk : st.threads k' <;>
        simp only [hi, htk, hreads1, hg4, p0_simage_ann_none, hargsAns0, option_bind_none_const,
          Option.map_none, S.Taint.rangeAns, List.range_zero, List.flatMap_nil, List.nil_append,
          List.not_mem_nil] at hmem
  | flush k a =>
      simp only [sClassP0] at hclass
  | trap k =>
      simp only [sClassP0] at hclass
  | wait k =>
      simp only [sClassP0] at hclass
  | drain k p =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | evict w =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | crash =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | fault a v =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | glitch k r v =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | spec k sc obs =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | outside party a v =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | outsideRead party a =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | sampled src v =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | flushDone k a =>
      simp only [STrace.thread, hi] at hthread
      cases hthread
  | offer k n =>
      simp only [STrace.thread, hi] at hthread
      cases hthread

end Gabbro.Core.Goal
