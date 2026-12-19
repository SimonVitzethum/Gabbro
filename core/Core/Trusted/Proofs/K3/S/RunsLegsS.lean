module

public import Core.Trusted.Proofs.K3.S.RunsS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The run guarantees of the image of `p0` on S (assignment A8, run legs): thread `0` exists at every
  state of every run, no step marks a language operation or accesses memory, no step allocates, is an
  input, starts or ends a thread, and every field of `Guarantees` except `NoDownFlow` holds. The
  marks are all `none` (`p0_simage_ann_none`), the code holds no load, store or allocation, and the
  only call is the output call `1`.
-/

/-- The declaration facts of `p0` on S used by the run legs: limits, budgets, shares, holds, reach,
    protocol and duration are undeclared, recovery always holds, faults are undeclared and no durable
    region, outside party or device is declared. -/
theorem p0_decl_fields : (∀ d, (M0.simage p0).decl.memLimit d = none) ∧
    (∀ d, (M0.simage p0).decl.budget d = none) ∧ (∀ d, (M0.simage p0).decl.share d = none) ∧
    (∀ l, (M0.simage p0).decl.holdLimit l = none) ∧ (∀ c, (M0.simage p0).decl.reach c = none) ∧
    (∀ ch, (M0.simage p0).decl.protocol ch = none) ∧ (M0.simage p0).decl.ctDuration = none ∧
    (∀ b, (M0.simage p0).decl.recover b = true) ∧ (M0.simage p0).decl.deterministic = false ∧
    (M0.simage p0).decl.faults = none ∧ (M0.simage p0).decl.ends = [] ∧
    (∀ c, (M0.simage p0).decl.terminates c = false) ∧
    (∀ c, (M0.simage p0).decl.expected c = none) ∧
    (∀ q, (M0.simage p0).decl.privacy q = none) ∧ (∀ q, (M0.simage p0).decl.guess q = none) ∧
    (M0.simage p0).decl.durable = none ∧ (∀ c, (M0.simage p0).decl.outside c = false) ∧
    ∀ c, (M0.simage p0).decl.device c = false := by
  obtain ⟨-, ho, -, -, -, hmem, hbudget, hshare, hhold, hreach, -, hproto, -, hct, hrecover,
    hdet, hf, -, hends, hterm, hexp, hpriv, hguess, -, hdurable, -, hdevice⟩ := p0_sdeclOf
  rw [p0_simage_decl]
  exact ⟨hmem, hbudget, hshare, hhold, hreach, hproto, hct, hrecover, hdet, hf, hends, hterm,
    hexp, hpriv, hguess, hdurable, ho, hdevice⟩

/-- One step from a state satisfying `p0Inv` with thread `0` present keeps thread `0` present. -/
theorem s_step_thread0 {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} {e : S.SEv} {s' : S.SState} (hinv : p0Inv s)
    (hex : (s.threads 0).isSome = true)
    (hstep : S.SStep (M0.simage p0).code os hw s e s') : (s'.threads 0).isSome = true := by
  obtain ⟨hinv_threads, hinv0, -, -⟩ := hinv
  have hk_of_thread : ∀ {k : Nat} {t : S.Thread}, s.threads k = some t → k = 0 := by
    intro k t hk
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv_threads k hk0] at hk
      cases hk
  cases hstep with
  | exec hk hdone hblocked hcode henc hexec hbuflim hflcond hsplitcond hstopn =>
      rename_i k t t' i m'
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      rfl
  | drain hk hbuf =>
      rename_i k t p rest
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      rfl
  | call hk hdone hcode hstops hspawncond hbuflim hblockscond hrword hbytes hans hstopn =>
      rename_i k r t ps
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hrax⟩ := hinv0 t hk
      have hrip6 : t.rip = 6 := by
        rcases p0_simage_code_cases t.rip .syscall hcode with
          (⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ |
          ⟨h, hcontra⟩ | ⟨h, -⟩ | ⟨h, hcontra⟩) <;> first | exact h | cases hcontra
      have hrax1 : t.reg .rax = 1 := hrax hrip6
      obtain ⟨hspawn1, hstops1, -, -, hmaps1⟩ := p0_os_call1 hos
      have hst1 : os.stops 1 t.args = none := by
        cases hst : os.stops 1 t.args with
        | none => rfl
        | some kk => exact absurd hst (hstops1 t.args kk)
      have hstop : s.stopped os 0 t = none := by
        show (match os.stops (t.reg .rax) t.args with
          | some j => if j = 0 then none else if decide (j ∈ List.map Prod.fst s.stopping) then none else (s.threads j).bind fun u => if u.done then none else some (j, u)
          | none => none) = none
        rw [hrax1, hst1]
      have hrng : os.maps (t.reg .rax) t.args r = none := by
        rw [hrax1]
        exact hmaps1 t.args r
      have hspawn : os.spawn (t.reg .rax) t.args = none := by
        rw [hrax1]
        exact hspawn1 t.args
      simp only [S.callState, hstop, hrng, hspawn, ↓reduceIte, Option.isSome_some]
  | flush hk hdone hblocked hcode henc hstopn =>
      rename_i k t o
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      rfl
  | evict => exact hex
  | crash hcr =>
      rfl
  | fault hf hv => exact hex
  | glitch hgl hv hk hd hb hstopn =>
      rename_i k t r v
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      rfl
  | spec hk hd hb htrans hstopn => exact hex
  | outside hv => exact hex
  | outsideRead => exact hex
  | sampled h1 h2 h3 h4 => exact hex
  | trap hk hd hb hcode hnd hstopn =>
      rename_i k t r
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      show ((s.threads 0).map _).isSome = true
      rw [Option.isSome_map]
      exact hex
  | flushDone hmem => exact hex
  | wait hk hd hcode hblocks hb hstopn =>
      rename_i k t
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      rfl
  | splitTrap hk hd hb henc hsd hcode hcross hstopn =>
      rename_i k t o r
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      show ((s.threads 0).map _).isSome = true
      rw [Option.isSome_map]
      exact hex
  | outsideOffer hk hd hcode hblocks _ => exact hex
  | udTrap hk hd hb hfetch hstopn =>
      rename_i k t
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      show ((s.threads 0).map _).isSome = true
      rw [Option.isSome_map]
      exact hex
  | stopNow hk hdone hstopin hjk =>
      rename_i k j u
      by_cases hj0 : j = 0
      · subst hj0
        show (if (0 : Nat) = 0 then some (S.Thread.stopped u) else s.threads 0).isSome = true
        rfl
      · show (if (0 : Nat) = j then some (S.Thread.stopped u) else s.threads 0).isSome = true
        rw [if_neg (by omega : ¬ ((0 : Nat) = j))]
        exact hex

/-- Thread `0` is present at the end state and at every pre-state of a run of the image of `p0`. -/
theorem s_run_thread0 {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : ∀ {s0 : S.SState} {tr : S.STrace} {s1 : S.SState},
    S.SRun (M0.simage p0) os hw s0 tr s1 → p0Inv s0 → (s0.threads 0).isSome = true →
    (s1.threads 0).isSome = true ∧ ∀ p ∈ tr, (p.1.threads 0).isSome = true := by
  intro s0 tr s1 hrun
  induction hrun with
  | nil s =>
      intro _ hex
      exact ⟨hex, fun p hp => by cases hp⟩
  | cons hstep _ ih =>
      intro hinv hex
      have hinv1 : p0Inv _ := (s_step_class hos hhw hinv hstep).1
      have hex1 : (SState.threads _ 0).isSome = true := s_step_thread0 hos hhw hinv hex hstep
      obtain ⟨hend, hall⟩ := ih hinv1 hex1
      refine ⟨hend, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hex
      · exact hall p hp

/-- Thread `0` is present at the end state and at every indexed pre-state of a run of the image of
    `p0` from its start. -/
theorem s_trace_thread0 {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    (s.threads 0).isSome = true ∧ ∀ (i : Nat) (st : S.SState) (e : S.SEv),
      tr[i]? = some (st, e) → (st.threads 0).isSome = true := by
  have hstart : ((S.SState.start os).threads 0).isSome = true := rfl
  obtain ⟨hend, hall⟩ := s_run_thread0 hos hhw hrun (p0_inv_start os) hstart
  refine ⟨hend, fun i st e hi => ?_⟩
  have hmem : (st, e) ∈ tr := List.mem_iff_getElem?.2 ⟨i, hi⟩
  exact hall (st, e) hmem

/-- Binding a constant `none` is `none`. -/
theorem option_bind_none_const {α β : Type} (o : Option α) :
    (o.bind fun _ => (none : Option β)) = none := by
  cases o <;> rfl

/-- No step of any trace marks a language operation for the image of `p0`: every annotation is
    `none`. -/
theorem tr_op_none (tr : S.STrace) (i : Nat) : tr.op (M0.simage p0) i = none := by
  cases h : tr[i]? with
  | none => simp only [STrace.op, h]
  | some p =>
      obtain ⟨st, e⟩ := p
      cases e <;> simp only [STrace.op, h, p0_simage_ann_none, option_bind_none_const,
        Option.bind_none, Option.map_none]

/-- No step of a run of the image of `p0` accesses memory: the code holds no load, store or locked
    instruction. -/
theorem tr_access_none {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) (i : Nat) :
    tr.access (M0.simage p0) i = none := by
  cases h : tr[i]? with
  | none => simp only [STrace.access, h]
  | some p =>
      obtain ⟨st, e⟩ := p
      obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i st e h
      cases e with
      | exec k rip =>
          rcases hclass.2 with ⟨d, imm, hcode⟩ | ⟨-, hcode⟩ <;>
            simp only [STrace.access, h, hcode, option_bind_none_const]
      | drain k p => simp only [STrace.access, h]
      | call k n args r ps => simp only [STrace.access, h]
      | flush k a => simp only [STrace.access, h]
      | evict w => simp only [STrace.access, h]
      | crash => simp only [STrace.access, h]
      | fault a v => simp only [STrace.access, h]
      | glitch k r v => simp only [STrace.access, h]
      | spec k sc obs => simp only [STrace.access, h]
      | outside party a v => simp only [STrace.access, h]
      | outsideRead party a => simp only [STrace.access, h]
      | sampled src v => simp only [STrace.access, h]
      | trap k => simp only [STrace.access, h]
      | flushDone k a => simp only [STrace.access, h]
      | wait k => simp only [STrace.access, h]
      | offer k n => simp only [STrace.access, h]
      | stopNow j k => simp only [STrace.access, h]

/-- No step of a trace allocates for the image of `p0`. -/
theorem tr_alloc_false {tr : S.STrace} : ∀ {c base size label : Nat},
    ¬ S.Allocates tr (M0.simage p0) c base size label := by
  intro c base size label halloc
  obtain ⟨_, _, _, hop⟩ := halloc
  rw [tr_op_none tr c] at hop
  cases hop

/-- No step of a run of the image of `p0` is an input. -/
theorem tr_input_false {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    ∀ {i k q l r : Nat}, ¬ tr.input (M0.simage p0) i k q l r := by
  intro i k q l r hinput
  obtain ⟨st, n, args, r', ps, hi, -, hinput, -⟩ := hinput
  obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i st (.call k n args r' ps) hi
  obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass
  subst hn1
  have hnone : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
  rw [hnone] at hinput
  cases hinput

/-- No call of a run of the image of `p0` starts a thread. -/
theorem tr_starts_false {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    ∀ {i t : Nat}, ¬ tr.starts i t := by
  intro i t hstarts
  obtain ⟨st, k, n, args, r, ps, hi, hnone_pre, hisome⟩ := hstarts
  obtain ⟨hinv_i, -⟩ := (s_trace_class hos hhw hrun).2 i st (.call k n args r ps) hi
  have hex_i : (st.threads 0).isSome = true :=
    (s_trace_thread0 hos hhw hrun).2 i st (.call k n args r ps) hi
  by_cases ht0 : t = 0
  · subst ht0
    obtain ⟨t0, ht0_some⟩ := Option.isSome_iff_exists.1 hex_i
    rw [ht0_some] at hnone_pre
    change (false = true) at hnone_pre
    cases hnone_pre
  · cases h2 : tr[i + 1]? with
    | none =>
        rw [h2] at hisome
        change (false = true) at hisome
        cases hisome
    | some p =>
        obtain ⟨st2, e2⟩ := p
        obtain ⟨hinv2, -⟩ := (s_trace_class hos hhw hrun).2 (i + 1) st2 e2 h2
        have hnone2 : (st2.threads t).isSome = false := by
          rw [hinv2.1 t ht0]
          rfl
        rw [h2] at hisome
        change (st2.threads t).isSome = true at hisome
        rw [hnone2] at hisome
        cases hisome

/-- No step of a run of the image of `p0` ends a thread, and no thread has ended at its last step. -/
theorem tr_ends_false {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    (∀ {i k : Nat}, ¬ tr.ends i k) ∧
    ∀ {i k : Nat}, ¬ tr.endsEnd s i k := by
  have hdone_contra : ∀ {st : S.SState} {k : Nat} {t : S.Thread},
      p0Inv st → (st.threads 0).isSome = true → st.threads k = some t → t.done = false := by
    intro st k t hinv hex htk
    obtain ⟨hinv_threads, hinv0, -, -⟩ := hinv
    have hk0 : k = 0 := by
      by_cases hk0' : k = 0
      · exact hk0'
      · rw [hinv_threads k hk0'] at htk
        cases htk
    subst hk0
    exact (hinv0 t htk).2.1
  constructor
  · intro i k hends
    rcases hends with ⟨st, k', n, args, r, ps, hi, -, hdone2⟩ | ⟨st, k', hi, -, -⟩ |
      ⟨st, kk, hi, -, hdone2⟩
    · cases h2 : tr[i + 1]? with
      | none =>
          rw [h2] at hdone2
          change (none : Option Bool) = some true at hdone2
          cases hdone2
      | some p =>
          obtain ⟨st2, e2⟩ := p
          obtain ⟨hinv2, -⟩ := (s_trace_class hos hhw hrun).2 (i + 1) st2 e2 h2
          have hex2 : (st2.threads 0).isSome = true :=
            (s_trace_thread0 hos hhw hrun).2 (i + 1) st2 e2 h2
          rw [h2] at hdone2
          change ((st2.threads k).map S.Thread.done) = some true at hdone2
          by_cases hk0 : k = 0
          · subst hk0
            obtain ⟨t2, ht2⟩ := Option.isSome_iff_exists.1 hex2
            rw [ht2] at hdone2
            have hdf : t2.done = false := hdone_contra hinv2 hex2 ht2
            simp only [Option.map_some, hdf, Option.some.injEq, Bool.false_eq_true] at hdone2
          · rw [hinv2.1 k hk0] at hdone2
            change (none : Option Bool) = some true at hdone2
            cases hdone2
    · obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i st (.trap k') hi
      simp only [sClassP0] at hclass
    · cases h2 : tr[i + 1]? with
      | none =>
          rw [h2] at hdone2
          change (none : Option Bool) = some true at hdone2
          cases hdone2
      | some p =>
          obtain ⟨st2, e2⟩ := p
          obtain ⟨hinv2, -⟩ := (s_trace_class hos hhw hrun).2 (i + 1) st2 e2 h2
          have hex2 : (st2.threads 0).isSome = true :=
            (s_trace_thread0 hos hhw hrun).2 (i + 1) st2 e2 h2
          rw [h2] at hdone2
          change ((st2.threads k).map S.Thread.done) = some true at hdone2
          by_cases hk0 : k = 0
          · subst hk0
            obtain ⟨t2, ht2⟩ := Option.isSome_iff_exists.1 hex2
            rw [ht2] at hdone2
            have hdf : t2.done = false := hdone_contra hinv2 hex2 ht2
            simp only [Option.map_some, hdf, Option.some.injEq, Bool.false_eq_true] at hdone2
          · rw [hinv2.1 k hk0] at hdone2
            change (none : Option Bool) = some true at hdone2
            cases hdone2
  · intro i k hends
    rcases hends with ⟨k', n, args, r, ps, st, hi, -, -, hdone2⟩ | ⟨k', st, hi, -, -, -⟩ |
      ⟨kk, st, hi, -, -, hdone2⟩
    · obtain ⟨hinv_s, -⟩ := s_trace_class hos hhw hrun
      have hex_s : (s.threads 0).isSome = true := (s_trace_thread0 hos hhw hrun).1
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨t2, ht2⟩ := Option.isSome_iff_exists.1 hex_s
        rw [ht2] at hdone2
        have hdf : t2.done = false := hdone_contra hinv_s hex_s ht2
        simp only [Option.map_some, hdf, Option.some.injEq, Bool.false_eq_true] at hdone2
      · rw [hinv_s.1 k hk0] at hdone2
        change (none : Option Bool) = some true at hdone2
        cases hdone2
    · obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i st (.trap k') hi
      simp only [sClassP0] at hclass
    · obtain ⟨hinv_s, -⟩ := s_trace_class hos hhw hrun
      have hex_s : (s.threads 0).isSome = true := (s_trace_thread0 hos hhw hrun).1
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨t2, ht2⟩ := Option.isSome_iff_exists.1 hex_s
        rw [ht2] at hdone2
        have hdf : t2.done = false := hdone_contra hinv_s hex_s ht2
        simp only [Option.map_some, hdf, Option.some.injEq, Bool.false_eq_true] at hdone2
      · rw [hinv_s.1 k hk0] at hdone2
        change (none : Option Bool) = some true at hdone2
        cases hdone2

end Gabbro.Core.Goal
