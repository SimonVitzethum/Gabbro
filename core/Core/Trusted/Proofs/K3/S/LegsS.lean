module

public import Core.Trusted.Proofs.K3.S.FlowS
public import Core.Trusted.Goal.LegsS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The run guarantees of the image of `p0` on S (assignment A8): every conjunct of `Guarantees` except
  `NoDownFlow`, and every conjunct of `Guarantees2` except `AnswersCurrent`, holds for every run of
  the image. Most are vacuous: no step marks an operation, accesses memory, allocates, locks, gives,
  wraps or asks, no call is a mapping, a grant, a stop, a spawn or an input call, the only call
  reads an empty range, and every declared limit, budget, share, protocol and reach is undeclared.
  `CtxKnown` holds because thread `0` at entry `0` is the only thread. Assembly into `Guarantees`,
  `Guarantees2` and `sRunList` closes the file.
-/

/-- A marked operation at any step of any trace of the image of `p0` is impossible. -/
theorem op_none_elim {tr : S.STrace} {i : Nat} {o : S.SOpV} (h : tr.op (M0.simage p0) i = some o) :
    False := by
  rw [tr_op_none tr i] at h
  cases h

/-- No step of a trace gives a region, by allocation, give or protect: no thread holds a region. -/
theorem no_givesWith {tr : S.STrace} {k base g : Nat} {w : Bool} :
    ¬ S.GivesWith tr (M0.simage p0) k base g w := by
  intro hg
  rcases hg with ⟨_, _, halloc, _, _⟩ | ⟨_, _, hop, _⟩ | ⟨_, _, hop, _, _, _, _⟩
  · exact tr_alloc_false halloc
  · exact op_none_elim hop
  · exact op_none_elim hop

/-- No region is held at any step of any trace of the image of `p0`. -/
theorem no_holdsWith {tr : S.STrace} {k base i : Nat} {w : Bool} :
    ¬ S.HoldsWith tr (M0.simage p0) k base i w := by
  intro h
  induction h with
  | given _ _ hg _ _ => exact no_givesWith hg
  | stopped _ _ _ _ _ _ ih => exact ih

/-- No region is live at any step of any trace of the image of `p0`. -/
theorem no_liveAt {tr : S.STrace} {c i : Nat} : ¬ S.LiveAt tr (M0.simage p0) c i := by
  intro h
  obtain ⟨_, _, _, halloc, _, _, _⟩ := h
  exact tr_alloc_false halloc

/-- Memory safety for runs of the image of `p0`. -/
theorem k3_s_memSafe {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.MemSafe tr (M0.simage p0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c base size label s e k t halloc
    exact (tr_alloc_false halloc).elim
  · intro c base size label b n halloc
    exact (tr_alloc_false halloc).elim
  · intro c1 c2 b n size l k p1 ly size2 l2 k2 p2 ly2 _ _ hop _
    exact (op_none_elim hop).elim
  · intro i j s s' k k' n n' args args' r r' ps ps' a len a' len' _ _ hi _ hmaps _
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.call k n args r ps) hi
    obtain ⟨-, rfl, -, -, -, -, -⟩ := hclass
    rw [p0_io_one.2.2.2.2.2.2.1 args r] at hmaps
    cases hmaps
  · intro i s k n args r ps a len b m hi hmaps
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.call k n args r ps) hi
    obtain ⟨-, rfl, -, -, -, -, -⟩ := hclass
    rw [p0_io_one.2.2.2.2.2.2.1 args r] at hmaps
    cases hmaps
  · intro i a hacc
    rw [tr_access_none hos hhw hrun i] at hacc
    cases hacc
  · intro i s k n args r ps a len hi w hcase hlen
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.call k n args r ps) hi
    obtain ⟨-, rfl, -, -, -, -, hg4⟩ := hclass
    rcases hcase with ⟨hreads, -⟩ | ⟨hfills, -⟩
    · rw [p0_io_one.2.2.2.2.2.2.2.1 args] at hreads
      simp only [Option.some.injEq, Prod.mk.injEq] at hreads
      obtain ⟨-, hlen2⟩ := hreads
      rw [hg4] at hlen2
      exact absurd hlen (by omega)
    · rw [p0_io_one.2.2.1 args] at hfills
      cases hfills
  · intro i s k a hi
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.flush k a) hi
    simp only [sClassP0] at hclass
  · intro f k b _ hends
    simp only [S.EndsRegion] at hends
    rcases hends with ⟨_, hop⟩ | hop
    · exact (op_none_elim hop).elim
    · exact (op_none_elim hop).elim
  · intro i s k hi
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.trap k) hi
    simp only [sClassP0] at hclass

/-- Disjointness for runs of the image of `p0`. -/
theorem k3_s_disjoint {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.Disjoint tr (M0.simage p0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c b s l halloc
    exact (tr_alloc_false halloc).elim
  · intro c b s l k p ly hop
    exact (op_none_elim hop).elim
  · intro i c c' b s l b' s' l' h1
    exact (no_liveAt h1).elim

/-- Race freedom for runs of the image of `p0`: the only touches are empty reads of the output call
    and single-byte touches of the outside, which either cannot overlap or are both atomic. -/
theorem k3_s_raceFree {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.RaceFree tr (M0.simage p0) := by
  have htouches : ∀ i x, x ∈ tr.touches (M0.simage p0) i →
      x.len = 0 ∨ (x.outside = true ∧ x.atomic = true ∧ x.len = 1) := by
    intro i x hx
    cases hi : tr[i]? with
    | none =>
        simp only [STrace.touches, hi, tr_access_none hos hhw hrun i, Option.toList_none,
          List.map_nil, List.not_mem_nil] at hx
    | some p =>
        obtain ⟨st, e⟩ := p
        obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i st e hi
        cases e with
        | exec k rip =>
            simp only [STrace.touches, hi, tr_access_none hos hhw hrun i, Option.toList_none,
              List.map_nil, List.not_mem_nil] at hx
        | call k n args r ps =>
            obtain ⟨-, rfl, hps, -, -, -, hg4⟩ := hclass
            have hreads : (M0.simage p0).io.reads 1 args = some (args.getD 3 0, 0) := by
              rw [p0_io_one.2.2.2.2.2.2.2.1 args, hg4]
            have hfills : (M0.simage p0).io.fills 1 args = none := p0_io_one.2.2.1 args
            simp only [STrace.touches, hi, hreads, hfills, hps, Option.toList_some,
              Option.toList_none, List.map_cons, List.map_nil, List.append_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            subst hx
            exact Or.inl rfl
        | outside party a v =>
            simp only [STrace.touches, hi, List.mem_singleton] at hx
            subst hx
            exact Or.inr ⟨rfl, rfl, rfl⟩
        | outsideRead party a =>
            simp only [STrace.touches, hi, List.mem_singleton] at hx
            subst hx
            exact Or.inr ⟨rfl, rfl, rfl⟩
        | drain k p =>
            simp only [sClassP0] at hclass
        | flush k a =>
            simp only [sClassP0] at hclass
        | evict w =>
            simp only [STrace.touches, hi, tr_access_none hos hhw hrun i, Option.toList_none,
              List.map_nil, List.not_mem_nil] at hx
        | crash =>
            simp only [STrace.touches, hi, tr_access_none hos hhw hrun i, Option.toList_none,
              List.map_nil, List.not_mem_nil] at hx
        | fault a v =>
            simp only [sClassP0] at hclass
        | glitch k r v =>
            simp only [sClassP0] at hclass
        | spec k sc obs =>
            simp only [STrace.touches, hi, tr_access_none hos hhw hrun i, Option.toList_none,
              List.map_nil, List.not_mem_nil] at hx
        | sampled src v =>
            simp only [STrace.touches, hi, tr_access_none hos hhw hrun i, Option.toList_none,
              List.map_nil, List.not_mem_nil] at hx
        | trap k =>
            simp only [sClassP0] at hclass
        | flushDone k a =>
            simp only [sClassP0] at hclass
        | stopNow j k =>
            simp only [sClassP0] at hclass
        | wait k =>
            simp only [sClassP0] at hclass
        | offer k n =>
            simp only [sClassP0] at hclass
  intro i j x y hx hy _ h1 h2 _ hnot
  rcases htouches i x hx with hx0 | ⟨hxout, hxatom, hxlen⟩ <;>
    rcases htouches j y hy with hy0 | ⟨hyout, hyatom, hylen⟩
  · omega
  · omega
  · omega
  · exact (hnot ⟨hxatom, hyatom, Or.inl hxout⟩).elim

/-- Lock discipline for runs of the image of `p0`. -/
theorem k3_s_lockDiscipline {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.LockDiscipline tr (M0.simage p0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i k l rank _ hop
    exact (op_none_elim hop).elim
  · intro i k l _ hop
    exact (op_none_elim hop).elim
  · intro i j l r r' hop
    exact (op_none_elim hop).elim

/-- Lock exclusion for runs of the image of `p0`. -/
theorem k3_s_lockExclusive {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.LockExclusive tr (M0.simage p0) := by
  intro i j k k' l r r' _ _ hop
  exact (op_none_elim hop).elim

/-- Confinement for runs of the image of `p0`. -/
theorem k3_s_confined {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.Confined tr (M0.simage p0) hw := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k dst base keep w _ hop
    exact (op_none_elim hop).elim
  · intro i s k n args r ps dst base size w hi hg
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.call k n args r ps) hi
    obtain ⟨-, rfl, -, -, -, -, -⟩ := hclass
    rw [p0_io_one.2.2.2.2.1 args] at hg
    cases hg
  · intro f base party hends
    simp only [S.EndsRegion] at hends
    rcases hends with ⟨_, hop⟩ | hop
    · exact (op_none_elim hop).elim
    · exact (op_none_elim hop).elim
  · intro i k dst base keep w _ hop
    exact (op_none_elim hop).elim
  · intro i j hstops
    obtain ⟨s0, k0, n, args, r, ps, t0, hi, hio, -, -, -⟩ := hstops
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s0 (.call k0 n args r ps) hi
    obtain ⟨-, rfl, -, -, -, -, -⟩ := hclass
    rw [p0_io_stops_one] at hio
    cases hio

/-- Leak freedom for runs of the image of `p0`: no thread ends. -/
theorem k3_s_noLeak {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.NoLeak tr (M0.simage p0) s := by
  intro i k base hends
  rcases hends with h | h
  · exact ((tr_ends_false hos hhw hrun).1 h).elim
  · exact ((tr_ends_false hos hhw hrun).2 h).elim

/-- Erasure for runs of the image of `p0`: no trap and no domain switch. -/
theorem k3_s_erasure {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.Erasure tr (M0.simage p0) s := by
  refine ⟨?_, ?_⟩
  · intro i k kt st hi
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i st (.trap kt) hi
    simp only [sClassP0] at hclass
  · intro i k d' _ hop
    exact (op_none_elim hop).elim

/-- Memory limits for runs of the image of `p0`: none declared. -/
theorem k3_s_memoryWithin {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.MemoryWithin tr (M0.simage p0) := by
  intro i d lim hlim
  rw [p0_decl_fields.1 d] at hlim
  cases hlim

/-- Clauses for runs of the image of `p0`. -/
theorem k3_s_clausesKept {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.ClausesKept tr (M0.simage p0) := by
  intro i h hop
  exact (op_none_elim hop).elim

/-- Order obligations for runs of the image of `p0`. -/
theorem k3_s_required {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.Required tr (M0.simage p0) := by
  intro i p hop
  exact (op_none_elim hop).elim

/-- Answer provenance for runs of the image of `p0`. -/
theorem k3_s_askProvenance {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.AskProvenance tr (M0.simage p0) := by
  intro i k q v _ hop
  exact (op_none_elim hop).elim

/-- Every thread of a run of the image of `p0` belongs to context `0` at entry `0`. -/
theorem k3_s_ctxKnown {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.CtxKnown tr (M0.simage p0) := by
  intro i k t ht
  cases hi : tr[i]? with
  | none =>
      simp only [STrace.threadAt, hi, Option.bind_none] at ht
      cases ht
  | some p =>
      obtain ⟨st, e⟩ := p
      obtain ⟨hinvst, -⟩ := (s_trace_class hos hhw hrun).2 i st e hi
      simp only [STrace.threadAt, hi] at ht
      change st.threads k = some t at ht
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨0, ?_⟩
        rw [(hinvst.2.1 t ht).1, p0_simage_ctxOf]
        rfl
      · rw [hinvst.1 k hk0] at ht
        cases ht

/-- Typed memory for runs of the image of `p0`: no access. -/
theorem k3_s_typed {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.Typed tr (M0.simage p0) := by
  intro i a hacc
  rw [tr_access_none hos hhw hrun i] at hacc
  cases hacc

/-- Current answers for runs of the image of `p0`: no use of an answer. -/
theorem k3_s_current {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.Current tr (M0.simage p0) := by
  intro i k q v _ hop
  exact (op_none_elim hop).elim

/-- Cryptographic hygiene for runs of the image of `p0`: no access, grant, crypto, mac or wrap, and
    the only read range is empty. -/
theorem k3_s_cryptoHygiene {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.CryptoHygiene tr (M0.simage p0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a c hacc
    rw [tr_access_none hos hhw hrun i] at hacc
    cases hacc
  · intro i s k n args r ps dst base size w hi hg
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.call k n args r ps) hi
    obtain ⟨-, rfl, -, -, -, -, -⟩ := hclass
    rw [p0_io_one.2.2.2.2.1 args] at hg
    cases hg
  · intro i s k n args r ps a len hi hreads x c hle hlt
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.call k n args r ps) hi
    obtain ⟨-, rfl, -, -, -, -, hg4⟩ := hclass
    rw [p0_io_one.2.2.2.2.2.2.2.1 args] at hreads
    simp only [Option.some.injEq, Prod.mk.injEq] at hreads
    obtain ⟨-, hlen2⟩ := hreads
    rw [hg4] at hlen2
    exact absurd hlt (by omega)
  · intro i key nonce p hop
    exact (op_none_elim hop).elim
  · intro i s k rip d kr a hi hmac
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.exec k rip) hi
    rcases hclass.2 with ⟨d0, imm, hcode⟩ | ⟨-, hcode⟩ <;> rw [hcode] at hmac <;> cases hmac
  · intro i j base size size' label label' p p' ly ly' _ hop
    exact (op_none_elim hop).elim
  · intro i key dest hop
    exact (op_none_elim hop).elim
  · intro i key dest j s k rip t o hop
    exact (op_none_elim hop).elim
  · intro i key dest j s k n args r ps a len hop
    exact (op_none_elim hop).elim
  · intro i key dest j s party ad hop
    exact (op_none_elim hop).elim
  · intro i key dest j s k n args r ps dst base size w hop
    exact (op_none_elim hop).elim

/-- Constant time for runs of the image of `p0`: no declared duration. -/
theorem k3_s_constTime {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.ConstTime tr (M0.simage p0) := by
  intro n hct
  rw [p0_decl_fields.2.2.2.2.2.2.1] at hct
  cases hct

/-- Budgets for runs of the image of `p0`: none declared. -/
theorem k3_s_budgetsMet {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.BudgetsMet tr (M0.simage p0) := by
  intro d b hbudget
  rw [p0_decl_fields.2.1 d] at hbudget
  cases hbudget

/-- Hold limits for runs of the image of `p0`: none declared. -/
theorem k3_s_holdWithin {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.HoldWithin tr (M0.simage p0) := by
  refine ⟨?_, ?_⟩
  · intro i k l rank lim _ hop hlim
    rw [p0_decl_fields.2.2.2.1 l] at hlim
    cases hlim
  · intro i k l rank lim j d _ hop hlim
    rw [p0_decl_fields.2.2.2.1 l] at hlim
    cases hlim

/-- Crash consistency for runs of the image of `p0`: recovery always holds. -/
theorem k3_s_crashConsistent {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.CrashConsistent tr (M0.simage p0) := by
  intro i s hi
  exact p0_decl_fields.2.2.2.2.2.2.2.1 s.durable

/-- Protocols for runs of the image of `p0`: none declared. -/
theorem k3_s_protocolsKept {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.ProtocolsKept tr (M0.simage p0) := by
  intro ch ts hproto
  rw [p0_decl_fields.2.2.2.2.2.1 ch] at hproto
  cases hproto

/-- Reach for runs of the image of `p0`: none declared. -/
theorem k3_s_reachKept {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.ReachKept tr (M0.simage p0) := by
  intro i k c chs qs _ _ hreach
  rw [p0_decl_fields.2.2.2.2.1 c] at hreach
  cases hreach

/-- Releases for runs of the image of `p0`: no release is marked. -/
theorem k3_s_releasesDeclared {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.ReleasesDeclared tr (M0.simage p0) := by
  refine ⟨?_, ?_⟩
  · intro i k ch q v _ hop
    exact (op_none_elim hop).elim
  · intro i s k n args r ps hi hop
    exact (op_none_elim hop).elim

/-- Once per start for runs of the image of `p0`: no input and no start. -/
theorem k3_s_oncePerStart {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.OncePerStart tr (M0.simage p0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k k' q l l' r r' _ hinput
    exact (tr_input_false hos hhw hrun hinput).elim
  · intro i j t t' c _ hstarts
    exact (tr_starts_false hos hhw hrun hstarts).elim
  · intro i t hstarts
    exact (tr_starts_false hos hhw hrun hstarts).elim

/-- Domain switches for runs of the image of `p0`: none marked. -/
theorem k3_s_switchesDeclared {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.SwitchesDeclared tr (M0.simage p0) := by
  intro i k d _ hop
  exact (op_none_elim hop).elim

/-- Stores within label for runs of the image of `p0`: no access and no stored bytes. -/
theorem k3_s_storesWithinLabel {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.StoresWithinLabel tr (M0.simage p0) := by
  refine ⟨?_, ?_⟩
  · intro i a hacc
    rw [tr_access_none hos hhw hrun i] at hacc
    cases hacc
  · intro i s k n args r ps p hi hp
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.call k n args r ps) hi
    obtain ⟨-, -, rfl, -, -, -, -⟩ := hclass
    exact (List.not_mem_nil hp).elim

/-- Shared marking for runs of the image of `p0`: no access. -/
theorem k3_s_sharedMarked {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    S.SharedMarked tr (M0.simage p0) hw := by
  intro i acc s k rip hacc
  rw [tr_access_none hos hhw hrun i] at hacc
  cases hacc

end Gabbro.Core.Goal
