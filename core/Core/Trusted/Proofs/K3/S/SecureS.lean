module

public import Core.Trusted.Proofs.K3.S.ContinuesS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The comparison legs of the image of `p0` on S (assignment A8): noninterference by the identity
  run (there are no inputs and, along a run of the image, no outside writes), determinism vacuous
  (the image declares none), sequential consistency by the identity run (there is no store), effects
  faithful (the only call is the classified output call), masked faults vacuous (none declared),
  shares vacuous (none declared), and the probabilistic guarantees vacuous (no declared bounds).
-/

/-- A filterMap that is nowhere defined is empty. -/
theorem filterMap_range_none {β : Type} (f : Nat → Option β) (hf : ∀ i, f i = none) :
    ∀ n, (List.range n).filterMap f = [] := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.filterMap_append, ih]
      simp only [List.filterMap_cons, hf n, Option.toList_none, List.filterMap_nil,
        List.append_nil]

/-- A run of the image of `p0` has no inputs at all. -/
theorem inputs_none_of_run {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) (low : Bool) (ℓ : Nat) :
    S.inputs (M0.simage p0) low ℓ tr = [] := by
  show (List.range tr.length).filterMap _ = []
  apply filterMap_range_none
  intro i
  cases hi : tr[i]? with
  | none => simp only [hi]
  | some p =>
      obtain ⟨st, e⟩ := p
      obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i st e hi
      cases e with
      | call k n args r ps =>
          obtain ⟨-, rfl, -, -, -, -, -⟩ := hclass
          have hin : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
          simp only [hi, hin]
      | exec k rip => simp only [hi]
      | drain k p => simp only [sClassP0] at hclass
      | flush k a => simp only [sClassP0] at hclass
      | evict w => simp only [hi]
      | crash => simp only [hi]
      | fault a v => simp only [sClassP0] at hclass
      | glitch k r v => simp only [sClassP0] at hclass
      | spec k sc obs => simp only [hi]
      | outside party a v => simp only [hi]
      | outsideRead party a => simp only [hi]
      | sampled src v => simp only [hi]
      | trap k => simp only [sClassP0] at hclass
      | flushDone k a => simp only [sClassP0] at hclass
      | wait k => simp only [sClassP0] at hclass
      | offer k n => simp only [sClassP0] at hclass
      | stopNow j k => simp only [sClassP0] at hclass

/-- Along a run of the image of `p0` that keeps the outside's windows, no environment step is
    visible at the high level: none is an outside write and the rest are timed only. -/
theorem envIn_false_none {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s)
    (hkeep : S.OutsideKeeps tr (M0.simage p0) hw hw.confined) (ℓ : Nat) :
    S.envIn (M0.simage p0) false ℓ tr = [] := by
  show (List.range tr.length).filterMap _ = []
  apply filterMap_range_none
  intro i
  cases hi : tr[i]? with
  | none => simp only [hi]
  | some p =>
      obtain ⟨st, e⟩ := p
      cases e with
      | outside party a v =>
          exact absurd hi (((s_no_outside (os := os) hkeep).1 i st party a v))
      | exec k rip => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | drain k p => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | call k n args r ps => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | flush k a => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | evict w => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | crash => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | fault a v => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | glitch k r v => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | spec k sc obs => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | outsideRead party a => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | sampled src v => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | trap k => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | flushDone k a => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | wait k => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | offer k n => simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | stopNow j k => simp only [hi, Bool.false_eq_true, ↓reduceIte]

/-- Noninterference of the image of `p0` on S, with and without time, by the identity run. -/
theorem k3_s_secure {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) (ℓ : Nat) (timed : Bool) :
    S.Secure (M0.simage p0) os hw ℓ timed := by
  intro tr hRuns
  have hRuns' := hRuns
  obtain ⟨⟨s0, hrun⟩, hkeep⟩ := hRuns
  refine ⟨tr, hRuns', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b ha hb _
    rw [ha] at hb
    cases hb
    rfl
  · intro p hp
    rw [inputs_none_of_run hos hhw hrun false ℓ] at hp
    exact (List.not_mem_nil hp).elim
  · rw [inputs_none_of_run hos hhw hrun true ℓ]
  · intro p hp
    rw [envIn_false_none hos hhw hrun hkeep ℓ] at hp
    exact (List.not_mem_nil hp).elim
  · by_cases ht : timed = true
    · rw [if_pos ht]
    · rw [if_neg ht]
  · intro _
    rfl
  · by_cases ht : timed = true
    · rw [if_pos ht]
    · rw [if_neg ht]

/-- Determinism of the image of `p0` on S: `p0` declares none. -/
theorem k3_s_deterministic {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.Deterministic (M0.simage p0) os hw := by
  intro hdet
  rw [p0_decl_fields.2.2.2.2.2.2.2.2.1] at hdet
  cases hdet

/-- Sequential consistency of the image of `p0` on S: there is no store, so every run is its own
    sequentially consistent run. -/
theorem k3_s_seqConsistent {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.SeqConsistent (M0.simage p0) os hw := by
  intro tr hRuns _
  have hRuns' := hRuns
  obtain ⟨⟨s0, hrun⟩, -⟩ := hRuns
  refine ⟨tr, hRuns', ⟨?_, ?_⟩, rfl, fun c => rfl⟩
  · intro i s k rip o r hi hcode _
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.exec k rip) hi
    rcases hclass.2 with ⟨d, imm, hc⟩ | ⟨-, hc⟩ <;> rw [hc] at hcode <;> cases hcode
  · intro i s k n args r ps m hi hm
    obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.call k n args r ps) hi
    obtain ⟨-, -, rfl, -, -, -, -⟩ := hclass
    simp only [List.length_nil] at hm
    exact absurd hm (Nat.not_lt_zero m)

/-- Effects of the image of `p0` on S reach the outside only through the output classification of
    call `1`. -/
theorem k3_s_effectsFaithful {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.EffectsFaithful (M0.simage p0) os hw := by
  intro tr hRuns i s k n args r ps hi
  obtain ⟨⟨s0, hrun⟩, -⟩ := hRuns
  obtain ⟨-, hclass⟩ := (s_trace_class hos hhw hrun).2 i s (.call k n args r ps) hi
  obtain ⟨-, rfl, -, -, -, -, -⟩ := hclass
  refine Or.inl ?_
  have hout : (M0.simage p0).io.output 1 args =
      some (args.getD 0 0, args.getD 1 0, args.getD 2 0) := congrFun p0_io_one.1 args
  rw [hout]
  rfl

/-- Faults of the image of `p0` on S are masked vacuously: none is declared. -/
theorem k3_s_faultsMasked {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.FaultsMasked (M0.simage p0) os hw := by
  refine ⟨?_, ?_⟩
  · intro k pt hf
    rw [p0_decl_fields.2.2.2.2.2.2.2.2.2.1] at hf
    cases hf
  · intro k p hf
    rw [p0_decl_fields.2.2.2.2.2.2.2.2.2.1] at hf
    cases hf

/-- Shares of the image of `p0` on S: none is declared. -/
theorem k3_s_sharesKept {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.SharesKept (M0.simage p0) os hw := by
  refine ⟨?_, ?_⟩
  · intro tr s k t d sh _ _ _ _ _ hshare
    rw [p0_decl_fields.2.2.1 d] at hshare
    cases hshare
  · intro b st lb _ _ _ _ n k t d sh _ _ _ hshare _
    rw [p0_decl_fields.2.2.1 d] at hshare
    cases hshare

/-- The probabilistic guarantees of the image of `p0` on S are vacuous: `p0` declares no bound on
    ending, no almost-sure ending, no expected bound, no privacy and no guessing bound. -/
theorem k3_s_probGuaranteesS {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.ProbGuaranteesS (M0.simage p0) os hw := by
  have hrandom : ∀ q, (M0.simage p0).decl.random q = [] := by
    intro q
    rw [p0_simage_decl]
    exact p0_sdeclOf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [hrandom q] at hws
    subst hws
    exact (hne rfl).elim
  · intro A _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c n p r hends
      rw [p0_decl_fields.2.2.2.2.2.2.2.2.2.2.1] at hends
      exact (List.not_mem_nil hends).elim
    · intro c hterm
      rw [p0_decl_fields.2.2.2.2.2.2.2.2.2.2.2.1 c] at hterm
      cases hterm
    · intro c b hexp
      rw [p0_decl_fields.2.2.2.2.2.2.2.2.2.2.2.2.1 c] at hexp
      cases hexp
    · intro q p r A' ℓ hpriv
      rw [p0_decl_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q] at hpriv
      cases hpriv
    · intro q p r b hguess
      rw [p0_decl_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q] at hguess
      cases hguess

end Gabbro.Core.Goal
