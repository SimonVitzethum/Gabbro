module

public import Core.Lang.M0a.Proofs.Goal.Static
public import Core.Trusted.Goal.Statement
public import Core.Trusted.Proofs.Code.ClockPrefixB
public import Core.Trusted.Proofs.Code.Time
public import Core.Trusted.Proofs.Ideal.Own.RefinesA
public import Core.Trusted.Proofs.Ideal.Own.RefinesB

/-
  The conjuncts of the goal about what no text of the stage declares: shares, determinism, faults and the probabilistic
  bounds; and those that hold of every model: the clock of isolated domains, and the refinement, which rests on the
  guarantees of the runs.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

section headed

variable {limit parties : Nat} {links questions starts : List Nat} {text : String}
variable (cls : Headed limit parties links questions starts text)

include cls

theorem Headed.share (d : Nat) : (Decl.ofText text).share d = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.reveal : (Decl.ofText text).reveal = fun _ => 0 :=
  funext fun _ => foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl

theorem Headed.deterministic : (Decl.ofText text).deterministic = false := by
  refine List.any_eq_false.mpr fun d hd h => ?_
  have := cls d hd
  cases d <;> first | exact this.elim | cases h

theorem Headed.ends : (Decl.ofText text).ends = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun d hd => ?_
  have := cls d hd
  cases d <;> first | exact this.elim | rfl

/-- A text that draws nothing keeps its probabilistic guarantees on machine A if what it says of ends is true. -/
theorem Headed.probGuarantees {code : Code} {hw : Hw} {u₀ : CSys} {ℓ : Nat} {within : List (Option CEv) → Prop}
    {kept : Prop} (ht : ∀ c, (Decl.ofText text).terminates c = true → ∀ A : Adversary,
      A.ValidF hw.freshRandom code (Decl.ofText text) hw u₀ → ∃ n, ∀ k, probOfF hw.freshRandom (Decl.ofText text) u₀ A
        (fun h => StepsWithoutEnd code (Decl.ofText text) hw u₀ c n (beforeHw h)) k = 0)
    (he : ∀ c b, (Decl.ofText text).expected c = some b → ∀ A : Adversary,
      A.ValidF hw.freshRandom code (Decl.ofText text) hw u₀ → ∀ k, expOfF hw.freshRandom (Decl.ofText text) u₀ A
        (fun h => (actsCount c (beforeHw h) : ℚ)) k [] ≤ b) :
    ProbGuarantees code (Decl.ofText text) hw u₀ ℓ within kept := by
  refine ⟨fun q ws h hn => absurd (h.symm.trans (cls.random q)) hn, fun A hA _ _ => ⟨fun c n p r h => ?_,
    fun c h ε hε => ?_, fun c b h => he c b h A hA, fun q p r A' h => ?_, fun q p r b h => ?_⟩⟩
  · rw [cls.ends] at h
    cases h
  · obtain ⟨n, h⟩ := ht c h A hA
    exact ⟨n, fun k => le_trans (le_of_eq (h k)) (le_of_lt hε)⟩
  · rw [cls.privacy] at h
    cases h
  · rw [cls.guess] at h
    cases h

/-- A text that draws nothing keeps its probabilistic guarantees on machine B if what it says of ends is true. -/
theorem Headed.probGuaranteesB {E : Execution → Prop} {shared : Nat → Bool} {wall : List (Ctx × Nat) → Nat}
    {isolated : Nat → Bool} {fresh : Bool} {ℓ : Nat} {dom0 : Ctx → Nat} {kept : Prop}
    (ht : ∀ c, (Decl.ofText text).terminates c = true → ∀ A : AdversaryB, A.ValidF fresh E (Decl.ofText text) dom0 →
      ∃ n, ∀ k, probBF fresh (Decl.ofText text) dom0 A
        (fun h => StepsWithoutEndB E (Decl.ofText text).outside dom0 c n (beforeHwB h)) k = 0)
    (he : ∀ c b, (Decl.ofText text).expected c = some b → ∀ A : AdversaryB, A.ValidF fresh E (Decl.ofText text) dom0 →
      ∀ k, expBF fresh (Decl.ofText text) dom0 A (fun h => ((lastExec dom0 (beforeHwB h)).actsOf c : ℚ)) k ≤ b) :
    ProbGuaranteesB E (Decl.ofText text) shared wall isolated fresh ℓ dom0 kept := by
  refine ⟨fun q ws h hn => absurd (h.symm.trans (cls.random q)) hn, fun A hA _ => ⟨fun c n p r h => ?_,
    fun c h ε hε => ?_, fun c b h => he c b h A hA, fun q p r A' h => ?_, fun q p r b h => ?_⟩⟩
  · rw [cls.ends] at h
    cases h
  · obtain ⟨n, h⟩ := ht c h A hA
    exact ⟨n, fun k => le_trans (le_of_eq (h k)) (le_of_lt hε)⟩
  · rw [cls.privacy] at h
    cases h
  · rw [cls.guess] at h
    cases h

theorem Headed.sharesKept {code : Code} {hw : Hw} {u₀ : CSys} {device : Ctx → Bool}
    {within : List (Option CEv) → Prop} : SharesKept code (Decl.ofText text) hw u₀ device within := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => ?_⟩ <;>
  · rw [cls.share] at h
    cases h

theorem Headed.sharesKeptB {E : Execution → Prop} {code : Code} {hw : Hw} {outside device delivers : Ctx → Bool}
    {delivered : Bool} :
    SharesKeptB E code hw outside device (Decl.ofText text).share delivers delivered := by
  refine ⟨fun _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ h => ?_⟩ <;>
  · rw [cls.share] at h
    cases h

end headed

section model

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)

theorem goal_clockPrefixA : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    Gabbro.Core.Ref.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p) h.clock
      (fun sr => ∃ (ctl : Ctx → Ctl) (ua : Nat → Nat) (es : List (Option CEv)) (u : CSys),
        ReachesBy (M.step p h) ⟨sr.1, ctl, ua, []⟩ es u ∧ sr.2 = emitted CEv.emit es) :=
  fun _ _ _ hh _ _ => clockPrefixA hh

theorem goal_clockPrefixB : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    Gabbro.Core.Axiomatic.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p) h.clock (M.execsB p h) :=
  fun _ _ _ hh _ _ => clockPrefixB hh

include ha

theorem goal_deterministic : ∀ p h h', M.accepts p → M.rowsHold p h → M.rowsHold p h' →
    (M.decl p).deterministic = true → h.cpuFaults = false → h'.cpuFaults = false →
    DeterministicRuns (fun h => InEnvelopeB (M.decl p) (M.execsA p h)) (M.decl p).outside h h' ∧
      DeterministicRuns (fun h => InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p).outside h h' := by
  intro p h h' hp _ _ hd
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha hp
  rw [show (M.decl p).deterministic = false from hc.deterministic] at hd
  cases hd

theorem goal_shares : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    SharesKept (M.code p) (M.decl p) h (M.init p) (deviceCtx p) (WithinEnvelope (M.decl p)) ∧
      SharesKeptB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.code p) h (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).share (M.decl p).delivers h.lineDelivered := by
  intro p h hp _ _
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha hp
  exact ⟨hc.sharesKept, hc.sharesKeptB⟩

theorem goal_sharesFree : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleStart s →
    s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    AdmissibleTCtl (M.code p) t0 →
    SharesKept (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ (deviceCtx p) (WithinEnvelope (M.decl p)) ∧
    SharesKeptB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.code p) h
      (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).share (M.decl p).delivers h.lineDelivered ∧
    ((M.decl p).deterministic = true → ∀ h', M.rowsHold p h' → h'.cpuFaults = false →
      DeterministicRuns (fun h => InEnvelopeB (M.decl p) (M.execsAFrom p h s ctl ua)) (M.decl p).outside h h' ∧
      DeterministicRuns (fun h => InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.decl p).outside h h') := by
  intro p h hp _ _ s ctl ua t0 img ua0 _ _ _ _ _
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha hp
  refine ⟨hc.sharesKept, hc.sharesKeptB, fun hd => ?_⟩
  rw [show (M.decl p).deterministic = false from hc.deterministic] at hd
  cases hd

theorem goal_faultsMasked : ∀ p h k pt, M.accepts p → M.rowsHold p h → (M.decl p).faults = some (k, pt) →
    FaultsMasked (M.execsA p h) (M.decl p).outside k pt ∧ FaultsMasked (M.execsB p h) (M.decl p).outside k pt := by
  intro p h k pt hp _ hf
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha hp
  exact absurd (hf.symm.trans hc.faults) (Option.some_ne_none _)

theorem goal_faultsMaskedFree : ∀ p h k pt, M.accepts p → M.rowsHold p h → (M.decl p).faults = some (k, pt) →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleStart s →
    s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    AdmissibleTCtl (M.code p) t0 →
    FaultsMasked (M.execsAFrom p h s ctl ua) (M.decl p).outside k pt ∧
    FaultsMasked (M.execsBFrom p h t0 img ua0) (M.decl p).outside k pt := by
  intro p h k pt hp _ hf
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha hp
  exact absurd (hf.symm.trans hc.faults) (Option.some_ne_none _)

section guarantees

variable (hA : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ {es u},
    ReachesBy (M.step p h) (M.init p) es u → WithinEnvelope (M.decl p) es → M.AGuarantees p h es)
  (hAf : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl → ∀ {es u},
        ReachesBy (M.step p h) ⟨s, ctl, ua, []⟩ es u → WithinEnvelope (M.decl p) es →
        M.AGuaranteesFrom p h s es)
  (hB : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ x, M.execsB p h x →
    WithinEnvelopeB (M.decl p) x → M.BGuarantees p h x)
  (hBf : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ t0 (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 → ∀ x, M.execsBFrom p h t0 img ua0 x →
      WithinEnvelopeB (M.decl p) x → M.BGuaranteesOf p ((M.decl p).recoverFrom img) h x)

include hB hBf

theorem goal_refinesB : ∀ p h, M.accepts p → M.rowsHold p h → ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleTCtl (M.code p) t0 →
    IdealRun.RefinesIdeal (implB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.decl p).outside
      (durableOfText p)) [] :=
  fun p h hp hh => (refinesB_accepted (goal_row7 M ha) (goal_row24 M ha) (goal_row30 M ha) hB hBf p h hp hh).2

include hA hAf

theorem goal_refines : ∀ p h, M.accepts p → M.rowsHold p h → M.RefinesA p h (M.init p) ∧
    IdealRun.RefinesIdeal (implB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p).outside (durableOfText p)) [] ∧
    (∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      M.RefinesA p h ⟨s, ctl, ua, []⟩) := by
  intro p h hp hh
  obtain ⟨h1, h2⟩ := refinesA_accepted (goal_row7 M ha) (goal_row27 M ha) (goal_row30 M ha) hA hAf p h hp hh
  exact ⟨h1, (refinesB_accepted (goal_row7 M ha) (goal_row24 M ha) (goal_row30 M ha) hB hBf p h hp hh).1, h2⟩

end guarantees

end model

end Gabbro.Core.Lang.M0a
