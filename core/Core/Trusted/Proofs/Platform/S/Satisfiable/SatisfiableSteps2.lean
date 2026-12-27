module

public import Core.Trusted.Platform.S.Contract
public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Platform.S.Machine
public import Core.Trusted.Platform.S.System
public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps
import Mathlib.Tactic.IntervalCases

/- Order-bound refuters on S (row 29 glitch-then-load, row 30 warm restart), split out of
   `SatisfiableSteps` for its size guard. -/

@[expose] public section

namespace Gabbro.Core.S

/-- A glitch, then the load of the first word with no allocation anywhere in the trace. -/
def glitchLoadTrace : STrace :=
  [(witState 0, .glitch 0 .rax 1), (witState 1, .exec 0 1)]

/-- Without row 29 a glitch can set the base register, and the following load is not memory-safe:
    the access clause of `MemSafe` requires an allocation covering it, and the trace allocates
    nothing (`op` is `none` at every index: a glitch and an unannotated load). -/
theorem not_memSafe_glitchLoad : ¬ MemSafe glitchLoadTrace witImg := by
  intro hM
  have hacc : glitchLoadTrace.access witImg 1 = some ⟨0, word (2 ^ 32), false, 0, false, false⟩ := rfl
  obtain ⟨c, base, size, label, halloc, -⟩ := (hM.2.2.2.2.2.2.1 1 _ hacc).resolve_right fun h =>
    h.elim (fun h => by cases h.1) fun h => by cases h.1
  obtain ⟨k, p, ly, hop⟩ := halloc
  have hopnone : ∀ c, glitchLoadTrace.op witImg c = none := by
    intro c
    by_cases hc : c < 2
    · interval_cases c <;> rfl
    · have hnone : glitchLoadTrace[c]? = none :=
        List.getElem?_eq_none (by simp only [glitchLoadTrace, List.length_cons, List.length_nil]; omega)
      simp only [STrace.op, hnone]
  rw [hopnone c] at hop
  cases hop

/-- Order-bound form of `not_memSafe_glitchLoad`: the load breaking `MemSafe` is after the glitch. -/
theorem glitchLoad_refuter :
    ∃ i j st a, glitchLoadTrace[i]? = some (st, .glitch 0 .rax 1) ∧ i < j ∧
      glitchLoadTrace.access witImg j = some a ∧ ¬ MemSafe glitchLoadTrace witImg :=
  ⟨0, 1, _, ⟨0, word (2 ^ 32), false, 0, false, false⟩, rfl, by omega, rfl,
    not_memSafe_glitchLoad⟩

/-- No run on hardware with `noPartialReset` contains a warm restart in its environment
    sequence: the `crashWarm` step's premise excludes it. -/
theorem crashWarm_not_mem_envSeq {img : SImage} {os : Os} {hw : SHw} {tr : STrace}
    (h : hw.noPartialReset = true) (hr : Runs img os hw tr) :
    SEv.crashWarm ∉ envSeq tr := by
  obtain ⟨⟨s0, hrun⟩, -⟩ := hr
  have aux : ∀ {s : SState} {tr : STrace} {s' : SState}, SRun img os hw s tr s' →
      SEv.crashWarm ∉ envSeq tr := by
    intro s tr s' hrun
    induction hrun with
    | nil =>
      intro hmem
      simp only [envSeq, List.filterMap_nil, List.not_mem_nil] at hmem
    | cons hstep _ ih =>
      rename_i s0 s1 s2 e rest
      intro hmem
      have hmem2 := List.mem_filterMap.mp hmem
      obtain ⟨a, ha, hfa⟩ := hmem2
      rcases List.mem_cons.mp ha with rfl | hrest2
      · by_cases he : s2 = SEv.crashWarm
        · subst he
          cases hstep with
          | crashWarm hprem => exact absurd hprem.2 (by rw [h]; decide)
        · cases s2 <;> first
            | exact he rfl
            | (dsimp only at hfa;
                simp only [Option.some.injEq, reduceCtorEq] at hfa)
      · exact ih (List.mem_filterMap.mpr ⟨a, hrest2, hfa⟩)
  exact aux hrun

/-- Without row 30 a warm restart occurs and the run is not portable: `envSeq` contains the
    warm restart, which no run on hardware with `noPartialReset` (equal in the eight fields
    `Portable` quantifies over) can produce. -/
theorem not_portable_warm :
    ∃ (img : SImage) (os : Os) (hw : SHw) (tr : STrace),
      hw.noPartialReset = false ∧ Runs img os hw tr ∧
      (∃ (i : Nat) (st : SState), tr[i]? = some (st, SEv.crashWarm)) ∧ ¬ Portable img os hw := by
  have hok : OutsideKeeps [(SState.start genericOs, SEv.crashWarm)] witImg
      { shwZero with crashes := true } { shwZero with crashes := true }.confined := by
    constructor
    · intro i s party a v hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi
        exact False.elim hi.2
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hi
    · intro i s party a hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi
        exact False.elim hi.2
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hi
  have hruns : Runs witImg genericOs { shwZero with crashes := true }
      [(SState.start genericOs, SEv.crashWarm)] :=
    ⟨⟨_, SRun.cons (SStep.crashWarm ⟨Or.inl rfl, rfl⟩) (SRun.nil _)⟩, hok⟩
  refine ⟨witImg, genericOs, { shwZero with crashes := true },
    [(SState.start genericOs, SEv.crashWarm)], rfl, hruns, ⟨0, SState.start genericOs, rfl⟩, ?_⟩
  intro hP
  obtain ⟨tr', hruns', henv, -⟩ := hP { shwZero with crashes := true, noPartialReset := true }
    [(SState.start genericOs, SEv.crashWarm)] rfl rfl rfl rfl rfl rfl rfl rfl
    ⟨hruns, fun k _ _ => Nat.zero_le k⟩
  have hmem : SEv.crashWarm ∈ envSeq tr' := by
    have henv1 : envSeq [(SState.start genericOs, SEv.crashWarm)] = [SEv.crashWarm] := rfl
    rw [henv, henv1]
    exact List.mem_cons_self
  exact crashWarm_not_mem_envSeq rfl hruns' hmem

/-- Under row 11 no write-back is torn. -/
theorem SStep.not_torn {code : Nat → Option SInstr} {os : Os} {hw : SHw} {s s' : SState} {e : SEv}
    (hp : hw.persistAtomic8 = true) (h : SStep code os hw s e s') :
    (∀ w mask, e ≠ .evictTorn w mask) ∧ ∀ k a mask, e ≠ .flushTorn k a mask := by
  constructor
  · rintro w mask rfl
    cases h with
    | evictTorn h1 => rw [hp] at h1; cases h1
  · rintro k a mask rfl
    cases h with
    | flushTorn h1 _ => rw [hp] at h1; cases h1

/-- Without row 11 a crash finds a word no program stored: from durable zeros under two stored bytes one eviction
    leaves the first byte new and the second one old. -/
theorem torn_word_durable {code : Nat → Option SInstr} {os : Os} {hw : SHw} {s : SState}
    (hp : hw.persistAtomic8 = false) (ho : os.persistent 0 = true) (h0 : s.mem 0 = 1)
    (d1 : s.durable 1 = 0) :
    ∃ s', SStep code os hw s (.evictTorn 0 1) s' ∧ s'.mem = s.mem ∧ s'.durable 0 = 1 ∧ s'.durable 1 = 0 := by
  refine ⟨_, .evictTorn hp, rfl, ?_, ?_⟩
  · exact (if_pos ⟨Nat.le_refl 0, by decide, ho, by decide⟩).trans h0
  · exact (if_neg fun h => absurd h.2.2.2 (by decide)).trans d1

end Gabbro.Core.S
