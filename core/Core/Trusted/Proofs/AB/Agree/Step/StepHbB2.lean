module

public import Core.Trusted.Proofs.AB.Agree.Step.StepHbB

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A's happens-before on the steps of a run is part of B's on its reading. -/
theorem stepHb_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (h : StepHb run i j) : Hb (readX dom dR ua run) i j := by
  induction h with
  | po hij ha hb hc haf hbf =>
    exact Hb.po ⟨hij, _, _, ev_of_run (ua := ua) ha, ev_of_run (ua := ua) hb, by rw [ctx_of_run hR ha, ctx_of_run hR hb]; exact hc,
      by rw [readStep_ofHw]; exact haf, by rw [readStep_ofHw]; exact hbf⟩
  | sync hs => exact stepSync_read hR hs
  | trans _ _ ih1 ih2 => exact Hb.trans ih1 ih2
/-- In an execution of a text, the actor of a non-hardware event other than a crash whose context
    no spawn before a later index creates is an outside party: a context of the program other than
    `0` acts only after a spawn of it since the last crash (`ExecutionOf`), so it has no program
    events at all without a spawn. -/
theorem outside_of_no_spawn {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {clearance : Ctx → Nat} {dom0 : Ctx → Nat} {x : Execution}
    (hE : ExecutionOf code hw outside device clearance dom0 x)
    {i j : Nat} {e : Ev} (he : x.event i = some e) (hctx : e.ctx ≠ 0) (hof : e.ofHw = false)
    (hij : i < j) (hno : ¬ ∃ s c₀ d, s < j ∧ x.event s = some (.spawn c₀ e.ctx d)) :
    outside e.ctx = true := by
  cases hb : outside e.ctx with
  | true => rfl
  | false =>
    have hWF := hE.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctxs, _⟩ := hE
    obtain ⟨evs, hEv, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hEv.1 i e he (Or.inl ⟨rfl, hof⟩)
    have hne : e ≠ .crash ∧ e ≠ .crashWarm := by
      constructor
      · intro hcr
        rw [hcr] at hctx
        exact hctx rfl
      · intro hcr
        rw [hcr] at hctx
        exact hctx rfl
    obtain ⟨s, c₀, d, hsp, hhb, -⟩ := (hcInfo.1 hb).2.1 hctx (i, e) hmem hne
    exact (hno ⟨s, c₀, d, Nat.lt_trans (hWF.hbForward s i hhb) hij, hsp⟩).elim
/-- An access of the reading is the reading of an access step with the same address, context, kind and order. -/
theorem run_access_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (he : (readX dom dR ua run).event k = some (.access h e a d)) :
    ∃ c v E a' d', run[k]? = some (.access c v E a' d') ∧ e.loc = E.loc ∧ e.ctx = E.ctx ∧ e.kind = E.kind ∧
      e.order = E.order ∧ e.part = E.part := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | access c v E a' d' =>
    injection hs with hh' he' ha' hd'
    subst he'
    subst hd'
    exact ⟨c, v, E, a', d, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases hs

/-- A device write of the reading is the reading of a device-write step with the same address,
    context, kind, order and generation. -/
theorem run_devWrite_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event}
    (he : (readX dom dR ua run).event k = some (.devWrite h e)) :
    ∃ c v E, run[k]? = some (.devWrite c v E) ∧ toHandle v = h ∧ e.loc = E.loc ∧ e.ctx = E.ctx ∧
      e.kind = E.kind ∧ e.order = E.order := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | devWrite c v E =>
    injection hs with hh' he'
    subst he'
    exact ⟨c, v, e, rfl, hh'.symm, rfl, rfl, rfl, rfl⟩
  | _ => cases hs

/-- A drain of the reading is the reading of a drain step. -/
theorem run_drain_of {dom : Ctx → Domain} {run : Run} {k : Nat} {l : Loc}
    (he : (readX dom dR ua run).event k = some (.drainDev l)) : run[k]? = some (.drainDev l) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | drainDev l' =>
    injection hs with hl'
    subst hl'
    rfl
  | _ => cases hs



end Gabbro.Core.AB
