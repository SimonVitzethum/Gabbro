module

public import Core.Trusted.Proofs.AB.Inv.VisStep
public import Core.Trusted.Proofs.AB.Inv.Queue.QueueOfDrain

/- A step of A keeps `VisInv` and `CovInv`, continued: the step case and the coverage case,
   split out of `VisStep` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem visInv_step {s : State} {evs : List Ev} (r : Step) (hv : VisInv s evs) (hcov : CovInv evs)
    (hpart : ∀ c via ev a d, r = .access c via ev a d → ev.part.Ok ∧
      (ev.kind.writes = true → ev.part.set ev.value (ev.part.get (s.word ev.loc)) = s.word ev.loc))
    (hcell : ∀ c via, (r = .erase c via ∨ r = .persist c via) →
      cellSizeIn evs (toHandle via) = some (capSize s via))
    (hdev : ∀ l, r = .drainDev l → ∃ c via ev, (c, via, ev) ∈ s.devPending ∧ ev.loc = l)
    (hdevw : ∀ c via ev, r = .devWrite c via ev → ev.kind = .write)
    (hdto : ∀ c via ev v, r = .drainDevTo c via ev v → ∃ w, evs[w]? = some (.devWrite (toHandle via) ev) ∧
      ev.kind.writes = true ∧
      ∀ k, w < k → k < evs.length → evs[k]? ≠ some (.drainDev ev.loc) ∧ evs[k]? ≠ some .crash ∧
        (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e' v', evs[k]? ≠ some (.drainDevTo h' e' v') ∨ ¬(h' = toHandle via ∧ e' = ev) ∨
          identAlive (fun j => evs[j]?) ev.loc (toHandle via) ev w (k + 1) = true)
    (hres : ∀ snap : Snap, r ≠ .restore snap)
    (huw : ∀ l v, r ≠ .undWrite l v) :
    VisInv (Step.apply s r) (evs ++ [readStep s evs r]) := by
  have hall : ∀ l (p : Bytes), Shown (Step.apply s r) (Step.apply s r).durRegion (evs ++ [readStep s evs r]) l p :=
    fun l p => by
      rw [apply_durRegion hres]
      exact visInv_point r hv hcov hpart hcell hdev hdto hres huw l
  refine ⟨fun l => (hall l {}).whole.1, fun l => (hall l {}).whole.2, fun b => ?_,
    fun b => ?_, ?_, hall⟩
  · rw [length_snoc, lastKeyAt_last, ← hv.labels b]
    exact labels_step s evs r hres b
  · rw [creator_step s evs r hres b, length_snoc]
    cases hread : readStep s evs r with
    | alloc c b' size _ _ _ _ _ _ _ _ =>
      by_cases hb : b' = b
      · subst hb
        simp only [lastCreationAt, get_snoc_eq, hread, ↓reduceIte]
      · simp only [lastCreationAt, get_snoc_eq, hread, hb, ↓reduceIte]
        rw [lastCreationAt_snoc (Nat.le_refl _), ← hv.creator b]
    | allocFresh c b' size _ _ _ _ _ _ _ _ _ =>
      by_cases hb : b' = b
      · subst hb
        simp only [lastCreationAt, get_snoc_eq, hread, ↓reduceIte]
      · simp only [lastCreationAt, get_snoc_eq, hread, hb, ↓reduceIte]
        rw [lastCreationAt_snoc (Nat.le_refl _), ← hv.creator b]
    | _ =>
      simp only [lastCreationAt, get_snoc_eq, hread]
      rw [lastCreationAt_snoc (Nat.le_refl _), ← hv.creator b]
  · cases r with
    | devWrite c0 via0 ev0 =>
      show (via0, ev0) :: s.devPending.map (fun p => (p.2.1, p.2.2)) =
        queueOf (evs ++ [.devWrite (toHandle via0) ev0])
      rw [hv.queue, queueOf_snoc_devWrite (by simp only [hdevw c0 via0 ev0 rfl, AccessKind.writes]), capOfHandle_toHandle]
    | drainDev l0 =>
      show (s.devPending.filter (fun p => p.2.2.loc ≠ l0)).map (fun p => (p.2.1, p.2.2)) =
        queueOf (evs ++ [.drainDev l0])
      rw [map_filter_eq_filter_map _ _ _ (fun q => !(decide (l0 = q.2.loc))) (by
        intro a
        by_cases h : a.2.2.loc = l0
        · simp only [decide_eq_false (not_not_intro h), decide_eq_true h.symm, Bool.not_true]
        · simp only [decide_eq_true h, decide_eq_false (Ne.symm h), Bool.not_false]),
        hv.queue, queueOf_snoc_drainDev]
    | drainDevTo c1 via1 ev0 v0 =>
      have htoinj : ∀ {a b : Cap}, toHandle a = toHandle b → a = b := by
        intro a b hh
        cases a
        cases b
        cases hh
        rfl
      show (((s.devPending.reverse.eraseP
          (fun p => decide (p.2.1 = via1) && p.2.2.same ev0)).reverse).map
          (fun p => (p.2.1, p.2.2))) = queueOf (evs ++ [.drainDevTo (toHandle via1) ev0 v0])
      rw [queueOf_snoc_drainDevTo, ← hv.queue, ← List.map_reverse, List.eraseP_map,
        List.map_reverse]
      congr 1
      congr 1
      congr 1
      funext p
      simp only [Function.comp_apply]
      have hs : ev0.same p.2.2 = p.2.2.same ev0 := Event.same_comm
      have hdec : (toHandle via1 = toHandle p.2.1) ↔ (p.2.1 = via1) :=
        ⟨fun h => (htoinj h).symm, fun h => congrArg toHandle h.symm⟩
      rw [hs]
      congr 1
      rw [decide_eq_decide]
      exact hdec.symm
    | crash =>
      show ([] : List (Ctx × Cap × Event)).map (fun p => (p.2.1, p.2.2)) =
        queueOf (evs ++ [.crash])
      rw [queueOf_snoc_crashlike (Or.inl rfl)] <;> rfl
    | resetDev d =>
      show ([] : List (Ctx × Cap × Event)).map (fun p => (p.2.1, p.2.2)) =
        queueOf (evs ++ [.resetDev d])
      rw [queueOf_snoc_crashlike (Or.inr ⟨d, rfl⟩)] <;> rfl
    | _ =>
      (first
        | exact absurd rfl (hres _)
        | exact absurd rfl (huw _ _)
        | simp only [Step.apply, State.charge]) <;>
        rw [hv.queue, queueOf_snoc_other (by
          intro h ee heq
          simp only [readStep] at heq
          cases heq) (by
          intro h' e' w hw
          unfold identAlive
          rw [identState_succ]
          have hst : ∀ e0 : Ev, identState (fun j => (evs ++ [e0])[j]?) e'.loc h' e' w
              evs.length = identState (fun j => evs[j]?) e'.loc h' e' w evs.length :=
            fun e0 => identState_congr (fun j hj => get_snoc_lt hj)
          rw [hst]
          unfold identStep
          dsimp only []
          rw [get_snoc_eq]
          simp only [readStep])]

/-- A step of A keeps `CovInv`. -/
theorem covInv_step {s : State} {evs : List Ev} (r : Step) (hcov : CovInv evs)
    (hcell : ∀ c via, (r = .erase c via ∨ r = .persist c via) →
      cellSizeIn evs (toHandle via) = some (capSize s via)) :
    CovInv (evs ++ [readStep s evs r]) := by
  intro u c h hu
  by_cases hul : u < evs.length
  · rw [get_snoc_lt hul] at hu
    cases hs : cellSizeIn evs h with
    | none => have := hcov u c h hu; rw [hs] at this; cases this
    | some n => rw [cellSizeIn_snoc hs]; rfl
  · have hlen : u < evs.length + 1 := by
      rcases hu with hu | hu <;>
        exact (by rw [← length_snoc evs (readStep s evs r)]; exact (List.getElem?_eq_some_iff.mp hu).1)
    have hue : u = evs.length := by omega
    subst hue
    rw [get_snoc_eq] at hu
    cases r with
    | erase c' via =>
      rcases hu with hu | hu <;> cases hu
      rw [cellSizeIn_snoc (hcell _ via (Or.inl rfl))]
      rfl
    | persist c' via =>
      rcases hu with hu | hu <;> cases hu
      rw [cellSizeIn_snoc (hcell _ via (Or.inr rfl))]
      rfl
    | _ => rcases hu with hu | hu <;> cases hu

end Gabbro.Core.AB
