module

public import Core.Trusted.Goal.StatementBase
public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery2
public import Core.Trusted.Proofs.Ref.Satisfiable.All
public import Core.Trusted.Proofs.Runs.SecureAIsolated
public import Core.Trusted.Proofs.Platform.S.Satisfiable.Satisfiable
public import Core.Trusted.Proofs.Platform.S.Contract2
/- Satisfiability of the stale-division choice (`TChoice.divStale`): it is taken whole by a
   single A `CStep.spec` and in a B thread derivation, each at hardware whose fields of rows
   24–27 hold, at the measure of `Goal.OccurrenceSatisfiable`. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-- The code for the stale-division occurrence: a division at `0` for context `0`, a constant
    at `1` for any other context (its entry). -/
def divStaleCode : Code where
  instr := fun pc => if pc = 0 then some (.arith .div 0 0 0)
    else if pc = 1 then some (.const 0 7) else none
  entry := fun c => if c = 0 then 0 else 1

/-- The hardware of the stale-division occurrence: buffer sampling off and speculation following
    the code, so the `divStale` gate opens only through `divStaleSafe = false`. -/
def divStaleHw : Hw := { hwIso with specWindow := 1, bufferSampling := false, specFollowsCode := true }

/-- The stale-division choice is taken whole by a single `CStep.spec` at hardware whose
    fields of rows 24–27 hold (with buffer sampling off and speculation following the code, as its gate requires through
    the stale-division disjunct). -/
theorem divStaleCOccurs_erfuellbar :
    ∃ (code : Code) (decl : Decl) (hw : Hw) (u t : CSys),
      (∃ c pc n cell w sc ds, CStep code decl hw u (some (.spec c pc n cell w sc ds)) t ∧
        (TChoice.divStale (some 1) 0) ∈ sc ∧ TakenWhole n sc) ∧
      hw.divStaleSafe = false ∧ hw.bufferSampling = false ∧ hw.specFollowsCode = true ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true := by
  have htr := Transient.divStale (code := divStaleCode) (hw := divStaleHw)
    (s := aU0.ref.withRegs declIso aU0.ctl) (c := 0) (tl := aU0.wallTimeline)
    (l := { aU0.ctl 0 with pc := (aU0.ctl 0).pc })
    (w := aU0.uarch ((divStaleHw : Hw).timingCell (aU0.ref.dom 0))) (done := []) (fw := [])
    (some 1) 0 (by rfl : divStaleCode.instr ({ aU0.ctl 0 with pc := (aU0.ctl 0).pc }).pc =
      some (.arith .div 0 0 0)) (Or.inl rfl) (Or.inr (Or.inr rfl))
    rfl rfl Transient.stop
  have hstep := @CStep.spec divStaleCode declIso divStaleHw aU0 0 (aU0.ctl 0).pc 1
    (aU0.uarch ((divStaleHw : Hw).timingCell (aU0.ref.dom 0))) 0 [TChoice.divStale (some 1) 0]
    (by intro hfin; have hend := hfin 0 rfl rfl; change false = true at hend; cases hend)
    rfl rfl rfl rfl (Nat.le_refl 1) (Or.inl htr)
  exact ⟨divStaleCode, declIso, divStaleHw, aU0, _,
    ⟨⟨0, _, 1, _, _, [TChoice.divStale (some 1) 0], _, hstep, (List.mem_cons_self), ⟨rfl, (by omega), rfl⟩⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The stale-division choice is taken whole in a B thread derivation: context `1` writes
    register `0`, whose value context `0`'s transient division forwards stale (the Zen 1 shape),
    at hardware whose fields of rows 24–27 hold. -/
theorem divStaleBOccurs_erfuellbar :
    ∃ (code : Code) (hw : Hw) (x : Execution),
      Gabbro.Core.Axiomatic.Thread x code hw 0 (TCtl.init code 0) (Gabbro.Core.AB.evsFrom x 0 0) ∧
      hw.divStaleSafe = false ∧ hw.bufferSampling = false ∧ hw.specFollowsCode = true ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true ∧
      ∃ i, x.event i = some (.spec 0 0 1 (hw.timingCell 0) 0 [TChoice.divStale (some 1) 0] 0) ∧
        TakenWhole 1 [TChoice.divStale (some 1) 0] := by
  have hspawn : ∀ (s c0 c d' : Nat), ([.tick 1 1 false,
        .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
          ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
              ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0] :
        List Ev)[s]? ≠ some (Ev.spawn c0 c d') := by
    intro s c0 c d' hs
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s from by omega) with rfl | rfl | rfl | hs3
    · rw [List.getElem?_cons_zero] at hs; exact absurd (Option.some.inj hs) (fun h => by cases h)
    · rw [List.getElem?_cons_succ, List.getElem?_cons_zero] at hs; exact absurd (Option.some.inj hs) (fun h => by cases h)
    · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero] at hs;
      exact absurd (Option.some.inj hs) (fun h => by cases h)
    · rw [List.getElem?_eq_none (by exact hs3)] at hs
      cases hs
  refine ⟨divStaleCode, divStaleHw,
    Execution.ofList [.tick 1 1 false,
      .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
        ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
          (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
            ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
      .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
      (fun _ => 0) none, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, 2, rfl, ⟨rfl, by omega, rfl⟩⟩
  have hdomAt : ∀ (c i : Nat), c ≤ 1 → i ≤ 2 →
      (Execution.ofList [.tick 1 1 false,
        .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
          ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
              ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
        (fun _ => 0) none).DomainAt c i 0 := by
    intro c i _ _
    refine Or.inr ⟨?_, Or.inr ⟨fun s c0 d' hs => ?_, rfl⟩⟩
    · intro s d' shp hpo hev
      obtain ⟨hslt, a, b, ha, hb, -, -, -⟩ := hpo
      rcases (show s = 0 ∨ s = 1 from by omega) with rfl | rfl
      · have ha' : ([.tick 1 1 false,
            .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0] :
            List Ev)[0]? = some a := ha
        have hev' : ([.tick 1 1 false,
            .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0] :
            List Ev)[0]? = some (.switchDomain c d' shp) := hev
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha' hev'
        cases hev'
      · have ha' : ([.tick 1 1 false,
            .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0] :
            List Ev)[1]? = some a := ha
        have hev' : ([.tick 1 1 false,
            .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0] :
            List Ev)[1]? = some (.switchDomain c d' shp) := hev
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha' hev'
        cases hev'
    · exact absurd hs (hspawn s c0 c d')
  have hfold : CtrlFold (Execution.ofList [.tick 1 1 false,
        .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
          ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
              ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
        (fun _ => 0) none)
      divStaleCode divStaleHw 1 (TCtl.init divStaleCode 1)
      [(0, .tick 1 1 false),
        (1, .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
          ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
              ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))))]
      { (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
          ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next with
        owed := none } := by
    refine CtrlFold.silent (w := 0) rfl rfl (Silent.const 0 7) (hdomAt 1 0 le_rfl (by omega)) ?_
    refine CtrlFold.cons (CtrlStep.tickOwed (p := ⟨.const 0 7, (TCtl.init divStaleCode 1).view (Execution.ofList [] (fun _ => 0) none) 0 (.const 0 7),
      (TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
        (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
          ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7),
      (divStaleHw : Hw).timingCell 0, 0, false⟩) rfl rfl) ?_
    exact CtrlFold.cons (CtrlStep.touchOwed (p := ⟨.const 0 7, (TCtl.init divStaleCode 1).view (Execution.ofList [] (fun _ => 0) none) 0 (.const 0 7),
      (TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
        (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
          ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7),
      (divStaleHw : Hw).timingCell 0, 0, true⟩) rfl rfl) CtrlFold.nil
  have hevFrom : Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
        .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
          ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
              ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
        (fun _ => 0) none) 0 0 =
      [(2, .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0)] := by
    have hnm0 : ∀ e, (Execution.ofList [.tick 1 1 false,
          .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
            ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
          (fun _ => 0) none).event 0 = some e → ¬ Gabbro.Core.AB.Mine 0 e := by
      intro e hev hmine
      have hee : e = .tick 1 1 false := by
        have h0 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
            (fun _ => 0) none).event 0 = some (.tick 1 1 false) := rfl
        exact Option.some.inj (hev.symm.trans h0)
      subst hee
      rcases hmine with ⟨h1, -⟩ | h1
      · cases h1
      · cases h1
    have hnm1 : ∀ e, (Execution.ofList [.tick 1 1 false,
          .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
            ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
          (fun _ => 0) none).event 1 = some e → ¬ Gabbro.Core.AB.Mine 0 e := by
      intro e hev hmine
      have hee : e = .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
            ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))) := by
        have h1 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
            (fun _ => 0) none).event 1 = some (.touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7)))) := rfl
        exact Option.some.inj (hev.symm.trans h1)
      subst hee
      rcases hmine with ⟨h1, -⟩ | h1
      · cases h1
      · cases h1
    calc Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
            ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
          (fun _ => 0) none) 0 0
        = Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
            ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
          (fun _ => 0) none) 0 1 := Gabbro.Core.AB.evsFrom_other hnm0
      _ = Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
            ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
          (fun _ => 0) none) 0 2 := Gabbro.Core.AB.evsFrom_other hnm1
      _ = (2, .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0) :: Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
            ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
          (fun _ => 0) none) 0 3 :=
          Gabbro.Core.AB.evsFrom_mine (by show (2 : Nat) < 3; omega) rfl rfl rfl
      _ = [(2, .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0)] := by rw [Gabbro.Core.AB.evsFrom_ge (by show (3 : Nat) ≤ 3; omega)]
  rw [hevFrom]
  refine Gabbro.Core.Axiomatic.Thread.spec (w := 0) (ds := 0) (n := 1) (pc := 0) (i := 2) (sc := [TChoice.divStale (some 1) 0]) 0 rfl (hdomAt 0 2 (by omega) le_rfl) rfl (Nat.le_refl 1) (Or.inl ?_) (Gabbro.Core.Axiomatic.Thread.done _)
  refine TransientB.divStale (o := .div) (r := 0) (a := 0) (b := 0) (v := 7) (lb := 0) (some 1) 0 ?_ ?_ ?_
    (Or.inl ⟨1, TCtl.init divStaleCode 1, _, _, rfl, Or.inr rfl, hfold, fun _ h => (by cases h), rfl, ?_, ?_, ?_⟩)
    TransientB.done
  · rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · rfl
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by omega, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rw [List.mem_singleton.mp hp]
      exact ⟨by omega, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · intro j e' he' hcond hj
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · have hee : e' = .tick 1 1 false := by
        have h0 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
            (fun _ => 0) none).event 0 = some (.tick 1 1 false) := rfl
        rw [h0] at he'
        exact (Option.some.inj he').symm
      subst hee
      exact List.mem_cons_self
    · have hee : e' = .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
          ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
              ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))) := by
        have h1 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 ((divStaleHw : Hw).timingCell 0) 0 [TChoice.divStale (some 1) 0] 0]
            (fun _ => 0) none).event 1 = some (.touch 1 0 ((divStaleHw : Hw).touch 0 (.const 0 7)
              ((TCtl.init divStaleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).put 0 7
                  ((TCtl.init divStaleCode 1).atJoin divStaleCode.joinAt).ctlLab).next (.const 0 7)))) := rfl
        rw [h1] at he'
        exact (Option.some.inj he').symm
      subst hee
      exact List.mem_cons_of_mem _ List.mem_cons_self

/-- A one-step transient run whose head step is a `divStale` forwarding the value `7` at the
    top label: its tail stands at the control with register `r` holding `7` at the top join. -/
def divStaleTopPin {code : Code} {hw : Hw} {s : State} {c : Ctx} {tl : List (Ctx × Nat)}
    {l : Ctl} {w w' ds : Nat} {c' : Option Ctx} {rr : Reg} {o : ArithOp} {r a b : Reg}
    (h : Transient code hw s c tl [] [] 1 l w w' ds [.divStale c' rr]) : Prop :=
  ∃ _ : Transient code hw s c tl [(c, hw.dur (.arith o r a b) w (ctlView s l (.arith o r a b)))] [] 0
    (l.set r 7 (joinLabel (1 <<< 64) (joinLabel (joinLabel (l.lab a) (l.lab b)) l.ctlLab))).next
    (hw.touch w (.arith o r a b)
      (touchOf s l (l.set r 7 (joinLabel (1 <<< 64)
        (joinLabel (joinLabel (l.lab a) (l.lab b)) l.ctlLab))).next (.arith o r a b))) w' ds [], True

/-- The B form of `divStaleTopPin`. -/
def divStaleTopPinB {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {i : Nat} {t : TCtl}
    {w w' ds : Nat} {c' : Option Ctx} {rr : Reg} {o : ArithOp} {r a b : Reg}
    (h : TransientB x code hw c i [] [] 1 t w w' ds [.divStale c' rr]) : Prop :=
  ∃ _ : TransientB x code hw c i [(c, hw.dur (.arith o r a b) w (t.view x i (.arith o r a b)))] [] 0
    (t.put r 7 (joinLabel (1 <<< 64) (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab))).next
    (hw.touch w (.arith o r a b)
      (t.touchOf x i (t.put r 7 (joinLabel (1 <<< 64)
        (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab))).next (.arith o r a b))) w' ds [], True

/-- The top-label case of the stale-division choice is taken whole by a single `CStep.spec`:
    the forwarded `7` is no register-file value (context `1`'s register `0` holds `0`), so it is
    the any-value case at the top label. -/
theorem divTopCOccurs_erfuellbar :
    ∃ (code : Code) (decl : Decl) (hw : Hw) (u t : CSys),
      (∃ c pc n cell w sc ds, CStep code decl hw u (some (.spec c pc n cell w sc ds)) t ∧
        (TChoice.divStale none 7) ∈ sc ∧ TakenWhole n sc) ∧
      (∀ c' rr, ((u.ref.withRegs decl u.ctl).regOf c' rr).1 ≠ 7) ∧
      (∃ h : Transient code hw (u.ref.withRegs decl u.ctl) 0 u.wallTimeline [] [] 1
          { u.ctl 0 with pc := (u.ctl 0).pc } (u.uarch (hw.timingCell (u.ref.dom 0))) (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (.arith .div 0 0 0) (touchOf (u.ref.withRegs decl u.ctl) { u.ctl 0 with pc := (u.ctl 0).pc } ({ u.ctl 0 with pc := (u.ctl 0).pc }.set 0 7 (joinLabel (1 <<< 64) (joinLabel (joinLabel ({ u.ctl 0 with pc := (u.ctl 0).pc }.lab 0) ({ u.ctl 0 with pc := (u.ctl 0).pc }.lab 0)) { u.ctl 0 with pc := (u.ctl 0).pc }.ctlLab))).next (.arith .div 0 0 0))) (hw.dur (.arith .div 0 0 0) (u.uarch (hw.timingCell (u.ref.dom 0))) (ctlView (u.ref.withRegs decl u.ctl) { u.ctl 0 with pc := (u.ctl 0).pc } (.arith .div 0 0 0)) + 0) [TChoice.divStale none 7], divStaleTopPin (o := .div) (r := 0) (a := 0) (b := 0) h) ∧
      hw.divStaleSafe = false ∧ hw.bufferSampling = false ∧ hw.specFollowsCode = true ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true := by
  have htr := Transient.divStale (code := divStaleCode) (hw := divStaleHw) (v := 7)
    (s := aU0.ref.withRegs declIso aU0.ctl) (c := 0) (tl := aU0.wallTimeline)
    (l := { aU0.ctl 0 with pc := (aU0.ctl 0).pc })
    (w := aU0.uarch (divStaleHw.timingCell (aU0.ref.dom 0))) (done := []) (fw := [])
    none 7 (by rfl : divStaleCode.instr ({ aU0.ctl 0 with pc := (aU0.ctl 0).pc }).pc =
      some (.arith .div 0 0 0)) (Or.inl rfl) (Or.inr (Or.inr rfl))
    rfl rfl Transient.stop
  have hstep := @CStep.spec divStaleCode declIso divStaleHw aU0 0 (aU0.ctl 0).pc 1
    (aU0.uarch (divStaleHw.timingCell (aU0.ref.dom 0))) 0 [TChoice.divStale none 7]
    (by intro hfin; have hend := hfin 0 rfl rfl; change false = true at hend; cases hend)
    rfl rfl rfl rfl (Nat.le_refl 1) (Or.inl htr)
  exact ⟨divStaleCode, declIso, divStaleHw, aU0, _,
    ⟨⟨0, _, 1, _, _, [TChoice.divStale none 7], _, hstep, (List.mem_cons_self), ⟨rfl, (by omega), rfl⟩⟩,
    (by
      intro c' rr h7
      by_cases hout : declIso.outside c' = false
      · have hreg : ((aU0.ref.withRegs declIso aU0.ctl).regOf c' rr).1 = (aU0.ctl c').reg rr := by
          show (if declIso.outside c' = true then (0, 0)
            else ((aU0.ctl c').reg rr, (aU0.ctl c').lab rr)).1 = (aU0.ctl c').reg rr
          rw [if_neg (fun htrue => by rw [hout] at htrue; cases htrue)]
        rw [hreg] at h7
        by_cases hc0 : c' = 0
        · subst hc0
          have hpre : aPreset rr ≠ 7 := by
            unfold aPreset
            split <;> omega
          exact hpre h7
        · have h0 : (aU0.ctl c').reg rr = 0 := by
            show (if c' = 0 then aCtlF else Ctl.init aCode c').reg rr = 0
            rw [if_neg hc0]
            rfl
          rw [h0] at h7
          cases h7
      · have hout' : declIso.outside c' = true := by
          cases h : declIso.outside c' with
          | false => exact absurd h hout
          | true => rfl
        have h0 : ((aU0.ref.withRegs declIso aU0.ctl).regOf c' rr).1 = 0 := by
          show (if declIso.outside c' = true then (0, 0)
            else ((aU0.ctl c').reg rr, (aU0.ctl c').lab rr)).1 = 0
          rw [if_pos hout']
        rw [h0] at h7
        cases h7),
    ⟨htr, ⟨Transient.stop, trivial⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The top-label case of the stale-division choice is taken whole in a B thread derivation. -/
theorem divTopBOccurs_erfuellbar :
    ∃ (code : Code) (hw : Hw) (x : Execution),
      Gabbro.Core.Axiomatic.Thread x code hw 0 (TCtl.init code 0) (Gabbro.Core.AB.evsFrom x 0 0) ∧
      hw.divStaleSafe = false ∧ hw.bufferSampling = false ∧ hw.specFollowsCode = true ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true ∧
      (∃ h : TransientB x code hw 0 0 [] [] 1 (TCtl.init code 0) (x.uarchAt 0 (hw.timingCell 0)) (hw.touch (x.uarchAt 0 (hw.timingCell 0)) (.arith .div 0 0 0) ((TCtl.init code 0).touchOf x 0 ((TCtl.init code 0).put 0 7 (joinLabel (1 <<< 64) (joinLabel (joinLabel ((TCtl.init code 0).lab 0) ((TCtl.init code 0).lab 0)) (TCtl.init code 0).ctlLab))).next (.arith .div 0 0 0))) (hw.dur (.arith .div 0 0 0) (x.uarchAt 0 (hw.timingCell 0)) ((TCtl.init code 0).view x 0 (.arith .div 0 0 0)) + 0)
          [TChoice.divStale none 7], divStaleTopPinB (o := .div) (r := 0) (a := 0) (b := 0) h) ∧
      ∃ i, x.event i = some (.spec 0 0 1 (hw.timingCell 0) 0 [TChoice.divStale none 7] 0) ∧
        TakenWhole 1 [TChoice.divStale none 7] := by
  refine ⟨divStaleCode, divStaleHw,
    Execution.ofList [.spec 0 0 1 (divStaleHw.timingCell 0) 0 [TChoice.divStale none 7] 0]
      (fun _ => 0) none, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨TransientB.divStale (o := .div) (r := 0) (a := 0) (b := 0) (v := 7) none 7 rfl
      (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, rfl, rfl⟩) TransientB.done,
      ⟨TransientB.done, trivial⟩⟩, 0, rfl, ⟨rfl, by omega, rfl⟩⟩
  have hdomAt : ∀ (c i : Nat), c ≤ 0 → i ≤ 0 →
      (Execution.ofList [.spec 0 0 1 (divStaleHw.timingCell 0) 0 [TChoice.divStale none 7] 0]
        (fun _ => 0) none).DomainAt c i 0 := by
    intro c i _ _
    refine Or.inr ⟨?_, Or.inr ⟨fun s c0 d' hs => ?_, rfl⟩⟩
    · intro s d' shp hpo hev
      exact absurd hpo.1 (by omega)
    · have hspawn : ∀ (s c0 c d' : Nat),
          ([.spec 0 0 1 (divStaleHw.timingCell 0) 0 [TChoice.divStale none 7] 0] : List Ev)[s]?
            ≠ some (Ev.spawn c0 c d') := by
        intro s c0 c d' hs
        rcases (show s = 0 ∨ 1 ≤ s from by omega) with rfl | hs1
        · rw [List.getElem?_cons_zero] at hs
          exact absurd (Option.some.inj hs) (fun h => by cases h)
        · rw [List.getElem?_eq_none (by exact hs1)] at hs
          cases hs
      exact (hspawn s c0 c d' hs).elim
  have hevFrom : Gabbro.Core.AB.evsFrom (Execution.ofList
        [.spec 0 0 1 (divStaleHw.timingCell 0) 0 [TChoice.divStale none 7] 0] (fun _ => 0) none) 0 0 =
      [(0, .spec 0 0 1 (divStaleHw.timingCell 0) 0 [TChoice.divStale none 7] 0)] := by
    calc Gabbro.Core.AB.evsFrom (Execution.ofList
          [.spec 0 0 1 (divStaleHw.timingCell 0) 0 [TChoice.divStale none 7] 0] (fun _ => 0) none) 0 0
        = (0, .spec 0 0 1 (divStaleHw.timingCell 0) 0 [TChoice.divStale none 7] 0) ::
          Gabbro.Core.AB.evsFrom (Execution.ofList
            [.spec 0 0 1 (divStaleHw.timingCell 0) 0 [TChoice.divStale none 7] 0] (fun _ => 0) none) 0 1 :=
          Gabbro.Core.AB.evsFrom_mine (by show (0 : Nat) < 1; omega) rfl rfl rfl
      _ = [(0, .spec 0 0 1 (divStaleHw.timingCell 0) 0 [TChoice.divStale none 7] 0)] := by
          rw [Gabbro.Core.AB.evsFrom_ge (by show (1 : Nat) ≤ 1; omega)]
  rw [hevFrom]
  refine Gabbro.Core.Axiomatic.Thread.spec (w := 0) (ds := 0) (n := 1) (pc := 0) (i := 0)
    (sc := [TChoice.divStale none 7]) 0 rfl (hdomAt 0 0 le_rfl le_rfl) rfl (Nat.le_refl 1) (Or.inl ?_)
    (Gabbro.Core.Axiomatic.Thread.done _)
  refine TransientB.divStale (o := .div) (r := 0) (a := 0) (b := 0) (v := 7) none 7 rfl
    (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, rfl, rfl⟩) TransientB.done

end Gabbro.Core.Goal
