module

public import Core.Trusted.Goal.StatementBase
public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery2
public import Core.Trusted.Proofs.Ref.Satisfiable.All
public import Core.Trusted.Proofs.Runs.SecureAIsolated
public import Core.Trusted.Proofs.Platform.S.Satisfiable.Satisfiable
public import Core.Trusted.Proofs.Platform.S.Contract2
/- Satisfiability of the register-sampling choice (`TChoice.regSample`): it is taken whole by a
   single A `CStep.spec` and in a B thread derivation, each at hardware whose fields of rows
   24–27 hold, at the measure of `Goal.OccurrenceSatisfiable`. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-- The code for the register-sampling occurrence: a load at `0` for context `0`, a constant
    at `1` for any other context (its entry). -/
def regSampleCode : Code where
  instr := fun pc => if pc = 0 then some (.load 0 0 0 .sc 0 8)
    else if pc = 1 then some (.const 0 7) else none
  entry := fun c => if c = 0 then 0 else 1

/-- The register-sampling choice is taken whole by a single `CStep.spec` at hardware whose
    fields of rows 24–27 hold (with buffer sampling selected, as its gate requires). -/
theorem regSampleCOccurs_erfuellbar :
    ∃ (code : Code) (decl : Decl) (hw : Hw) (u t : CSys),
      (∃ c pc n cell w sc ds, CStep code decl hw u (some (.spec c pc n cell w sc ds)) t ∧
        (TChoice.regSample 1 0) ∈ sc ∧ TakenWhole n sc) ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true := by
  have htr := Transient.regSample (code := regSampleCode) (hw := { hwIso with specWindow := 1 })
    (s := aU0.ref.withRegs declIso aU0.ctl) (c := 0) (tl := aU0.wallTimeline)
    (l := { aU0.ctl 0 with pc := (aU0.ctl 0).pc })
    (w := aU0.uarch (({ hwIso with specWindow := 1 } : Hw).timingCell (aU0.ref.dom 0))) (done := []) (fw := [])
    1 0 (by rfl : regSampleCode.instr ({ aU0.ctl 0 with pc := (aU0.ctl 0).pc }).pc =
      some (.load 0 0 0 .sc 0 8)) (Or.inl rfl)
    (rfl : ((aU0.ref.withRegs declIso aU0.ctl).regOf 1 0).1 =
      ((aU0.ref.withRegs declIso aU0.ctl).regOf 1 0).1)
    (rfl : ((aU0.ref.withRegs declIso aU0.ctl).regOf 1 0).2 =
      ((aU0.ref.withRegs declIso aU0.ctl).regOf 1 0).2) Transient.stop
  have hstep := @CStep.spec regSampleCode declIso { hwIso with specWindow := 1 } aU0 0 (aU0.ctl 0).pc 1
    (aU0.uarch (({ hwIso with specWindow := 1 } : Hw).timingCell (aU0.ref.dom 0))) 1 [TChoice.regSample 1 0]
    (by intro hfin; have hend := hfin 0 rfl rfl; change false = true at hend; cases hend)
    rfl rfl rfl rfl (Nat.le_refl 1) (Or.inl htr)
  exact ⟨regSampleCode, declIso, { hwIso with specWindow := 1 }, aU0, _,
    ⟨⟨0, _, 1, _, _, [TChoice.regSample 1 0], _, hstep, (List.mem_cons_self), ⟨rfl, (by omega), rfl⟩⟩, rfl, rfl, rfl, rfl⟩⟩

/-- The register-sampling choice is taken whole in a B thread derivation: context `1` writes
    register `0` transiently-read by context `0`'s spec step (the Zenbleed shape), at hardware
    whose fields of rows 24–27 hold. -/
theorem regSampleBOccurs_erfuellbar :
    ∃ (code : Code) (hw : Hw) (x : Execution),
      Gabbro.Core.Axiomatic.Thread x code hw 0 (TCtl.init code 0) (Gabbro.Core.AB.evsFrom x 0 0) ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true ∧
      ∃ i, x.event i = some (.spec 0 0 1 (hw.timingCell 0) 0 [TChoice.regSample 1 0] 1) ∧
        TakenWhole 1 [TChoice.regSample 1 0] := by
  have hspawn : ∀ (s c0 c d' : Nat), ([.tick 1 1 false,
        .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1] :
        List Ev)[s]? ≠ some (Ev.spawn c0 c d') := by
    intro s c0 c d' hs
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s from by omega) with rfl | rfl | rfl | hs3
    · rw [List.getElem?_cons_zero] at hs; exact absurd (Option.some.inj hs) (fun h => by cases h)
    · rw [List.getElem?_cons_succ, List.getElem?_cons_zero] at hs; exact absurd (Option.some.inj hs) (fun h => by cases h)
    · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero] at hs;
      exact absurd (Option.some.inj hs) (fun h => by cases h)
    · rw [List.getElem?_eq_none (by exact hs3)] at hs
      cases hs
  refine ⟨regSampleCode, { hwIso with specWindow := 1 },
    Execution.ofList [.tick 1 1 false,
      .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
        ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
          (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
            ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
      .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
      (fun _ => 0) none, ?_, rfl, rfl, rfl, rfl, 2, rfl, ⟨rfl, by omega, rfl⟩⟩
  have hdomAt : ∀ (c i : Nat), c ≤ 1 → i ≤ 2 →
      (Execution.ofList [.tick 1 1 false,
        .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
        (fun _ => 0) none).DomainAt c i 0 := by
    intro c i _ _
    refine Or.inr ⟨?_, Or.inr ⟨fun s c0 d' hs => ?_, rfl⟩⟩
    · intro s d' shp hpo hev
      obtain ⟨hslt, a, b, ha, hb, -, -, -⟩ := hpo
      rcases (show s = 0 ∨ s = 1 from by omega) with rfl | rfl
      · have ha' : ([.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1] :
            List Ev)[0]? = some a := ha
        have hev' : ([.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1] :
            List Ev)[0]? = some (.switchDomain c d' shp) := hev
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha' hev'
        cases hev'
      · have ha' : ([.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1] :
            List Ev)[1]? = some a := ha
        have hev' : ([.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1] :
            List Ev)[1]? = some (.switchDomain c d' shp) := hev
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha' hev'
        cases hev'
    · exact absurd hs (hspawn s c0 c d')
  have hfold : CtrlFold (Execution.ofList [.tick 1 1 false,
        .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
        (fun _ => 0) none)
      regSampleCode { hwIso with specWindow := 1 } 1 (TCtl.init regSampleCode 1)
      [(0, .tick 1 1 false),
        (1, .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))))]
      { (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
          ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next with
        owed := none } := by
    refine CtrlFold.silent (w := 0) rfl rfl (Silent.const 0 7) (hdomAt 1 0 le_rfl (by omega)) ?_
    refine CtrlFold.cons (CtrlStep.tickOwed (p := ⟨.const 0 7, (TCtl.init regSampleCode 1).view (Execution.ofList [] (fun _ => 0) none) 0 (.const 0 7),
      (TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
        (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
          ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7),
      ({ hwIso with specWindow := 1 } : Hw).timingCell 0, 0, false⟩) rfl rfl) ?_
    exact CtrlFold.cons (CtrlStep.touchOwed (p := ⟨.const 0 7, (TCtl.init regSampleCode 1).view (Execution.ofList [] (fun _ => 0) none) 0 (.const 0 7),
      (TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
        (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
          ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7),
      ({ hwIso with specWindow := 1 } : Hw).timingCell 0, 0, true⟩) rfl rfl) CtrlFold.nil
  have hevFrom : Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
        .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
        (fun _ => 0) none) 0 0 =
      [(2, .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1)] := by
    have hnm0 : ∀ e, (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none).event 0 = some e → ¬ Gabbro.Core.AB.Mine 0 e := by
      intro e hev hmine
      have hee : e = .tick 1 1 false := by
        have h0 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
            (fun _ => 0) none).event 0 = some (.tick 1 1 false) := rfl
        exact Option.some.inj (hev.symm.trans h0)
      subst hee
      rcases hmine with ⟨h1, -⟩ | h1
      · cases h1
      · cases h1
    have hnm1 : ∀ e, (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none).event 1 = some e → ¬ Gabbro.Core.AB.Mine 0 e := by
      intro e hev hmine
      have hee : e = .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))) := by
        have h1 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
            (fun _ => 0) none).event 1 = some (.touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7)))) := rfl
        exact Option.some.inj (hev.symm.trans h1)
      subst hee
      rcases hmine with ⟨h1, -⟩ | h1
      · cases h1
      · cases h1
    calc Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none) 0 0
        = Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none) 0 1 := Gabbro.Core.AB.evsFrom_other hnm0
      _ = Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none) 0 2 := Gabbro.Core.AB.evsFrom_other hnm1
      _ = (2, .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1) :: Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none) 0 3 :=
          Gabbro.Core.AB.evsFrom_mine (by show (2 : Nat) < 3; omega) rfl rfl rfl
      _ = [(2, .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1)] := by rw [Gabbro.Core.AB.evsFrom_ge (by show (3 : Nat) ≤ 3; omega)]
  rw [hevFrom]
  refine Gabbro.Core.Axiomatic.Thread.spec (w := 0) (ds := 1) (n := 1) (pc := 0) (i := 2) (sc := [TChoice.regSample 1 0]) 0 rfl (hdomAt 0 2 (by omega) le_rfl) rfl (Nat.le_refl 1) (Or.inl ?_) (Gabbro.Core.Axiomatic.Thread.done _)
  refine TransientB.regSample (r := 0) (k := 0) (off := 0) (order := .sc) (ty := 0) (width := 8) (v := 7) (lb := 0) 1 0 ?_ ?_ ⟨TCtl.init regSampleCode 1, _, _, Or.inr rfl, hfold,
    fun _ h => (by cases h), rfl, rfl, ?_, ?_⟩
    TransientB.done
  · rfl
  · exact Or.inl rfl
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by omega, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rw [List.mem_singleton.mp hp]
      exact ⟨by omega, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · intro j e' he' hcond hj
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · have hee : e' = .tick 1 1 false := by
        have h0 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
            (fun _ => 0) none).event 0 = some (.tick 1 1 false) := rfl
        rw [h0] at he'
        exact (Option.some.inj he').symm
      subst hee
      exact List.mem_cons_self
    · have hee : e' = .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))) := by
        have h1 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
            (fun _ => 0) none).event 1 = some (.touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf (Execution.ofList [] (fun _ => 0) none) 0
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7)))) := rfl
        rw [h1] at he'
        exact (Option.some.inj he').symm
      subst hee
      exact List.mem_cons_of_mem _ List.mem_cons_self

end Gabbro.Core.Goal
