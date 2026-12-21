module

public import Core.Trusted.Goal.StatementBase
public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery2
public import Core.Trusted.Proofs.Ref.Satisfiable.All
public import Core.Trusted.Proofs.Runs.SecureAIsolated
public import Core.Trusted.Proofs.Platform.S.Satisfiable
public import Core.Trusted.Proofs.Platform.S.Contract2

/- Satisfiability of the premise bundles of the repaired occurrence conjuncts of
   `CodeModel.NonVacuous` (`Goal.StatementNonVacuous`, `Goal.StatementNonVacuous2`), at the
   measure of `aBundle_erfuellbar` and `everyEventOccurs`: the bundles that exclude the kinds
   of rows 24–27 (and glitch/clockRead) are not contradictory — each remaining kind occurs in a
   guarantee-keeping abstract A run (Step, at hardware whose row-24–27 fields hold), a
   consistent abstract B execution (Ev), or a single `CStep`/`SStep` at such hardware (CEv,
   SEv). Not proved here: the conjuncts as stated, which ask for a model's accepted text,
   `rowsHold`/`hwOkS` and the occurrence from the model's start (`Reaches`/`execsB`/`Runs`).
   No concrete `CodeModel` is exhibited here and abstract runs or steps are not in general
   realised from a model's `init` under its code and declarations; lifting these four lemmas
   to the conjunct form verbatim is open work of the concrete model (per kind: a text whose
   elaborated code drives the step by `Reaches` resp. `execsB`, on S a trace by `Runs` from
   `SState.start` under `OsOk`). -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-- Every A step kind except glitch, clockRead and the kinds of rows 24–27 occurs in a run
    keeping every A guarantee, at hardware whose fields of rows 24–27 hold. -/
theorem stepOccurs_erfuellbar (r : Step)
    (_hgl : ∀ c pc g v cap, r ≠ .glitch c pc g v cap) (_hck : ∀ c v, r ≠ .clockRead c v)
    (h0 : ∀ l, r ≠ .undRead l) (h1 : ∀ l v, r ≠ .undWrite l v)
    (h2 : ∀ c pc g v cap npc, r ≠ .undReg c pc g v cap npc)
    (h3 : ∀ l, r ≠ .copyOut l) (h4 : ∀ l, r ≠ .physObs l) (h5 : ∀ snap, r ≠ .restore snap)
    (h6 : ∀ c g v, r ≠ .undRegRead c g v) (h7 : ∀ virt phys size, r ≠ .aliasPage virt phys size)
    (h8 : ∀ c pc nxt, r ≠ .physObsCF c pc nxt) (h9 : ∀ k v, r ≠ .hwFlip k v)
    (h10 : ∀ snap, r ≠ .fork snap) :
    ∃ decl hw dom run, (∃ r' ∈ run, r'.ctorIdx = r.ctorIdx) ∧
      ABundle decl hw (State.empty dom) run ∧ hw.noUndeclaredAccess = true ∧
      hw.residentPrivate = true ∧ hw.noPhysicalObservation = true ∧ hw.noRestore = true :=
  aBundle_erfuellbar r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- Every B event kind except glitch, clockRead and the kinds of rows 24–27 occurs in a
    consistent execution. -/
theorem evOccurs_erfuellbar (e : Ev)
    (_hgl : ∀ c pc r v h, e ≠ .glitch c pc r v h) (_hck : ∀ c v, e ≠ .clockRead c v)
    (_h0 : ∀ l v, e ≠ .undRead l v) (_h1 : ∀ l v, e ≠ .undWrite l v)
    (_h2 : ∀ c pc g v h npc, e ≠ .undSet c pc g v h npc)
    (_h3 : ∀ l v, e ≠ .copyOut l v) (_h4 : ∀ l v, e ≠ .physObs l v) (h5 : e ≠ .restore)
    (_h6 : ∀ c g v, e ≠ .undRegRead c g v) (_h7 : ∀ virt phys size, e ≠ .aliasPage virt phys size)
    (_h8 : ∀ c pc nxt, e ≠ .physObsCF c pc nxt) (_hflip : ∀ k v, e ≠ .hwFlip k v)
    (_hfork : e ≠ .fork) :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Ctx → Bool), Consistent x d budget recover outside true ∧
      ∃ i f, x.event i = some f ∧ f.ctorIdx = e.ctorIdx := by
  exact everyEventOccurs e h5 _hflip _hfork

/-- Every CEv kind except glitch, undSet and restore is taken by a single `CStep` under
    hardware whose fields of rows 24–27 hold. -/
theorem cevOccurs_erfuellbar (e : CEv)
    (hgl : ∀ c pc r v cap, e ≠ .glitch c pc r v cap)
    (hus : ∀ c pc r v cap npc, e ≠ .undSet c pc r v cap npc)
    (hre : ∀ snap, e ≠ .restore snap) (hur : ∀ c r v, e ≠ .undRegRead c r v)
    (hcf : ∀ c pc nxt, e ≠ .physObsCF c pc nxt)
    (hgp : ∀ c pc r v cap npc, e ≠ .glitchPc c pc r v cap npc) :
    ∃ (code : Code) (decl : Decl) (hw : Hw) (u t : CSys) (e' : CEv),
      CStep code decl hw u (some e') t ∧ e'.ctorIdx = e.ctorIdx ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true := by
  cases e with
  | act c r v d cell w rd =>
    exact ⟨aCode, declIso, hwIso, aSU1, aSTake1, _, isoStepSTake1, rfl, rfl, rfl, rfl, rfl⟩
  | env r =>
    exact ⟨aCode, declIso, hwIso, aSU1, aSU2, _, isoStepS2, rfl, rfl, rfl, rfl, rfl⟩
  | spec c pc n cell w sc ds =>
    have hstep := @CStep.spec aCode declIso hwIso aU0 0 (aU0.ctl 0).pc 0
      (aU0.uarch (hwIso.timingCell (aU0.ref.dom 0))) 0 []
      (by intro hfin; have hend := hfin 0 rfl rfl; change false = true at hend; cases hend)
      rfl rfl rfl rfl (Nat.zero_le _) (Or.inl Gabbro.Core.Ref.Transient.stop)
    exact ⟨aCode, declIso, hwIso, aU0, _, _, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | noise cell w =>
    have hstep := @CStep.noise aCode declIso { hwZero with outsideTouches := fun _ => true }
      aU0 cell w (Or.inl rfl)
    exact ⟨aCode, declIso, { hwZero with outsideTouches := fun _ => true }, aU0, _, _, hstep,
      rfl, (by show hwZero.noUndeclaredAccess = true; exact rfl),
      (by show hwZero.residentPrivate = true; exact rfl),
      (by show hwZero.noPhysicalObservation = true; exact rfl),
      (by show hwZero.noRestore = true; exact rfl)⟩
  | glitch c pc r v cap => exact absurd rfl (hgl c pc r v cap)
  | undSet c pc r v cap npc => exact absurd rfl (hus c pc r v cap npc)
  | restore snap => exact absurd rfl (hre snap)
  | undRegRead c r v => exact absurd rfl (hur c r v)
  | physObsCF c pc nxt => exact absurd rfl (hcf c pc nxt)
  | glitchPc c pc r v cap npc => exact absurd rfl (hgp c pc r v cap npc)
  | clockJump c d =>
    exact ⟨aCode, declIso, { hwIso with wall := fun tl => if tl = [] then 1 else 0 },
      codeInit aCode (fun _ => 0), _, _,
      @CStep.clockJump aCode declIso { hwIso with wall := fun tl => if tl = [] then 1 else 0 }
        (codeInit aCode (fun _ => 0)) c d
        (by show (0 : Nat) < 1 + d; omega), rfl,
      (by show hwIso.noUndeclaredAccess = true; exact rfl),
      (by show hwIso.residentPrivate = true; exact rfl),
      (by show hwIso.noPhysicalObservation = true; exact rfl),
      (by show hwIso.noRestore = true; exact rfl)⟩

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
          ((TCtl.init regSampleCode 1).touchOf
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
        ((TCtl.init regSampleCode 1).touchOf
          (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
            ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
      .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
      (fun _ => 0) none, ?_, rfl, rfl, rfl, rfl, 2, rfl, ⟨rfl, by omega, rfl⟩⟩
  have hdomAt : ∀ (c i : Nat), c ≤ 1 → i ≤ 2 →
      (Execution.ofList [.tick 1 1 false,
        .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf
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
              ((TCtl.init regSampleCode 1).touchOf
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1] :
            List Ev)[0]? = some a := ha
        have hev' : ([.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1] :
            List Ev)[0]? = some (.switchDomain c d' shp) := hev
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha' hev'
        cases hev'
      · have ha' : ([.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1] :
            List Ev)[1]? = some a := ha
        have hev' : ([.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1] :
            List Ev)[1]? = some (.switchDomain c d' shp) := hev
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha' hev'
        cases hev'
    · exact absurd hs (hspawn s c0 c d')
  have hfold : CtrlFold (Execution.ofList [.tick 1 1 false,
        .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
        (fun _ => 0) none)
      regSampleCode { hwIso with specWindow := 1 } 1 (TCtl.init regSampleCode 1)
      [(0, .tick 1 1 false),
        (1, .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))))]
      { (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
          ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next with
        owed := none } := by
    refine CtrlFold.silent (w := 0) rfl rfl (Silent.const 0 7) (hdomAt 1 0 le_rfl (by omega)) ?_
    refine CtrlFold.cons (CtrlStep.tickOwed (p := ⟨.const 0 7, (TCtl.init regSampleCode 1).view (.const 0 7),
      (TCtl.init regSampleCode 1).touchOf
        (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
          ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7),
      ({ hwIso with specWindow := 1 } : Hw).timingCell 0, 0, false⟩) rfl rfl rfl) ?_
    exact CtrlFold.cons (CtrlStep.touchOwed (p := ⟨.const 0 7, (TCtl.init regSampleCode 1).view (.const 0 7),
      (TCtl.init regSampleCode 1).touchOf
        (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
          ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7),
      ({ hwIso with specWindow := 1 } : Hw).timingCell 0, 0, true⟩) rfl rfl) CtrlFold.nil
  have hevFrom : Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
        .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
        .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
        (fun _ => 0) none) 0 0 =
      [(2, .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1)] := by
    have hnm0 : ∀ e, (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none).event 0 = some e → ¬ Gabbro.Core.AB.Mine 0 e := by
      intro e hev hmine
      have hee : e = .tick 1 1 false := by
        have h0 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf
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
            ((TCtl.init regSampleCode 1).touchOf
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none).event 1 = some e → ¬ Gabbro.Core.AB.Mine 0 e := by
      intro e hev hmine
      have hee : e = .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))) := by
        have h1 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
            (fun _ => 0) none).event 1 = some (.touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7)))) := rfl
        exact Option.some.inj (hev.symm.trans h1)
      subst hee
      rcases hmine with ⟨h1, -⟩ | h1
      · cases h1
      · cases h1
    calc Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none) 0 0
        = Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none) 0 1 := Gabbro.Core.AB.evsFrom_other hnm0
      _ = Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none) 0 2 := Gabbro.Core.AB.evsFrom_other hnm1
      _ = (2, .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1) :: Gabbro.Core.AB.evsFrom (Execution.ofList [.tick 1 1 false,
          .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
            ((TCtl.init regSampleCode 1).touchOf
              (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
          .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
          (fun _ => 0) none) 0 3 :=
          Gabbro.Core.AB.evsFrom_mine (by decide) rfl rfl rfl
      _ = [(2, .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1)] := by rw [Gabbro.Core.AB.evsFrom_ge (by decide)]
  rw [hevFrom]
  refine Gabbro.Core.Axiomatic.Thread.spec (w := 0) (ds := 1) (n := 1) (pc := 0) (i := 2) (sc := [TChoice.regSample 1 0]) 0 rfl (hdomAt 0 2 (by omega) le_rfl) rfl (Nat.le_refl 1) (Or.inl ?_) (Gabbro.Core.Axiomatic.Thread.done _)
  refine TransientB.regSample (r := 0) (k := 0) (off := 0) (order := .sc) (ty := 0) (width := 8) (v := 7) (lb := 0) 1 0 ?_ ?_ ⟨TCtl.init regSampleCode 1, _, _, Or.inr rfl, hfold, rfl, rfl, ?_, ?_⟩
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
              ((TCtl.init regSampleCode 1).touchOf
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
            (fun _ => 0) none).event 0 = some (.tick 1 1 false) := rfl
        rw [h0] at he'
        exact (Option.some.inj he').symm
      subst hee
      exact List.mem_cons_self
    · have hee : e' = .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
          ((TCtl.init regSampleCode 1).touchOf
            (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
              ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))) := by
        have h1 : (Execution.ofList [.tick 1 1 false,
            .touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7))),
            .spec 0 0 1 (({ hwIso with specWindow := 1 } : Hw).timingCell 0) 0 [TChoice.regSample 1 0] 1]
            (fun _ => 0) none).event 1 = some (.touch 1 0 (({ hwIso with specWindow := 1 } : Hw).touch 0 (.const 0 7)
              ((TCtl.init regSampleCode 1).touchOf
                (((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).put 0 7
                  ((TCtl.init regSampleCode 1).atJoin regSampleCode.joinAt).ctlLab).next (.const 0 7)))) := rfl
        rw [h1] at he'
        exact (Option.some.inj he').symm
      subst hee
      exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Every SEv kind except glitch, trap and the kinds of rows 24–27 is taken by a single
    `SStep` under hardware whose fields of rows 24–27 hold. -/
theorem sevOccurs_erfuellbar (e : SEv)
    (hgl : ∀ k r v, e ≠ .glitch k r v) (htr : ∀ k, e ≠ .trap k)
    (h0 : ∀ party a v, e ≠ .undWrite party a v) (h1 : ∀ party a, e ≠ .undRead party a)
    (h2 : ∀ k r v, e ≠ .undSet k r v) (h3 : ∀ k npc, e ≠ .undRip k npc)
    (h4 : ∀ a v, e ≠ .copyOut a v) (h5 : ∀ a v, e ≠ .physObs a v) (h6 : e ≠ .restore)
    (h7 : ∀ k r v, e ≠ .undRegRead k r v) (h8 : ∀ k v, e ≠ .undFlagsRead k v)
    (h9 : ∀ k v, e ≠ .undFlagsSet k v) (h10 : ∀ virt phys size, e ≠ .aliasPage virt phys size)
    (h11 : ∀ k rip nxt, e ≠ .physObsCF k rip nxt) (h12 : e ≠ .fork)
    (h13 : ∀ k r v npc fl, e ≠ .glitchPc k r v npc fl) :
    ∃ (code : Nat → Option SInstr) (os : Os) (hw : SHw) (s t : SState) (e' : SEv),
      SStep code os hw s e' t ∧ e'.ctorIdx = e.ctorIdx ∧
      hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧
      hw.noPhysicalObservation = true ∧ hw.noRestore = true := by
  cases e with
  | exec k rip =>
    obtain ⟨s, _, s', hs, rfl⟩ := exec_erfuellbar
    exact ⟨_, genericOs, shwZero, s, s', _, hs, rfl, rfl, rfl, rfl, rfl⟩
  | drain k p =>
    have hstep := @SStep.drain (fun _ => none) genericOs shwZero
      { SState.start genericOs with
        threads := fun j => if j = 0 then
          some { Thread.start genericOs.startRegs genericOs.startFlags with buf := [p] } else none }
      0 { Thread.start genericOs.startRegs genericOs.startFlags with buf := [p] } p [] rfl rfl
    exact ⟨fun _ => none, genericOs, shwZero, _, _, _, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | call k n args r ps =>
    obtain ⟨s, s', hs, -, -⟩ := call_offer_erfuellbar
    exact ⟨_, genericOs, shwZero, s, s', _, hs, rfl, rfl, rfl, rfl, rfl⟩
  | flush k a =>
    have hstep := @SStep.flush (fun _ => some (.clflush ⟨.rax, 0⟩)) genericOs shwZero
      (SState.start genericOs) 0 (Thread.start genericOs.startRegs genericOs.startFlags) ⟨.rax, 0⟩
      rfl rfl rfl rfl
      (by simp only [SInstr.encodable, Mem.encodable, decide_eq_true_eq]; omega) List.not_mem_nil
    exact ⟨_, genericOs, shwZero, _, _, _, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | evict w =>
    exact ⟨fun _ => none, genericOs, shwZero, SState.start genericOs, _, _, SStep.evict,
      rfl, rfl, rfl, rfl, rfl⟩
  | crash =>
    exact ⟨fun _ => none, genericOs, { shwZero with crashes := true }, SState.start genericOs, _, _,
      SStep.crash rfl, rfl, (by show shwZero.noUndeclaredAccess = true; exact rfl),
      (by show shwZero.residentPrivate = true; exact rfl),
      (by show shwZero.noPhysicalObservation = true; exact rfl),
      (by show shwZero.noRestore = true; exact rfl)⟩
  | fault a v =>
    exact ⟨fun _ => none, genericOs, { shwZero with faults := true }, SState.start genericOs, _, _,
      @SStep.fault _ genericOs _ _ 0 0 (Or.inl rfl) (by omega), rfl, rfl, rfl, rfl, rfl⟩
  | glitch k r v => exact absurd rfl (hgl k r v)
  | spec k sc obs =>
    obtain ⟨s, s', obs', hs, -, -⟩ := transient_movRI_erfuellbar
    exact ⟨_, genericOs, shwZero, s, s', _, hs, rfl, rfl, rfl, rfl, rfl⟩
  | outside party a v =>
    obtain ⟨s, s', hs, -⟩ := outside_blocked_erfuellbar
    exact ⟨_, genericOs, shwZero, s, s', _, hs, rfl, rfl, rfl, rfl, rfl⟩
  | outsideRead party a =>
    exact ⟨fun _ => none, genericOs, shwZero, SState.start genericOs, _, _, SStep.outsideRead,
      rfl, rfl, rfl, rfl, rfl⟩
  | sampled src v =>
    refine ⟨fun _ => none, genericOs, { shwZero with sampling := true }, SState.start genericOs,
      _, _, @SStep.sampled _ genericOs _ _ .zero 0 ?_ ?_ (by omega) rfl,
      rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · constructor
      · intro j r h; cases h
      · intro j h; cases h
  | trap k => exact absurd rfl (htr k)
  | flushDone k a =>
    have hstep := @SStep.flushDone (fun _ => none) genericOs shwZero
      { SState.start genericOs with flushing := [(k, a)] } k a (List.Mem.head _)
    exact ⟨_, genericOs, shwZero, _, _, _, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | wait k =>
    obtain ⟨s, _, s', hs, rfl⟩ := wait_erfuellbar
    exact ⟨_, genericOs, shwZero, s, s', _, hs, rfl, rfl, rfl, rfl, rfl⟩
  | offer k n =>
    obtain ⟨s, s', hs, -⟩ := offer_erfuellbar
    exact ⟨_, genericOs, shwZero, s, s', _, hs, rfl, rfl, rfl, rfl, rfl⟩
  | stopNow j k =>
    have hstep := @SStep.stopNow (fun _ => none) genericOs shwZero
      { SState.start genericOs with stopping := [(0, 1)] } 1 0
      (Thread.start genericOs.startRegs genericOs.startFlags) rfl rfl (List.Mem.head _) (by decide)
    exact ⟨_, genericOs, shwZero, _, _, _, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | undWrite party a v => exact absurd rfl (h0 party a v)
  | undRead party a => exact absurd rfl (h1 party a)
  | undSet k r v => exact absurd rfl (h2 k r v)
  | undRip k npc => exact absurd rfl (h3 k npc)
  | copyOut a v => exact absurd rfl (h4 a v)
  | physObs a v => exact absurd rfl (h5 a v)
  | restore => exact absurd rfl h6
  | clockJump v =>
    exact ⟨fun _ => none, genericOs, shwZero, SState.start genericOs, _, _,
      SStep.clockJump (by exact rfl), rfl, rfl, rfl, rfl, rfl⟩
  | resetDev k =>
    exact ⟨fun _ => none, genericOs, shwZero,
      { SState.start genericOs with threads := fun j => some (Thread.start genericOs.startRegs genericOs.startFlags) },
      _, _, SStep.resetDev (by exact rfl) rfl, rfl, rfl, rfl, rfl, rfl⟩
  | crashWarm =>
    exact ⟨fun _ => none, genericOs, { shwZero with crashes := true }, SState.start genericOs, _, _,
      SStep.crashWarm ⟨Or.inl rfl, rfl⟩, rfl, (by show shwZero.noUndeclaredAccess = true; exact rfl),
      (by show shwZero.residentPrivate = true; exact rfl),
      (by show shwZero.noPhysicalObservation = true; exact rfl),
      (by show shwZero.noRestore = true; exact rfl)⟩
  | evictTorn w mask =>
    exact ⟨fun _ => none, genericOs, shwZero, SState.start genericOs, _, _, SStep.evictTorn rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  | flushTorn k a mask =>
    have hstep := @SStep.flushTorn (fun _ => none) genericOs shwZero
      { SState.start genericOs with flushing := [(k, a)] } k a mask rfl (List.Mem.head _)
    exact ⟨_, genericOs, shwZero, _, _, _, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | giveWin src dst base size w =>
    exact ⟨fun _ => none, genericOs, shwZero, SState.start genericOs, _, _, SStep.giveWin,
      rfl, rfl, rfl, rfl, rfl⟩
  | undRegRead k r v => exact absurd rfl (h7 k r v)
  | undFlagsRead k v => exact absurd rfl (h8 k v)
  | undFlagsSet k v => exact absurd rfl (h9 k v)
  | aliasPage virt phys size => exact absurd rfl (h10 virt phys size)
  | physObsCF k rip nxt => exact absurd rfl (h11 k rip nxt)
  | intr k =>
    obtain ⟨s, s', hs, -, -⟩ := intr_erfuellbar
    exact ⟨_, genericOs, shwZero, s, s', _, hs, rfl, rfl, rfl, rfl, rfl⟩
  | hwFlip k v =>
    exact ⟨fun _ => none, genericOs, shwZero, SState.start genericOs, _, _, SStep.hwFlip rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  | fork => exact absurd rfl h12
  | glitchPc k r v npc fl => exact absurd rfl (h13 k r v npc fl)

/-- One program write access by context `0`, nothing else. -/
def scWriteEx : Execution where
  size := 1
  event := fun i => match i with
    | 0 => some (.access ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 } none 0)
    | _ + 1 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

/-- The SC witness bundle is not satisfied by the empty execution alone: an execution with one
    program write access (context `0`, no outside party) has `NoOutsideWrites` at `outside = false`
    and carries the write. -/
theorem scOnlyWrite_erfuellbar : ∃ (x : Execution) (outside : Ctx → Bool),
    x.NoOutsideWrites outside ∧
    ∃ i h e a d, x.event i = some (.access h e a d) ∧ e.kind.writes = true ∧
      outside e.ctx = false := by
  refine ⟨scWriteEx, fun _ => false, ?_, 0, _, _, _, _, rfl, rfl, rfl⟩
  intro i h e a d _ _
  rfl

end Gabbro.Core.Goal
