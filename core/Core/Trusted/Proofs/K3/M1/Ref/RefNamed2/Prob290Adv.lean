module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290Inv
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290TextX
public import Core.Trusted.Proofs.Code.ProbRefutable
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The acting adversary for the loop texts (NV:290, kind `2`): at the constant it plays
  the constant, at the jump the jump, each time with the exact successor and label
  `CStep.act` produces, and waits elsewhere. From an invariant state it is valid and
  answers no random question, and after three of its steps the history counts three
  acts of context `0`.
-/

/-- The state after the constant step of the acting adversary. -/
noncomputable def r290SuccConst {M : CodeModel} {t : String} (hw : Hw) (u : CSys) : CSys :=
  ⟨Step.apply (applyOpt u.ref none)
      (.tick 0 (hw.dur (.const 0 7) (u.uarch (hw.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 0 7))) false),
    upd u.ctl 0 ((((u.ctl 0).atJoin (M.code t)).set 0 7
      (((u.ctl 0).atJoin (M.code t)).ctlLab)).next),
    upd u.uarch (hw.timingCell (u.ref.dom 0))
      (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (.const 0 7)
        (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M.code t)).set 0 7
          (((u.ctl 0).atJoin (M.code t)).ctlLab)).next) (.const 0 7))),
    u.timeline ++ [(0, (applyOpt u.ref none).dom 0,
      hw.dur (.const 0 7) (u.uarch (hw.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 0 7)))]⟩

/-- The state after the jump step of the acting adversary. -/
noncomputable def r290SuccJump {M : CodeModel} {t : String} (hw : Hw) (u : CSys) : CSys :=
  ⟨Step.apply (applyOpt u.ref none)
      (.tick 0 (hw.dur (.jump 4) (u.uarch (hw.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump 4))) false),
    upd u.ctl 0 { ((u.ctl 0).atJoin (M.code t)) with pc := 4 },
    upd u.uarch (hw.timingCell (u.ref.dom 0))
      (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (.jump 4)
        (touchOf (u.ctl 0) { ((u.ctl 0).atJoin (M.code t)) with pc := 4 } (.jump 4))),
    u.timeline ++ [(0, (applyOpt u.ref none).dom 0,
      hw.dur (.jump 4) (u.uarch (hw.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump 4)))]⟩

/-- The label of the constant step of the acting adversary. -/
noncomputable def r290LabConst {M : CodeModel} {t : String} (hw : Hw) (u : CSys) : Option CEv :=
  some (.act 0 none false
    (hw.dur (.const 0 7) (u.uarch (hw.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 0 7)))
    (hw.timingCell (u.ref.dom 0))
    (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (.const 0 7)
      (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M.code t)).set 0 7
        (((u.ctl 0).atJoin (M.code t)).ctlLab)).next) (.const 0 7))) false)

/-- The label of the jump step of the acting adversary. -/
noncomputable def r290LabJump {M : CodeModel} {t : String} (hw : Hw) (u : CSys) : Option CEv :=
  some (.act 0 none false
    (hw.dur (.jump 4) (u.uarch (hw.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump 4)))
    (hw.timingCell (u.ref.dom 0))
    (hw.touch (u.uarch (hw.timingCell (u.ref.dom 0))) (.jump 4)
      (touchOf (u.ctl 0) { ((u.ctl 0).atJoin (M.code t)) with pc := 4 } (.jump 4))) false)

/-- The acting adversary of the loop texts. -/
noncomputable def actAdv290 {M : CodeModel} {t : String} (hw : Hw) (u0 : CSys) : Adversary :=
  fun h =>
    if ((lastState u0 h).ctl 0).pc = 4 then
      (r290LabConst (M := M) (t := t) hw (lastState u0 h), r290SuccConst (M := M) (t := t) hw (lastState u0 h))
    else if ((lastState u0 h).ctl 0).pc = 5 then
      (r290LabJump (M := M) (t := t) hw (lastState u0 h), r290SuccJump (M := M) (t := t) hw (lastState u0 h))
    else (none, lastState u0 h)

theorem r290SuccConst_pc {M : CodeModel} {t : String} {hw : Hw} {u : CSys} :
    ((r290SuccConst (M := M) (t := t) hw u).ctl 0).pc = (u.ctl 0).pc + 1 := by
  simp only [r290SuccConst, upd, ↓reduceIte, Ctl.next, Ctl.set, Ctl.atJoin]

theorem r290SuccJump_pc {M : CodeModel} {t : String} {hw : Hw} {u : CSys} :
    ((r290SuccJump (M := M) (t := t) hw u).ctl 0).pc = 4 := by
  simp only [r290SuccJump, upd, ↓reduceIte, Ctl.atJoin]

theorem r290SuccConst_started {M : CodeModel} {t : String} {hw : Hw} {u : CSys} {c : Ctx} :
    (r290SuccConst (M := M) (t := t) hw u).ref.started c = u.ref.started c := rfl

theorem r290SuccConst_ended {M : CodeModel} {t : String} {hw : Hw} {u : CSys} {c : Ctx} :
    (r290SuccConst (M := M) (t := t) hw u).ref.ended c = u.ref.ended c := rfl

theorem r290SuccJump_started {M : CodeModel} {t : String} {hw : Hw} {u : CSys} {c : Ctx} :
    (r290SuccJump (M := M) (t := t) hw u).ref.started c = u.ref.started c := rfl

theorem r290SuccJump_ended {M : CodeModel} {t : String} {hw : Hw} {u : CSys} {c : Ctx} :
    (r290SuccJump (M := M) (t := t) hw u).ref.ended c = u.ref.ended c := rfl

theorem inv290r_succConst {M : CodeModel} {t : String} {hw : Hw} {u : CSys}
    (hu : Inv290r u) (hpc : (u.ctl 0).pc = 4) :
    Inv290r (r290SuccConst (M := M) (t := t) hw u) := by
  obtain ⟨hstartedAll, hstarted0, hended, -⟩ := hu
  refine ⟨?_, ?_, ?_, Or.inr ?_⟩
  · intro c hc
    rw [r290SuccConst_started] at hc
    exact hstartedAll c hc
  · rw [r290SuccConst_started]
    exact hstarted0
  · intro c
    rw [r290SuccConst_ended]
    exact hended c
  · rw [r290SuccConst_pc, hpc]

theorem inv290r_succJump {M : CodeModel} {t : String} {hw : Hw} {u : CSys}
    (hu : Inv290r u) :
    Inv290r (r290SuccJump (M := M) (t := t) hw u) := by
  obtain ⟨hstartedAll, hstarted0, hended, -⟩ := hu
  refine ⟨?_, ?_, ?_, Or.inl ?_⟩
  · intro c hc
    rw [r290SuccJump_started] at hc
    exact hstartedAll c hc
  · rw [r290SuccJump_started]
    exact hstarted0
  · intro c
    rw [r290SuccJump_ended]
    exact hended c
  · exact r290SuccJump_pc

/-- The acting adversary never draws a random answer. -/
theorem actAdv290_draw {M : CodeModel} {t : String} {hw : Hw} {u0 : CSys}
    (decl : Decl) (h : List Choice) :
    randomDraw decl ((actAdv290 (M := M) (t := t) hw u0) h).1 = none := by
  by_cases hpc1 : ((lastState u0 h).ctl 0).pc = 4
  · have hc : (actAdv290 (M := M) (t := t) hw u0) h =
        (r290LabConst (M := M) (t := t) hw (lastState u0 h),
          r290SuccConst (M := M) (t := t) hw (lastState u0 h)) := by
      unfold actAdv290
      rw [if_pos hpc1]
    rw [hc]
    rfl
  · by_cases hpc2 : ((lastState u0 h).ctl 0).pc = 5
    · have hc : (actAdv290 (M := M) (t := t) hw u0) h =
          (r290LabJump (M := M) (t := t) hw (lastState u0 h),
            r290SuccJump (M := M) (t := t) hw (lastState u0 h)) := by
        unfold actAdv290
        rw [if_neg hpc1, if_pos hpc2]
      rw [hc]
      rfl
    · have hc : (actAdv290 (M := M) (t := t) hw u0) h = (none, lastState u0 h) := by
        unfold actAdv290
        rw [if_neg hpc1, if_neg hpc2]
      rw [hc]
      rfl

/-- Every history the acting adversary reaches is invariant. -/
theorem inv290r_reached_actAdv {M : CodeModel} {t : String} {hw : Hw} {u0 : CSys} {fresh : Bool}
    (hu0 : Inv290r u0) {h : List Choice}
    (hr : ReachedF fresh (M.decl t) u0 (actAdv290 (M := M) (t := t) hw u0) h) :
    Inv290r (lastState u0 h) := by
  have hsnoc : ∀ (hh : List Choice) (x : Choice), lastState u0 (hh ++ [x]) = x.2 := by
    intro hh x
    simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.map_some, Option.getD_some]
  induction hr with
  | nil => exact hu0
  | @step hh d _ _ ih =>
    have hd : rndF fresh (M.decl t) ((actAdv290 (M := M) (t := t) hw u0) hh).1 = none := by
      cases fresh with
      | false => rfl
      | true => simp only [rndF, actAdv290_draw, Option.map_none]
    simp only [hd, hsnoc]
    have hpc := ih.2.2.2
    unfold actAdv290
    rcases hpc with hpc | hpc
    · rw [if_pos hpc]
      exact inv290r_succConst ih hpc
    · rw [if_neg (by omega : ¬ ((lastState u0 hh).ctl 0).pc = 4), if_pos hpc]
      exact inv290r_succJump ih

/-- The acting adversary is valid on the loop texts. -/
theorem actAdv290_valid {M : CodeModel} {t : String} {hw : Hw} {u0 : CSys} {fresh : Bool}
    (hcode : ∀ pc, (M.code t).instr pc =
      if pc = 4 then some (.const 0 7)
      else if pc = 5 then some (.jump 4) else none)
    (hout : ∀ c, (M.decl t).outside c = false)
    (hu0 : Inv290r u0) :
    (actAdv290 (M := M) (t := t) hw u0).ValidF fresh (M.code t) (M.decl t) hw u0 := by
  intro h d hreach _
  have hInv := inv290r_reached_actAdv hu0 hreach
  obtain ⟨-, hstarted0, hended, hpc⟩ := hInv
  have hwith : withDrawF fresh (M.decl t) (lastState u0 h) ((actAdv290 (M := M) (t := t) hw u0) h) d =
      (actAdv290 (M := M) (t := t) hw u0) h := by
    cases fresh with
    | false => rfl
    | true => simp only [withDrawF, withDraw, actAdv290_draw]
  rw [hwith]
  have hnotfinal : ¬ CodeFinal (M.decl t) (lastState u0 h) := by
    intro hfin
    have hended0 := hfin 0 hstarted0 (hout 0)
    rw [hended 0] at hended0
    cases hended0
  have hchoice : (actAdv290 (M := M) (t := t) hw u0) h =
      if ((lastState u0 h).ctl 0).pc = 4 then
        (r290LabConst (M := M) (t := t) hw (lastState u0 h), r290SuccConst (M := M) (t := t) hw (lastState u0 h))
      else if ((lastState u0 h).ctl 0).pc = 5 then
        (r290LabJump (M := M) (t := t) hw (lastState u0 h), r290SuccJump (M := M) (t := t) hw (lastState u0 h))
      else (none, lastState u0 h) := rfl
  rw [hchoice]
  rcases hpc with hpc | hpc
  · rw [if_pos hpc]
    refine Or.inl (CStep.act hnotfinal (hout 0) hstarted0 (hended 0) ?_ ?_)
    · rw [hpc, hcode]
      simp only [↓reduceIte]
    · exact Exec.const 0 7
  · rw [if_neg (by omega : ¬ ((lastState u0 h).ctl 0).pc = 4), if_pos hpc]
    refine Or.inl (CStep.act hnotfinal (hout 0) hstarted0 (hended 0) ?_ ?_)
    · rw [hpc, hcode]
      simp only [show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
    · exact Exec.jump 4

/-- The acting adversary answers each question at most once: it answers none. -/
theorem actAdv290_once {M : CodeModel} {t : String} {hw : Hw} {u0 : CSys} {fresh : Bool} :
    (actAdv290 (M := M) (t := t) hw u0).OncePerAskF fresh (M.decl t) u0 := by
  intro h c m ws _ hdraw
  rw [actAdv290_draw] at hdraw
  cases hdraw

/-- At the constant or jump, the acting adversary's label is an act of context `0`. -/
theorem actAdv290_label {M : CodeModel} {t : String} {hw : Hw} {u0 : CSys} {h : List Choice}
    (hpc : ((lastState u0 h).ctl 0).pc = 4 ∨ ((lastState u0 h).ctl 0).pc = 5) :
    ∃ v d cell w rd, ((actAdv290 (M := M) (t := t) hw u0) h).1 =
      some (.act 0 none v d cell w rd) := by
  have hchoice : (actAdv290 (M := M) (t := t) hw u0) h =
      if ((lastState u0 h).ctl 0).pc = 4 then
        (r290LabConst (M := M) (t := t) hw (lastState u0 h), r290SuccConst (M := M) (t := t) hw (lastState u0 h))
      else if ((lastState u0 h).ctl 0).pc = 5 then
        (r290LabJump (M := M) (t := t) hw (lastState u0 h), r290SuccJump (M := M) (t := t) hw (lastState u0 h))
      else (none, lastState u0 h) := rfl
  rw [hchoice]
  rcases hpc with hpc | hpc
  · rw [if_pos hpc]
    exact ⟨_, _, _, _, _, rfl⟩
  · rw [if_neg (by omega : ¬ ((lastState u0 h).ctl 0).pc = 4), if_pos hpc]
    exact ⟨_, _, _, _, _, rfl⟩

/-- After three steps of the acting adversary from a start at the constant, three acts counted. -/
theorem actAdv290_exp3 {M : CodeModel} {t : String} {hw : Hw} {u0 : CSys}
    (hpcInit : (u0.ctl 0).pc = 4) :
    expOfF hw.freshRandom (M.decl t) u0 (actAdv290 (M := M) (t := t) hw u0)
      (fun h => ((actsCount 0 (beforeHw h) : Nat) : ℚ)) 3 [] = 3 := by
  have hls1 : ∀ x : Choice, lastState u0 [x] = x.2 := by
    intro x
    simp only [lastState, List.getLast?_singleton, Option.map_some, Option.getD_some]
  have hls2 : ∀ x y : Choice, lastState u0 [x, y] = y.2 := by
    intro x y
    simp only [lastState, List.getLast?_cons_cons, List.getLast?_singleton, Option.map_some, Option.getD_some]
  have hpc0 : ((lastState u0 []).ctl 0).pc = 4 := hpcInit
  have hA0 : (actAdv290 (M := M) (t := t) hw u0) [] =
      (r290LabConst (M := M) (t := t) hw u0, r290SuccConst (M := M) (t := t) hw u0) := by
    unfold actAdv290
    rw [if_pos hpc0]
    rfl
  have hpc1 : ((lastState u0 [(actAdv290 (M := M) (t := t) hw u0) []]).ctl 0).pc = 5 := by
    rw [hls1, hA0]
    simp only [r290SuccConst_pc, hpcInit]
  have hA1 : (actAdv290 (M := M) (t := t) hw u0) [(actAdv290 (M := M) (t := t) hw u0) []] =
      (r290LabJump (M := M) (t := t) hw (r290SuccConst (M := M) (t := t) hw u0), r290SuccJump (M := M) (t := t) hw (r290SuccConst (M := M) (t := t) hw u0)) := by
    have hchoice1 : (actAdv290 (M := M) (t := t) hw u0) [(actAdv290 (M := M) (t := t) hw u0) []] =
        if ((lastState u0 [(actAdv290 (M := M) (t := t) hw u0) []]).ctl 0).pc = 4 then
          (r290LabConst (M := M) (t := t) hw (lastState u0 [(actAdv290 (M := M) (t := t) hw u0) []]),
            r290SuccConst (M := M) (t := t) hw (lastState u0 [(actAdv290 (M := M) (t := t) hw u0) []]))
        else if ((lastState u0 [(actAdv290 (M := M) (t := t) hw u0) []]).ctl 0).pc = 5 then
          (r290LabJump (M := M) (t := t) hw (lastState u0 [(actAdv290 (M := M) (t := t) hw u0) []]),
            r290SuccJump (M := M) (t := t) hw (lastState u0 [(actAdv290 (M := M) (t := t) hw u0) []]))
        else (none, lastState u0 [(actAdv290 (M := M) (t := t) hw u0) []]) := rfl
    rw [hchoice1, if_neg (by omega : ¬ ((lastState u0 [(actAdv290 (M := M) (t := t) hw u0) []]).ctl 0).pc = 4),
      if_pos hpc1, hls1, hA0]
  have hpc2 : ((lastState u0 [(actAdv290 (M := M) (t := t) hw u0) [],
      (actAdv290 (M := M) (t := t) hw u0) [(actAdv290 (M := M) (t := t) hw u0) []]]).ctl 0).pc = 4 := by
    rw [hls2, hA1]
    exact r290SuccJump_pc
  obtain ⟨v1, d1, cell1, w1, rd1, hl1⟩ :=
    actAdv290_label (M := M) (t := t) (hw := hw) (u0 := u0) (h := []) (Or.inl hpcInit)
  obtain ⟨v2, d2, cell2, w2, rd2, hl2⟩ := actAdv290_label (M := M) (t := t) (hw := hw) (u0 := u0)
    (h := [(actAdv290 (M := M) (t := t) hw u0) []]) (Or.inr hpc1)
  obtain ⟨v3, d3, cell3, w3, rd3, hl3⟩ := actAdv290_label (M := M) (t := t) (hw := hw) (u0 := u0)
    (h := [(actAdv290 (M := M) (t := t) hw u0) [],
      (actAdv290 (M := M) (t := t) hw u0) [(actAdv290 (M := M) (t := t) hw u0) []]]) (Or.inl hpc2)
  have hrnd : ∀ hh : List Choice, rndF hw.freshRandom (M.decl t)
      ((actAdv290 (M := M) (t := t) hw u0) hh).1 = none := by
    intro hh
    cases hfr : hw.freshRandom with
    | false => simp only [rndF, hfr]
    | true => simp only [rndF, hfr, actAdv290_draw, Option.map_none]
  unfold expOfF
  simp only [expOfG, hrnd, List.nil_append, List.cons_append, List.nil_append]
  simp only [actsCount, beforeHw, hl1, hl2, hl3, Choice.byHardware, List.filter_cons,
    List.filter_nil, List.takeWhile_cons, List.length_cons, List.length_nil, Bool.not_false,
    ↓reduceIte]
  norm_num

/-- NV:290, kind `2`: a refused well-formed text with an `expected` bound only, breaking
    the probabilistic guarantees over A: the acting adversary takes three acts while
    the bound allows one in expectation. -/
theorem k3m1_nv290_k2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r290x = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) 2 ∧
      h.cpuFaults = false ∧
      ¬ ProbGuarantees (M.code p) (M.decl p) h (M.init p) 0 := by
  obtain ⟨h0, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, -, -, -, -, hholds⟩ := refHwExists
  have hrows : M.rowsHold r290x h0 :=
    rowsHold_r290 (r290x_rowsOf hE) (r290x_os (M := M)) hplat hholds hblindH
  have hends : (M.decl r290x).ends = [] := by
    show (Decl.ofText (printTextOf r290xD r290S)).ends = []
    rw [decl_ends_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have ht : ∀ c, (M.decl r290x).terminates c = false := by
    intro c
    show (Decl.ofText (printTextOf r290xD r290S)).terminates c = false
    rw [decl_terminates_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have hx : (M.decl r290x).expected 0 = some 1 := by
    show (Decl.ofText (printTextOf r290xD r290S)).expected 0 = some 1
    rw [decl_expected_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have hpv : ∀ q, (M.decl r290x).privacy q = none := by
    intro q
    show (Decl.ofText (printTextOf r290xD r290S)).privacy q = none
    rw [decl_privacy_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have hg : ∀ q, (M.decl r290x).guess q = none := by
    intro q
    show (Decl.ofText (printTextOf r290xD r290S)).guess q = none
    rw [decl_guess_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have honly : ProbOnly (M.decl r290x) 2 :=
    ⟨fun _ => hends, fun _ => ht, fun hk => (hk rfl).elim, fun _ => hpv, fun _ => hg⟩
  refine ⟨r290x, h0, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r290x_wellFormed, hrows, honly, hcpuF, ?_⟩
  intro hPG
  obtain ⟨-, hpos⟩ := hPG
  obtain ⟨-, -, hexpB, -, -⟩ := hpos (actAdv290 (M := M) (t := r290x) h0 (M.init r290x))
    (actAdv290_valid (r290x_code hE) r290x_outside (inv290r_init (r290x_entry hE)))
    (fun _ => actAdv290_once)
  have hb := hexpB 0 1 hx 3
  have hpcInit : ((M.init r290x).ctl 0).pc = 4 := by
    show (Ctl.init (M.code r290x) 0).pc = 4
    simp only [Ctl.init, r290x_entry hE]
  rw [actAdv290_exp3 hpcInit] at hb
  norm_num at hb

end Gabbro.Core.Goal.M1.RefNamed
