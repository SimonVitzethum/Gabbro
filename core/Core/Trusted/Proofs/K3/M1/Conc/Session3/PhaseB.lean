module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.InvSuccB
public import Core.Trusted.Proofs.K3.PG.PhaseB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The remaining length to the next send of the session body over machine B
  (assignment K3-W5b r2, task 2; the `PhaseF1B` pattern of W1e): `sessRemB` of a
  control is the number of its own ask, tick, touch and send events still owed
  before the next send (at the ask owing nothing it owes the ask, both pairs of
  tick and touch and the send; owing the send unticked nine, ticked eight). A
  tick or a touch of context `0` decreases it by one, the silent steps keep or
  decrease it, and transient runs, answers and crashes do not increase it. So a
  thread with no send and no crash in it has at most `sessRemB - 1` tick or
  touch events of context `0`.
  -/

/-- The remaining number of the context's own events before the next send, by
    the owed instruction and, when nothing is owed, the program counter. -/
def sessRemB (t : TCtl) : Nat :=
  match t.owed with
  | none =>
    if t.pc = 4 then 1
    else if t.pc = 3 then 3
    else if t.pc = 2 then 5
    else if t.pc = 5 then 7
    else 8
  | some pd =>
    match pd.ins with
    | .send _ _ _ _ _ _ => if pd.ticked then 8 else 9
    | .msgPayload _ _ => if pd.ticked then 2 else 3
    | .take _ _ => if pd.ticked then 4 else 5
    | _ => if pd.ticked then 6 else 7

/-- An invariant control owes between one and nine of its own events before the
    next send. -/
theorem sessRemB_bounds {t : TCtl} (ht : SessBInv t) :
    1 ≤ sessRemB t ∧ sessRemB t ≤ 9 := by
  obtain ⟨-, -, -, -, -, -, -, howed⟩ := ht
  rcases howed with ⟨h0, hpc | hpc | hpc | hpc | hpc⟩ |
    ⟨pd, h0, hins, htk, hpc⟩ | ⟨pd, h0, hins, htk, hpc⟩ |
    ⟨pd, h0, hins, htk, hpc⟩ | ⟨pd, h0, hins, htk, hpc⟩ |
    ⟨pd, h0, hins, htk, hpc⟩ | ⟨pd, h0, hins, htk, hpc⟩ |
    ⟨pd, h0, hins, htk, hpc⟩ | ⟨pd, h0, hins, htk, hpc⟩ |
    ⟨pd, h0, hins, htk, hpc⟩ | ⟨pd, h0, hins, htk, hpc⟩
  · simp only [sessRemB, h0, hpc, ↓reduceIte]
    omega
  · simp only [sessRemB, h0, hpc, ↓reduceIte]
    omega
  · simp only [sessRemB, h0, hpc, ↓reduceIte]
    omega
  · simp only [sessRemB, h0, hpc, ↓reduceIte]
    omega
  · simp only [sessRemB, h0, hpc, ↓reduceIte]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega
  · simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false,
      ite_true]
    omega

/-- The tick-or-touch filter length of a thread with no send and no crash in it
    is below its remaining length. -/
theorem sess_ttCount_add_one_le {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} (hcpu : hw.cpuFaults = false)
    {x : Execution}
    (hnow : ∀ j msg, x.event j = some (.recv 0 msg) →
      msg.label = 0 ∧ msg.payload < 2 ^ 64) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw 0 t evs →
      SessBInv t → (∀ p ∈ evs, (∀ v, p.2 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧
        p.2 ≠ .crash) →
      ((evs.filter fun p => isTTB p.2).length) + 1 ≤ sessRemB t := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _
    have hpos := (sessRemB_bounds ht).1
    simp only [List.filter_nil, List.length_nil]
    omega
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hnoev
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
      F.instrCases t.pc ins hins
    · rw [rins] at hs
      cases hs
    · subst rins
      have hsucc : SessBInv { t' with owed := some ⟨Instr.take 1 0,
          t.view (Instr.take 1 0), t.touchOf t' (Instr.take 1 0),
          hw.timingCell dm, w, false⟩ } :=
        sessBInv_silent_take ht hpc1 hnow hs
      have hbound := ih hsucc hnoev
      have hrt : sessRemB t = 5 := by
        obtain ⟨-, -, -, -, -, -, -, ⟨h0, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ |
          ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ |
          ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩⟩ := ht
        · simp only [sessRemB, hown, hpc1, ↓reduceIte]
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
      have hrs : sessRemB { t' with owed := some ⟨Instr.take 1 0, t.view (Instr.take 1 0),
          t.touchOf t' (Instr.take 1 0), hw.timingCell dm, w, false⟩ } = 5 := by
        simp only [sessRemB, ↓reduceIte, Bool.false_eq_true, ite_false]
      rw [hrt]
      exact le_trans hbound (le_of_eq hrs)
    · subst rins
      have hsucc : SessBInv { t' with owed := some ⟨Instr.msgPayload 2 1,
          t.view (Instr.msgPayload 2 1), t.touchOf t' (Instr.msgPayload 2 1),
          hw.timingCell dm, w, false⟩ } :=
        sessBInv_silent_msgPayload ht hpc1 hs
      have hbound := ih hsucc hnoev
      have hrt : sessRemB t = 3 := by
        obtain ⟨-, -, -, -, -, -, -, ⟨h0, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ |
          ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ |
          ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩⟩ := ht
        · simp only [sessRemB, hown, hpc1, ↓reduceIte]
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
      have hrs : sessRemB { t' with owed := some ⟨Instr.msgPayload 2 1,
          t.view (Instr.msgPayload 2 1), t.touchOf t' (Instr.msgPayload 2 1),
          hw.timingCell dm, w, false⟩ } = 3 := by
        simp only [sessRemB, ↓reduceIte, Bool.false_eq_true, ite_false]
      rw [hrt]
      exact le_trans hbound (le_of_eq hrs)
    · rw [rins] at hs
      cases hs
    · subst rins
      have hsucc : SessBInv { t' with owed := some ⟨Instr.jump 2,
          t.view (Instr.jump 2), t.touchOf t' (Instr.jump 2),
          hw.timingCell dm, w, false⟩ } :=
        sessBInv_silent_jump ht hs
      have hbound := ih hsucc hnoev
      have hrt : sessRemB t = 7 := by
        obtain ⟨-, -, -, -, -, -, -, ⟨h0, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ |
          ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ |
          ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩⟩ := ht
        · simp only [sessRemB, hown, hpc1, ↓reduceIte]
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
      have hrs : sessRemB { t' with owed := some ⟨Instr.jump 2, t.view (Instr.jump 2),
          t.touchOf t' (Instr.jump 2), hw.timingCell dm, w, false⟩ } = 7 := by
        simp only [sessRemB, ↓reduceIte, Bool.false_eq_true, ite_false]
      rw [hrt]
      exact le_trans hbound (le_of_eq hrs)
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hnoev
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
      F.instrCases t.pc ins hins
    · subst rins
      have hsucc : SessBInv { t' with owed := some ⟨Instr.ask 0,
          t.view (Instr.ask 0), t.touchOf t' (Instr.ask 0),
          hw.timingCell dm, w, false⟩ } :=
        sessBInv_emit_ask ht hpc1 hem
      have hbound := ih hsucc (fun p hp => hnoev p (List.mem_cons_of_mem _ hp))
      have hrt : sessRemB t = 8 := by
        obtain ⟨-, -, -, -, -, -, -, ⟨h0, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ |
          ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ |
          ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩ | ⟨-, h0, -, -, -⟩⟩ := ht
        · simp only [sessRemB, hown, hpc1, ↓reduceIte]
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
        · rw [hown] at h0
          cases h0
      have hrs : sessRemB { t' with owed := some ⟨Instr.ask 0, t.view (Instr.ask 0),
          t.touchOf t' (Instr.ask 0), hw.timingCell dm, w, false⟩ } = 7 := by
        simp only [sessRemB, ↓reduceIte, Bool.false_eq_true, ite_false]
      have hf : isTTB (Ev.ask 0 0) = false := rfl
      have hfilter : (((i, e) :: evs).filter fun p => isTTB p.2).length =
          (evs.filter fun p => isTTB p.2).length := by
        cases hem with
        | ask q =>
          simp only [List.filter_cons, hf, ↓reduceIte, Bool.false_eq_true, ite_false]
      rw [hfilter, hrt]
      have hle : sessRemB { t' with owed := some ⟨Instr.ask 0, t.view (Instr.ask 0),
          t.touchOf t' (Instr.ask 0), hw.timingCell dm, w, false⟩ } ≤ 8 := by
        rw [hrs]
      omega
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · subst rins
      cases hem with
      | send q0 p0 lb ch0 rel auth ai hA =>
        have hai : ai = none := hA
        subst hai
        obtain ⟨hreg, -, hlab, -, hctl, -, -, -⟩ := ht
        have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
          hreg 0 (by omega)
        have hlab0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
        have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        have hctlLab := sessBInv_ctlLab (C := M.code txt) (t := t) hctl
        have hcon := hnoev _ List.mem_cons_self
        exact (hcon.1 ((t.atJoin (M.code txt).joinAt).reg 2) (by
          simp only [hreg0, hlab0, hctlLab, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, joinLabel, Nat.or_zero, Nat.zero_or])).elim
    · rw [rins] at hem
      cases hem
  | @tick t pd i evs hown htk hu hsub ih =>
    intro ht hnoev
    have hbound := ih (sessBInv_tick ht hown htk)
      (fun p hp => hnoev p (List.mem_cons_of_mem _ hp))
    have hf : isTTB (Ev.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) = true := rfl
    have hfilter : (((i, Ev.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) ::
        evs).filter fun p => isTTB p.2).length =
        (evs.filter fun p => isTTB p.2).length + 1 := by
      simp only [List.filter_cons, hf, ↓reduceIte, List.length_cons]
    obtain ⟨-, -, -, -, -, -, -, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 7 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false]
      have hrs : sessRemB { t with owed := some {pd with ticked := true} } = 6 := by
        simp only [sessRemB, hins, ↓reduceIte, Bool.false_eq_true,
          ite_false, ite_true]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 5 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false]
      have hrs : sessRemB { t with owed := some {pd with ticked := true} } = 4 := by
        simp only [sessRemB, hins, ↓reduceIte, Bool.false_eq_true,
          ite_false, ite_true]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 3 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false]
      have hrs : sessRemB { t with owed := some {pd with ticked := true} } = 2 := by
        simp only [sessRemB, hins, ↓reduceIte, Bool.false_eq_true,
          ite_false, ite_true]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 9 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false]
      have hrs : sessRemB { t with owed := some {pd with ticked := true} } = 8 := by
        simp only [sessRemB, hins, ↓reduceIte, Bool.false_eq_true,
          ite_false, ite_true]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 7 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, Bool.false_eq_true, ite_false]
      have hrs : sessRemB { t with owed := some {pd with ticked := true} } = 6 := by
        simp only [sessRemB, hins, ↓reduceIte, Bool.false_eq_true,
          ite_false, ite_true]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hnoev
    have hbound := ih (sessBInv_touch ht hown htk)
      (fun p hp => hnoev p (List.mem_cons_of_mem _ hp))
    have hf : isTTB (Ev.touch 0 pd.cell
        (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) = true := rfl
    have hfilter : (((i, Ev.touch 0 pd.cell
        (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) ::
        evs).filter fun p => isTTB p.2).length =
        (evs.filter fun p => isTTB p.2).length + 1 := by
      simp only [List.filter_cons, hf, ↓reduceIte, List.length_cons]
    obtain ⟨-, -, -, -, -, -, -, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 6 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, reduceCtorEq,
          Bool.false_eq_true, ite_false, ite_true]
      have hrs : sessRemB { t with owed := none } = 5 := by
        simp only [sessRemB, hpc, ↓reduceIte]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 4 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, reduceCtorEq,
          Bool.false_eq_true, ite_false, ite_true]
      have hrs : sessRemB { t with owed := none } = 3 := by
        simp only [sessRemB, hpc, ↓reduceIte]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 2 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, reduceCtorEq,
          Bool.false_eq_true, ite_false, ite_true]
      have hrs : sessRemB { t with owed := none } = 1 := by
        simp only [sessRemB, hpc, ↓reduceIte]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 8 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, reduceCtorEq,
          Bool.false_eq_true, ite_false, ite_true]
      have hrs : sessRemB { t with owed := none } = 7 := by
        simp only [sessRemB, hpc, ↓reduceIte]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : sessRemB t = 6 := by
        simp only [sessRemB, h0, hins, htk, ↓reduceIte, reduceCtorEq,
          Bool.false_eq_true, ite_false, ite_true]
      have hrs : sessRemB { t with owed := none } = 5 := by
        simp only [sessRemB, hpc, ↓reduceIte]
      rw [hfilter, hrt]
      omega
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
    intro ht hnoev
    have hbound := ih ht (fun p hp => hnoev p (List.mem_cons_of_mem _ hp))
    have hf : isTTB (Ev.spec 0 pc n (hw.timingCell dm) w sc ds) = false := rfl
    have hfilter : (((i, Ev.spec 0 pc n (hw.timingCell dm) w sc ds) :: evs).filter
        fun p => isTTB p.2).length = (evs.filter fun p => isTTB p.2).length := by
      simp only [List.filter_cons, hf, ↓reduceIte, Bool.false_eq_true, ite_false]
    rw [hfilter]
    exact hbound
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases t.pc .stop hins <;> cases heq
  | @answer t i m evs hsub ih =>
    intro ht hnoev
    have hbound := ih ht (fun p hp => hnoev p (List.mem_cons_of_mem _ hp))
    have hf : isTTB (Ev.recv 0 m) = false := rfl
    have hfilter : (((i, Ev.recv 0 m) :: evs).filter fun p => isTTB p.2).length =
        (evs.filter fun p => isTTB p.2).length := by
      simp only [List.filter_cons, hf, ↓reduceIte, Bool.false_eq_true, ite_false]
    rw [hfilter]
    exact hbound
  | @crash t i evs hsub ih =>
    intro ht hnoev
    exact (hnoev _ List.mem_cons_self).2 rfl |>.elim
  | @glitch t i r v hh evs hg hown hsub ih =>
    rw [hcpu] at hg
    cases hg

end Gabbro.Core.Goal.M1.Session
