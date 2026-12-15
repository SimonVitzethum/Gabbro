module

public import Core.Trusted.Proofs.K3.M1.Inout4.TransferB
public import Core.Trusted.Proofs.K3.PG.PhaseB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The remaining length to the next send at the ask-once family over B (assignment
  K3-W2b r4): `remInout` of a control is the number of its own ask, tick, touch and
  send events still owed before the next send. A tick, touch or ask of context `0`
  decreases it by one, a silent step keeps it, and transient runs and answers do
  not increase it. So a thread with no send and no crash in it has at most
  `remInout - 1` ask/tick/touch events of context `0`. The `p0` original is
  `Proofs/K3/PG/PhaseB.lean`.
-/

/-- The ask/tick/touch filter predicate of the phase bound. -/
def isTTAsk (e : Ev) : Bool :=
  isTTB e || (match e with | .ask 0 0 => true | _ => false)

/-- The remaining number of the context's own ask, tick, touch and send events
    before the next send, by the owed instruction's address and tick state. -/
def remInout (base : Nat) (t : TCtl) : Nat :=
  match t.owed with
  | none =>
    if t.pc = base then 8
    else if t.pc = base + 1 then 5
    else if t.pc = base + 2 then 3
    else if t.pc = base + 3 then 1
    else 7
  | some p =>
    if t.pc = base + 1 then (if p.ticked then 6 else 7)
    else if t.pc = base + 2 then (if p.ticked then 4 else 5)
    else if t.pc = base + 3 then (if p.ticked then 2 else 3)
    else if t.pc = base + 4 then (if p.ticked then 8 else 9)
    else 7

/-- An invariant control owes between one and nine of its own events before the
    next send. -/
theorem remInout_bounds {base : Nat} {t : TCtl} (ht : InoutBInv base t) :
    1 ≤ remInout base t ∧ remInout base t ≤ 9 := by
  obtain ⟨-, howed, -⟩ := ht
  rcases howed with ⟨h0, hpc⟩ | ⟨p, h0, hcorr⟩
  · rcases hpc with hpc | hpc | hpc | hpc | hpc <;>
      · have hr : remInout base t =
            (if t.pc = base then 8
            else if t.pc = base + 1 then 5
            else if t.pc = base + 2 then 3
            else if t.pc = base + 3 then 1
            else 7) := by simp only [remInout, h0]
        rw [hr, hpc]
        simp only [show ¬ (base + 1 = base) by omega,
          show ¬ (base + 2 = base) by omega, show ¬ (base + 3 = base) by omega,
          show ¬ (base + 4 = base) by omega,
          show ¬ (base = base + 1) by omega, show ¬ (base = base + 2) by omega,
          show ¬ (base = base + 3) by omega, show ¬ (base = base + 4) by omega,
          show ¬ (base + 2 = base + 1) by omega,
          show ¬ (base + 3 = base + 1) by omega,
          show ¬ (base + 4 = base + 1) by omega,
          show ¬ (base + 1 = base + 2) by omega,
          show ¬ (base + 3 = base + 2) by omega,
          show ¬ (base + 4 = base + 2) by omega,
          show ¬ (base + 1 = base + 3) by omega,
          show ¬ (base + 2 = base + 3) by omega,
          show ¬ (base + 4 = base + 3) by omega,
          show ¬ (base + 1 = base + 4) by omega,
          show ¬ (base + 2 = base + 4) by omega,
          show ¬ (base + 3 = base + 4) by omega, ↓reduceIte]
        omega
  · cases htk : p.ticked <;>
      rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ <;>
      · have hr : remInout base t =
            (if t.pc = base + 1 then (if p.ticked then 6 else 7)
            else if t.pc = base + 2 then (if p.ticked then 4 else 5)
            else if t.pc = base + 3 then (if p.ticked then 2 else 3)
            else if t.pc = base + 4 then (if p.ticked then 8 else 9)
            else 7) := by simp only [remInout, h0]
        rw [hr, hpc, htk]
        simp only [show ¬ (base + 1 = base) by omega,
          show ¬ (base + 2 = base) by omega, show ¬ (base + 3 = base) by omega,
          show ¬ (base + 4 = base) by omega,
          show ¬ (base = base + 1) by omega, show ¬ (base = base + 2) by omega,
          show ¬ (base = base + 3) by omega, show ¬ (base = base + 4) by omega,
          show ¬ (base + 2 = base + 1) by omega,
          show ¬ (base + 3 = base + 1) by omega,
          show ¬ (base + 4 = base + 1) by omega,
          show ¬ (base + 1 = base + 2) by omega,
          show ¬ (base + 3 = base + 2) by omega,
          show ¬ (base + 4 = base + 2) by omega,
          show ¬ (base + 1 = base + 3) by omega,
          show ¬ (base + 2 = base + 3) by omega,
          show ¬ (base + 4 = base + 3) by omega,
          show ¬ (base + 1 = base + 4) by omega,
          show ¬ (base + 2 = base + 4) by omega,
          show ¬ (base + 3 = base + 4) by omega, ↓reduceIte,
          Bool.false_eq_true, ite_false, ite_true]
        omega

/-- The tick or touch filter length of a thread with no send and no crash is below
    its remaining length. -/
theorem inout_ttCount_add_one_le {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} (hcpu : hw.cpuFaults = false)
    {x : Execution}
    (hrecv : ∀ i m, x.event i = some (.recv 0 m) → m.label = 0 ∧ m.payload < 2 ^ 64) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw 0 t evs →
      InoutBInv base t →
      (∀ p ∈ evs, ¬ ∃ v, p.2 = .send 0 ⟨0, 0, v⟩ 0 false none) →
      (∀ p ∈ evs, p.2 ≠ .crash) →
      ((evs.filter fun p => isTTAsk p.2).length) + 1 ≤ remInout base t := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _ _
    have hpos := (remInout_bounds ht).1
    simp only [List.filter_nil, List.length_nil]
    omega
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hnosend hnocrash
    have hsucc_ht : InoutBInv base { t' with owed := some ⟨ins, t.view ins,
        t.touchOf t' ins, hw.timingCell dm, w, false⟩ } :=
      bInv_silent_inout F hrecv hown hins hs ht
    have hbound := ih hsucc_ht (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
      (fun p hp => hnocrash p (List.mem_cons_of_mem _ hp))
    obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) :=
      F.instrCases _ _ hins
    · cases hs
    · have hrt : remInout base t = 5 := by
        simp only [remInout, hown, hpc1, show ¬ (base + 1 = base) by omega, ↓reduceIte]
      have hrs : remInout base { t' with owed := some ⟨.take 1 0, t.view (.take 1 0),
          t.touchOf t' (.take 1 0), hw.timingCell dm, w, false⟩ } = 5 := by
        have hpc' : ({ t' with owed := some ⟨.take 1 0, t.view (.take 1 0),
            t.touchOf t' (.take 1 0), hw.timingCell dm, w, false⟩ } : TCtl).pc =
            base + 2 := by
          cases hs with
          | @take _ _ _ _ _ _ _ _ _ =>
            show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 2
            rw [hpc1]
          | @takeNone _ _ _ =>
            show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 2
            rw [hpc1]
        simp only [remInout, hpc', show ¬ (base + 2 = base + 1) by omega,
          show ¬ (base + 2 = base) by omega, Bool.false_eq_true, ↓reduceIte, ite_false]
      rw [hrt]
      exact le_trans hbound (le_of_eq hrs)
    · have hrt : remInout base t = 3 := by
        simp only [remInout, hown, hpc1, show ¬ (base + 2 = base) by omega,
          show ¬ (base + 2 = base + 1) by omega, ↓reduceIte]
      have hrs : remInout base { t' with owed := some ⟨.msgPayload 2 1,
          t.view (.msgPayload 2 1), t.touchOf t' (.msgPayload 2 1), hw.timingCell dm,
          w, false⟩ } = 3 := by
        have hpc' : ({ t' with owed := some ⟨.msgPayload 2 1,
            t.view (.msgPayload 2 1), t.touchOf t' (.msgPayload 2 1), hw.timingCell dm,
            w, false⟩ } : TCtl).pc = base + 3 := by
          cases hs with
          | @msgPayload _ _ =>
            show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 3
            rw [hpc1]
        simp only [remInout, hpc', show ¬ (base + 3 = base + 1) by omega,
          show ¬ (base + 3 = base + 2) by omega, Bool.false_eq_true, ↓reduceIte,
          ite_false]
      rw [hrt]
      exact le_trans hbound (le_of_eq hrs)
    · cases hs
    · have hrt : remInout base t = 7 := by
        simp only [remInout, hown, hpc1, show ¬ (base + 4 = base) by omega,
          show ¬ (base + 4 = base + 1) by omega,
          show ¬ (base + 4 = base + 2) by omega,
          show ¬ (base + 4 = base + 3) by omega, ↓reduceIte]
      have hrs : remInout base { t' with owed := some ⟨.jump (base + 1),
          t.view (.jump (base + 1)), t.touchOf t' (.jump (base + 1)),
          hw.timingCell dm, w, false⟩ } = 7 := by
        have hpc' : ({ t' with owed := some ⟨.jump (base + 1),
            t.view (.jump (base + 1)), t.touchOf t' (.jump (base + 1)),
            hw.timingCell dm, w, false⟩ } : TCtl).pc = base + 1 := by
          cases hs with
          | @jump _ =>
            show base + 1 = base + 1
            rfl
        simp only [remInout, hpc', Bool.false_eq_true, ↓reduceIte, ite_false]
      rw [hrt]
      exact le_trans hbound (le_of_eq hrs)
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hnosend hnocrash
    have hsucc_ht : InoutBInv base { t' with owed := some ⟨ins, t.view ins,
        t.touchOf t' ins, hw.timingCell dm, w, false⟩ } :=
      bInv_emit_inout F hown hins hem ht
    have hbound := ih hsucc_ht (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
      (fun p hp => hnocrash p (List.mem_cons_of_mem _ hp))
    obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) :=
      F.instrCases _ _ hins
    · cases hem with
      | @ask _ =>
        have htA := bInv_atJoin_inout ht (M.code txt).joinAt
        obtain ⟨⟨hregA, -, -, -, -, -, -, -, -, -⟩, -, -⟩ := htA
        have hregA0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
          hregA 0 (fun h => Nat.succ_ne_zero 1 h.symm)
        have hf : isTTAsk (Ev.ask 0 ((t.atJoin (M.code txt).joinAt).reg 0)) = true := by
          rw [hregA0]
          rfl
        have hfilter : (((i, Ev.ask 0 ((t.atJoin (M.code txt).joinAt).reg 0)) ::
            evs).filter fun p => isTTAsk p.2).length =
            (evs.filter fun p => isTTAsk p.2).length + 1 := by
          simp only [List.filter_cons, hf, ↓reduceIte, List.length_cons]
        have hrt : remInout base t = 8 := by
          simp only [remInout, hown, hpc1, ↓reduceIte]
        have hrs : remInout base { (t.atJoin (M.code txt).joinAt).next with
            owed := some ⟨.ask 0, t.view (.ask 0),
              t.touchOf ((t.atJoin (M.code txt).joinAt).next) (.ask 0),
              hw.timingCell dm, w, false⟩ } = 7 := by
          have hpc' : ({ (t.atJoin (M.code txt).joinAt).next with
              owed := some ⟨.ask 0, t.view (.ask 0),
                t.touchOf ((t.atJoin (M.code txt).joinAt).next) (.ask 0),
                hw.timingCell dm, w, false⟩ } : TCtl).pc =
              base + 1 := by
            show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 1
            rw [hpc1]
          simp only [remInout, hpc', Bool.false_eq_true, ↓reduceIte, ite_false]
        rw [hfilter, hrt, hrs] at hbound ⊢
        omega
    · cases hem
    · cases hem
    · cases hem with
      | @send _ _ _ _ _ _ ai hA =>
        have hai : ai = none := hA
        subst hai
        have htA := bInv_atJoin_inout ht (M.code txt).joinAt
        obtain ⟨⟨hregA, -, hlabA, hrelA, -, -, -, hctlA, -, -⟩, -, -⟩ := htA
        have hregA0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
          hregA 0 (fun h => Nat.succ_ne_zero 1 h.symm)
        have hctlLabA : (t.atJoin (M.code txt).joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctlA, List.foldl_nil]
        have hcon := hnosend _ List.mem_cons_self
        refine hcon ⟨(t.atJoin (M.code txt).joinAt).reg 2, ?_⟩
        simp only [hregA0, hlabA 0, hlabA 2, hrelA 2, hctlLabA, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero, Nat.zero_or]
    · cases hem
  | @tick t pd i evs hown htk hu hsub ih =>
    intro ht hnosend hnocrash
    have hbound := ih (bInv_tick_inout ht hown)
      (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
      (fun p hp => hnocrash p (List.mem_cons_of_mem _ hp))
    have hf : isTTAsk (Ev.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) =
        true := rfl
    have hfilter : (((i, Ev.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) ::
        evs).filter fun p => isTTAsk p.2).length =
        (evs.filter fun p => isTTAsk p.2).length + 1 := by
      simp only [List.filter_cons, hf, ↓reduceIte, List.length_cons]
    obtain ⟨-, howed, -⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pd = qd := (Option.some.inj (h0.symm.trans hown)).symm
      subst hpp
      rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
      · have hrt : remInout base t = 7 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 1 = base) by omega,
            ↓reduceIte, Bool.false_eq_true, ite_false]
        have hrs : remInout base { t with owed := some { pd with ticked := true } } =
            6 := by
          simp only [remInout, hpc, ↓reduceIte, ite_true]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
      · have hrt : remInout base t = 5 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 2 = base + 1) by omega,
            ↓reduceIte, Bool.false_eq_true, ite_false]
        have hrs : remInout base { t with owed := some { pd with ticked := true } } =
            4 := by
          simp only [remInout, hpc, show ¬ (base + 2 = base + 1) by omega,
            ↓reduceIte, ite_true]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
      · have hrt : remInout base t = 3 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 3 = base + 1) by omega,
            show ¬ (base + 3 = base + 2) by omega, ↓reduceIte, Bool.false_eq_true,
            ite_false]
        have hrs : remInout base { t with owed := some { pd with ticked := true } } =
            2 := by
          simp only [remInout, hpc, show ¬ (base + 3 = base + 1) by omega,
            show ¬ (base + 3 = base + 2) by omega, ↓reduceIte, Bool.true_eq_true,
            ite_true]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
      · have hrt : remInout base t = 9 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 4 = base + 1) by omega,
            show ¬ (base + 4 = base + 2) by omega,
            show ¬ (base + 4 = base + 3) by omega, ↓reduceIte, Bool.false_eq_true,
            ite_false]
        have hrs : remInout base { t with owed := some { pd with ticked := true } } =
            8 := by
          simp only [remInout, hpc, show ¬ (base + 4 = base + 1) by omega,
            show ¬ (base + 4 = base + 2) by omega,
            show ¬ (base + 4 = base + 3) by omega, ↓reduceIte, Bool.true_eq_true,
            ite_true]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
      · have hrt : remInout base t = 7 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 1 = base) by omega,
            ↓reduceIte, Bool.false_eq_true, ite_false]
        have hrs : remInout base { t with owed := some { pd with ticked := true } } =
            6 := by
          simp only [remInout, hpc, ↓reduceIte, ite_true]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hnosend hnocrash
    have hbound := ih (bInv_touch_inout ht hown)
      (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
      (fun p hp => hnocrash p (List.mem_cons_of_mem _ hp))
    have hf : isTTAsk (Ev.touch 0 pd.cell
        (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) = true := rfl
    have hfilter : (((i, Ev.touch 0 pd.cell
        (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) ::
        evs).filter fun p => isTTAsk p.2).length =
        (evs.filter fun p => isTTAsk p.2).length + 1 := by
      simp only [List.filter_cons, hf, ↓reduceIte, List.length_cons]
    obtain ⟨-, howed, -⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pd = qd := (Option.some.inj (h0.symm.trans hown)).symm
      subst hpp
      rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
      · have hrt : remInout base t = 6 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 1 = base) by omega,
            ↓reduceIte, ite_true]
        have hrs : remInout base { t with owed := none } = 5 := by
          simp only [remInout, hpc, show ¬ (base + 1 = base) by omega, ↓reduceIte]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
      · have hrt : remInout base t = 4 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 2 = base + 1) by omega,
            ↓reduceIte, ite_true]
        have hrs : remInout base { t with owed := none } = 3 := by
          simp only [remInout, hpc, show ¬ (base + 2 = base) by omega,
            show ¬ (base + 2 = base + 1) by omega, ↓reduceIte]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
      · have hrt : remInout base t = 2 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 3 = base + 1) by omega,
            show ¬ (base + 3 = base + 2) by omega, ↓reduceIte, Bool.true_eq_true,
            ite_true]
        have hrs : remInout base { t with owed := none } = 1 := by
          simp only [remInout, hpc, show ¬ (base + 3 = base) by omega,
            show ¬ (base + 3 = base + 1) by omega,
            show ¬ (base + 3 = base + 2) by omega, ↓reduceIte]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
      · have hrt : remInout base t = 8 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 4 = base + 1) by omega,
            show ¬ (base + 4 = base + 2) by omega,
            show ¬ (base + 4 = base + 3) by omega, ↓reduceIte, Bool.true_eq_true,
            ite_true]
        have hrs : remInout base { t with owed := none } = 7 := by
          simp only [remInout, hpc, show ¬ (base + 4 = base) by omega,
            show ¬ (base + 4 = base + 1) by omega,
            show ¬ (base + 4 = base + 2) by omega,
            show ¬ (base + 4 = base + 3) by omega, ↓reduceIte]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
      · have hrt : remInout base t = 6 := by
          simp only [remInout, h0, hpc, htk, show ¬ (base + 1 = base) by omega,
            ↓reduceIte, ite_true]
        have hrs : remInout base { t with owed := none } = 5 := by
          simp only [remInout, hpc, show ¬ (base + 1 = base) by omega, ↓reduceIte]
        rw [hrs] at hbound
        rw [hfilter, hrt]
        omega
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
    intro ht hnosend hnocrash
    have hbound := ih ht (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
      (fun p hp => hnocrash p (List.mem_cons_of_mem _ hp))
    have hf : isTTAsk (Ev.spec 0 pc n (hw.timingCell dm) w sc ds) = false := rfl
    have hfilter : (((i, Ev.spec 0 pc n (hw.timingCell dm) w sc ds) ::
        evs).filter fun p => isTTAsk p.2).length =
        (evs.filter fun p => isTTAsk p.2).length := by
      simp only [List.filter_cons, hf, ↓reduceIte, Bool.false_eq_true, ite_false]
    rw [hfilter]
    exact hbound
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @answer t i m evs hsub ih =>
    intro ht hnosend hnocrash
    have hbound := ih ht (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
      (fun p hp => hnocrash p (List.mem_cons_of_mem _ hp))
    have hf : isTTAsk (Ev.recv 0 m) = false := rfl
    have hfilter : (((i, Ev.recv 0 m) :: evs).filter fun p => isTTAsk p.2).length =
        (evs.filter fun p => isTTAsk p.2).length := by
      simp only [List.filter_cons, hf, ↓reduceIte, Bool.false_eq_true, ite_false]
    rw [hfilter]
    exact hbound
  | @crash t i evs hsub ih =>
    intro _ _ hnocrash
    exact (hnocrash _ List.mem_cons_self rfl).elim
  | @glitch t i r v hh evs hg hown hsub ih =>
    rw [hcpu] at hg
    cases hg

/-- A pairwise sublist of counted events bounds the filter length below. -/
theorem filter_length_ge_of_pairwise_gen {P : Ev → Bool} {L S : List (Nat × Ev)}
    (hL : L.Pairwise (fun p q => p.1 < q.1)) (hS : S.Pairwise (fun p q => p.1 < q.1))
    (hmem : ∀ p ∈ S, p ∈ L) (htt : ∀ p ∈ S, P p.2 = true) :
    S.length ≤ (L.filter fun p => P p.2).length := by
  induction S generalizing L with
  | nil =>
      exact Nat.zero_le _
  | cons s S ih =>
      have hsL : s ∈ L := hmem s List.mem_cons_self
      obtain ⟨L1, L2, rfl⟩ := mem_append_cons_pg hsL
      obtain ⟨-, hL2s, hcross⟩ := List.pairwise_append.mp hL
      have hL2 : L2.Pairwise (fun p q => p.1 < q.1) := (List.pairwise_cons.mp hL2s).2
      have hmem2 : ∀ p ∈ S, p ∈ L2 := by
        intro p hp
        have hpL : p ∈ L1 ++ s :: L2 := hmem p (List.mem_cons_of_mem _ hp)
        rcases List.mem_append.mp hpL with hp1 | hp2
        · have hlt1 : p.1 < s.1 := hcross p hp1 s List.mem_cons_self
          have hlt2 : s.1 < p.1 := (List.pairwise_cons.mp hS).1 p hp
          exact False.elim (by omega)
        · rcases List.mem_cons.mp hp2 with heq | hp2
          · have h1 : p.1 = s.1 := congrArg Prod.fst heq
            have hlt2 : s.1 < p.1 := (List.pairwise_cons.mp hS).1 p hp
            omega
          · exact hp2
      have hlenIH := ih hL2 (List.pairwise_cons.mp hS).2 hmem2
        (fun p hp => htt p (List.mem_cons_of_mem _ hp))
      have hfs : P s.2 = true := htt s List.mem_cons_self
      have hf1 : ((L1 ++ s :: L2).filter fun p => P p.2).length =
          (L1.filter fun p => P p.2).length +
            ((s :: L2).filter fun p => P p.2).length := by
        simp only [List.filter_append, List.length_append]
      have hf2 : ((s :: L2).filter fun p => P p.2).length =
          (L2.filter fun p => P p.2).length + 1 := by
        simp only [List.filter_cons, hfs, ↓reduceIte, List.length_cons]
      simp only [List.length_cons]
      rw [hf1, hf2]
      omega

end Gabbro.Core.Goal.M1.Inout
