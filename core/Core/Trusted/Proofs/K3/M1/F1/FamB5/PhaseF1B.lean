module

public import Core.Trusted.Proofs.K3.M1.F1.FamB5.ProcFormsB
public import Core.Trusted.Proofs.K3.PG.PhaseB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  The remaining length to the next send at a family program (assignment K3-W1e):
  `f1RemB` of a control is the number of its own tick, touch and send events still
  owed before the next send (at the head owing nothing it owes the send; just after
  the head owing nothing it owes the jump's tick and touch and the send; owing the
  send unticked five, ticked four, and owing the jump unticked three, ticked two). A
  tick or a touch of context `0` decreases it by one, the silent jump keeps it, and
  transient runs, answers and crashes do not increase it. So a thread with no send in
  it has at most `f1RemB - 1` tick or touch events of context `0`. The `p0` original
  is `Proofs/K3/PG/PhaseB.lean`.
  -/

/-- The remaining number of the context's own tick, touch and send events before the
    next send, by the owed instruction and the program counter. -/
def f1RemB (head : Nat) (t : TCtl) : Nat :=
  match t.owed with
  | none => if t.pc = head then 1 else 3
  | some pd => if pd.ticked then (if t.pc = head then 2 else 4)
    else (if t.pc = head then 3 else 5)

/-- A strengthened-invariant control owes between one and five of its own events before
    the next send. -/
theorem f1RemB_bounds {head lbl ch : Nat} {t : TCtl} (ht : f1BInv head lbl ch t) :
    1 ≤ f1RemB head t ∧ f1RemB head t ≤ 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht
  rcases howed with ⟨h0, hpc⟩ | ⟨pd, h0, -, htk, hpc⟩ | ⟨pd, h0, -, htk, hpc⟩ |
    ⟨pd, h0, -, htk, hpc⟩ | ⟨pd, h0, -, htk, hpc⟩
  · rcases hpc with hpc | hpc
    · have hr : f1RemB head t = 1 := by simp only [f1RemB, h0, hpc, ↓reduceIte]
      omega
    · have hr : f1RemB head t = 3 := by
        simp only [f1RemB, h0, hpc, show ¬ (head + 1 = head) by omega, ↓reduceIte]
      omega
  · have hr : f1RemB head t = 5 := by
      simp only [f1RemB, h0, htk, hpc, show ¬ (head + 1 = head) by omega, ↓reduceIte,
        Bool.false_eq_true, ite_false]
    omega
  · have hr : f1RemB head t = 4 := by
      simp only [f1RemB, h0, htk, hpc, show ¬ (head + 1 = head) by omega, ↓reduceIte, ite_true]
    omega
  · have hr : f1RemB head t = 3 := by
      simp only [f1RemB, h0, htk, hpc, ↓reduceIte, Bool.false_eq_true, ite_false]
    omega
  · have hr : f1RemB head t = 2 := by simp only [f1RemB, h0, htk, hpc, ↓reduceIte, ite_true]
    omega

/-- The tick or touch filter length of a thread with no send is below its remaining
    length. -/
theorem f1_ttCount_add_one_le {C : Code} {head lbl ch : Nat}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head) {hw : Hw} (hcpu : hw.cpuFaults = false)
    {x : Execution} (hDom : ∀ i d, x.DomainAt 0 i d → d = 0) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw 0 t evs →
      f1BInv head lbl ch t → (∀ p ∈ evs, p.2 ≠ f1SendEv lbl ch) →
      ((evs.filter fun p => isTTB p.2).length) + 1 ≤ f1RemB head t := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _
    have hpos := (f1RemB_bounds ht).1
    simp only [List.filter_nil, List.length_nil]
    omega
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hnosend
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hins
    · rw [rins] at hs
      cases hs
    · subst rins
      cases hs with
      | jump k =>
        have hdm0 : dm = 0 := hDom _ dm hdm
        subst hdm0
        have hsucc : f1BInv head lbl ch {{t.atJoin C.joinAt with pc := head} with
            owed := some ⟨.jump head, t.view (.jump head),
            t.touchOf {t.atJoin C.joinAt with pc := head} (.jump head),
            hw.timingCell 0, w, false⟩} :=
          f1BInv_silent_jump ht hpc1
        have hbound := ih hsucc hnosend
        have hrt : f1RemB head t = 3 := by
          simp only [f1RemB, hown, hpc1, show ¬ (head + 1 = head) by omega, ↓reduceIte]
        have hrs : f1RemB head {{t.atJoin C.joinAt with pc := head} with
            owed := some ⟨.jump head, t.view (.jump head),
            t.touchOf {t.atJoin C.joinAt with pc := head} (.jump head),
            hw.timingCell 0, w, false⟩} = 3 := by
          simp only [f1RemB, ↓reduceIte, Bool.false_eq_true, ite_false]
        rw [hrt]
        exact le_trans hbound (le_of_eq hrs)
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hnosend
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hins
    · subst rins
      cases hem with
      | send q0 p0 lb ch0 rel auth ai hA =>
        have hai : ai = none := hA
        subst hai
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 0 := ht.1 0
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := ht.2.1 0
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := ht.2.2.1 0
        have hctl' : (t.atJoin C.joinAt).ctl = [] :=
          (f1BInv_atJoin ht C.joinAt).2.2.2.2.2.2.2.1
        have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        have hcon := hnosend _ List.mem_cons_self
        exact (hcon (by simp only [f1SendEv, hreg0, hlab0, hrel0, hctlLab, Bool.false_and,
          ↓reduceIte, joinLabel, Nat.or_zero, Nat.zero_or, Bool.false_eq_true,
          ite_false])).elim
    · rw [rins] at hem
      cases hem
  | @tick t pd i evs hown htk hu hsub ih =>
    intro ht hnosend
    have hbound := ih (f1BInv_tick ht hown htk)
      (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
    have hf : isTTB (Ev.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) = true := rfl
    have hfilter : (((i, Ev.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) :: evs).filter
        fun p => isTTB p.2).length = (evs.filter fun p => isTTB p.2).length + 1 := by
      simp only [List.filter_cons, hf, ↓reduceIte, List.length_cons]
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pd = qd := (Option.some.inj (h0.symm.trans hown)).symm
      subst hpp
      have hrt : f1RemB head t = 5 := by
        simp only [f1RemB, h0, htk, hpc, show ¬ (head + 1 = head) by omega, ↓reduceIte,
          Bool.false_eq_true, ite_false]
      have hrs : f1RemB head {t with owed := some {pd with ticked := true}} = 4 := by
        simp only [f1RemB, h0, hpc, show ¬ (head + 1 = head) by omega, ↓reduceIte, ite_true]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pd = qd := (Option.some.inj (h0.symm.trans hown)).symm
      subst hpp
      have hrt : f1RemB head t = 3 := by
        simp only [f1RemB, h0, htk, hpc, ↓reduceIte, Bool.false_eq_true, ite_false]
      have hrs : f1RemB head {t with owed := some {pd with ticked := true}} = 2 := by
        simp only [f1RemB, h0, hpc, ↓reduceIte, ite_true]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hnosend
    have hbound := ih (f1BInv_touch ht hown htk)
      (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
    have hf : isTTB (Ev.touch 0 pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) = true :=
      rfl
    have hfilter : (((i, Ev.touch 0 pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) ::
        evs).filter fun p => isTTB p.2).length = (evs.filter fun p => isTTB p.2).length + 1 := by
      simp only [List.filter_cons, hf, ↓reduceIte, List.length_cons]
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : f1RemB head t = 4 := by
        simp only [f1RemB, h0, htk, hpc, show ¬ (head + 1 = head) by omega, ↓reduceIte, ite_true]
      have hrs : f1RemB head {t with owed := none} = 3 := by
        simp only [f1RemB, hpc, show ¬ (head + 1 = head) by omega, ↓reduceIte]
      rw [hfilter, hrt]
      omega
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hrt : f1RemB head t = 2 := by simp only [f1RemB, h0, htk, hpc, ↓reduceIte, ite_true]
      have hrs : f1RemB head {t with owed := none} = 1 := by
        simp only [f1RemB, hpc, ↓reduceIte]
      rw [hfilter, hrt]
      omega
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
    intro ht hnosend
    have hbound := ih ht (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
    have hf : isTTB (Ev.spec 0 pc n (hw.timingCell dm) w sc ds) = false := rfl
    have hfilter : (((i, Ev.spec 0 pc n (hw.timingCell dm) w sc ds) :: evs).filter
        fun p => isTTB p.2).length = (evs.filter fun p => isTTB p.2).length := by
      simp only [List.filter_cons, hf, ↓reduceIte, Bool.false_eq_true, ite_false]
    rw [hfilter]
    exact hbound
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @answer t i m evs hsub ih =>
    intro ht hnosend
    have hbound := ih ht (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
    have hf : isTTB (Ev.recv 0 m) = false := rfl
    have hfilter : (((i, Ev.recv 0 m) :: evs).filter fun p => isTTB p.2).length =
        (evs.filter fun p => isTTB p.2).length := by
      simp only [List.filter_cons, hf, ↓reduceIte, Bool.false_eq_true, ite_false]
    rw [hfilter]
    exact hbound
  | @crash t i evs hsub ih =>
    intro ht hnosend
    have hbound := ih (f1BInv_init hentry 0) (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
    have hf : isTTB (Ev.crash) = false := rfl
    have hfilter : (((i, Ev.crash) :: evs).filter fun p => isTTB p.2).length =
        (evs.filter fun p => isTTB p.2).length := by
      simp only [List.filter_cons, hf, ↓reduceIte, Bool.false_eq_true, ite_false]
    have hrinit : f1RemB head (TCtl.init C 0) = 1 := by
      have hown0 : (TCtl.init C 0).owed = none := rfl
      have hpc0 : (TCtl.init C 0).pc = head := hentry 0
      simp only [f1RemB, hown0, hpc0, ↓reduceIte]
    have hpos := (f1RemB_bounds ht).1
    rw [hfilter]
    omega
  | @glitch t i r v hh evs hg hown hsub ih =>
    rw [hcpu] at hg
    cases hg

end Gabbro.Core.Goal.M1.FamB5
