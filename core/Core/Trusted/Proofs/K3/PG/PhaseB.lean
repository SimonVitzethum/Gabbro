module

public import Core.Trusted.Proofs.K3.PG.AfterFactB
public import Core.Trusted.Proofs.K3.BP.TransientB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The remaining length to the next send at `p0` (assignment K3-PG): `remB` of a control is
  the number of its own tick, touch and send events still owed before the next send
  (phase `0` owes the send; phases `1` and `4` owe the jump's tick and touch and the send;
  phase `2` owes five, phase `3` four and phase `5` two). A tick or a touch of context `0`
  decreases it by one, a transient run, an answer, a crash and a write-back or noise event
  (not in the thread list) do not increase it, and the silent jump leaves it unchanged. So a
  thread with no send in it has at most `remB - 1` tick or touch events of context `0`.
-/

/-- The remaining number of the context's own tick, touch and send events before the next
    send, by phase. -/
def remB (t : TCtl) : Nat :=
  match bPhase t with
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 4
  | 4 => 3
  | _ => 2

/-- The event is a tick or a touch of context `0`. -/
def isTTB (e : Ev) : Bool :=
  match e with
  | .tick 0 _ _ => true
  | .touch 0 _ _ => true
  | _ => false

/-- A strengthened-invariant control owes between one and five of its own events before the
    next send. -/
theorem remB_bounds_of_bInvD {hw : Hw} {t : TCtl} (ht : BInvD hw t) :
    1 ≤ remB t ∧ remB t ≤ 5 := by
  rcases bInvD_phase ht with h | h | h | h | h | h
  · have hr : remB t = 1 := by simp only [remB, h.1]
    omega
  · have hr : remB t = 3 := by simp only [remB, h.1]
    omega
  · obtain ⟨-, -, -, -, -, hph⟩ := h
    have hr : remB t = 5 := by simp only [remB, hph]
    omega
  · obtain ⟨-, -, -, -, -, hph⟩ := h
    have hr : remB t = 4 := by simp only [remB, hph]
    omega
  · obtain ⟨-, -, -, -, -, hph⟩ := h
    have hr : remB t = 3 := by simp only [remB, hph]
    omega
  · obtain ⟨-, -, -, -, -, hph⟩ := h
    have hr : remB t = 2 := by simp only [remB, hph]
    omega

/-- The tick or touch filter length of a thread with no send is below its remaining length:
    each tick and touch decreases `remB` by one, the silent jump keeps it, and transient
    runs, answers and crashes do not increase it. -/
theorem ttCount_add_one_le_remB {hw : Hw} (hcpu : hw.cpuFaults = false) {x : Execution}
    (hDom : ∀ i d, x.DomainAt 0 i d → d = 0) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M0.code p0) hw 0 t evs → BInvD hw t →
      (∀ p ∈ evs, p.2 ≠ sendEvN) →
      ((evs.filter fun p => isTTB p.2).length) + 1 ≤ remB t := by
  intro t evs hth
  induction hth with
  | @done t =>
      intro ht _
      have hpos := (remB_bounds_of_bInvD ht).1
      simp only [List.filter_nil, List.length_nil]
      omega
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
      intro ht hnosend
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            have hdm0 : dm = 0 := hDom _ dm hdm
            subst hdm0
            have hsucc : BInvD hw {{t.atJoin (M0.code p0).joinAt with pc := 4} with
                owed := some ⟨Instr.jump 4, t.view (Instr.jump 4),
                t.touchOf {t.atJoin (M0.code p0).joinAt with pc := 4} (Instr.jump 4),
                hw.timingCell 0, w, false⟩} :=
              bInvD_silent_jump (bInvD_atJoin ht (M0.code p0).joinAt) hpc1 rfl
            have hbound := ih hsucc hnosend
            have htph : bPhase t = 1 := by
              simp only [bPhase, hown, hpc1] <;> rfl
            have hsubph : bPhase {{t.atJoin (M0.code p0).joinAt with pc := 4} with
                owed := some ⟨Instr.jump 4, t.view (Instr.jump 4),
                t.touchOf {t.atJoin (M0.code p0).joinAt with pc := 4} (Instr.jump 4),
                hw.timingCell 0, w, false⟩} = 4 := rfl
            have hrt : remB t = 3 := by simp only [remB, htph]
            have hrs : remB {{t.atJoin (M0.code p0).joinAt with pc := 4} with
                owed := some ⟨Instr.jump 4, t.view (Instr.jump 4),
                t.touchOf {t.atJoin (M0.code p0).joinAt with pc := 4} (Instr.jump 4),
                hw.timingCell 0, w, false⟩} = 3 := by simp only [remB, hsubph]
            rw [hrt]
            exact le_trans hbound (le_of_eq hrs)
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
      intro ht hnosend
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
      · subst rins
        cases hem with
        | send q0 p0 lb ch rel auth ai hA =>
            have hai : ai = none := hA
            subst hai
            have hreg0 : (t.atJoin (M0.code p0).joinAt).reg 0 = 0 := ht.1.1 0
            have hlab0 : (t.atJoin (M0.code p0).joinAt).lab 0 = 0 := ht.1.2.1 0
            have hrel0 : (t.atJoin (M0.code p0).joinAt).rel 0 = false := ht.1.2.2.1 0
            have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] :=
              (bInv_atJoin ht.1 (M0.code p0).joinAt).2.2.2.2.2.2.2.1
            have hctlLab : (t.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
              simp only [TCtl.ctlLab, hctl', List.foldl_nil]
            have hcon := hnosend _ List.mem_cons_self
            exact (hcon (by simp only [sendEvN, hreg0, hlab0, hrel0, hctlLab, Bool.false_and,
              ↓reduceIte, joinLabel, Nat.or_zero, Nat.zero_or, Bool.false_eq_true,
              ite_false])).elim
      · rw [rins] at hem
        cases hem
  | @tick t p i evs hown htk hu hsub ih =>
      intro ht hnosend
      have hbound := ih (bInvD_tick ht hown htk)
        (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
      have hf : isTTB (Ev.tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) = true := rfl
      have hfilter : (((i, Ev.tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs).filter
          fun p => isTTB p.2).length = (evs.filter fun p => isTTB p.2).length + 1 := by
        simp only [List.filter_cons, hf, ↓reduceIte, List.length_cons]
      rcases bPhase_tick_pre ht hown htk with ⟨hph, hpc⟩ | ⟨hph, hpc⟩
      · have hrt : remB t = 5 := by simp only [remB, hph]
        have hrs : remB {t with owed := some {p with ticked := true}} = 4 := by
          simp only [remB, bPhase, hpc, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
        rw [hfilter, hrt]
        omega
      · have hrt : remB t = 3 := by simp only [remB, hph]
        have hrs : remB {t with owed := some {p with ticked := true}} = 2 := by
          simp only [remB, bPhase, hpc, ↓reduceIte]
        rw [hfilter, hrt]
        omega
  | @touch t p i evs hown htk hsub ih =>
      intro ht hnosend
      have hbound := ih (bInvD_touch ht hown htk)
        (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
      have hf : isTTB (Ev.touch 0 p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) = true :=
        rfl
      have hfilter : (((i, Ev.touch 0 p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) ::
          evs).filter fun p => isTTB p.2).length = (evs.filter fun p => isTTB p.2).length + 1 := by
        simp only [List.filter_cons, hf, ↓reduceIte, List.length_cons]
      rcases bPhase_touch_pre ht hown htk with ⟨hph, hpc⟩ | ⟨hph, hpc⟩
      · have hrt : remB t = 4 := by simp only [remB, hph]
        have hrs : remB {t with owed := none} = 3 := by
          simp only [remB, bPhase, hpc, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
        rw [hfilter, hrt]
        omega
      · have hrt : remB t = 2 := by simp only [remB, hph]
        have hrs : remB {t with owed := none} = 1 := by
          simp only [remB, bPhase, hpc, ↓reduceIte]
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
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
      intro _ _
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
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
      have hbound := ih (bInvD_init hw 0) (fun p hp => hnosend p (List.mem_cons_of_mem _ hp))
      have hf : isTTB (Ev.crash) = false := rfl
      have hfilter : (((i, Ev.crash) :: evs).filter fun p => isTTB p.2).length =
          (evs.filter fun p => isTTB p.2).length := by
        simp only [List.filter_cons, hf, ↓reduceIte, Bool.false_eq_true, ite_false]
      have hphinit : bPhase (TCtl.init (M0.code p0) 0) = 0 := by
        simp only [bPhase, show (TCtl.init (M0.code p0) 0).pc = 4 from p0_code_entry 0] <;> rfl
      have hrinit : remB (TCtl.init (M0.code p0) 0) = 1 := by simp only [remB, hphinit]
      have hpos := (remB_bounds_of_bInvD ht).1
      rw [hfilter]
      omega
  | @glitch t i r v hh evs hg hown hsub ih =>
      rw [hcpu] at hg
      cases hg

/-- A member of a list splits the list into a prefix, the member, and a suffix. -/
theorem mem_append_cons_pg {a : Nat × Ev} {l : List (Nat × Ev)} (h : a ∈ l) :
    ∃ s t, l = s ++ a :: t := by
  induction l with
  | nil =>
      cases h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with heq | hmem
      · subst heq
        exact ⟨[], xs, rfl⟩
      · obtain ⟨s, t, rfl⟩ := ih hmem
        exact ⟨x :: s, t, rfl⟩

/-- A pairwise-increasing list `S` of tick or touch events contained in a
    pairwise-increasing list `L` has at most as many events as the tick or touch filter
    of `L`. -/
theorem filter_length_ge_of_pairwise {L S : List (Nat × Ev)}
    (hL : L.Pairwise (fun p q => p.1 < q.1)) (hS : S.Pairwise (fun p q => p.1 < q.1))
    (hmem : ∀ p ∈ S, p ∈ L) (htt : ∀ p ∈ S, isTTB p.2 = true) :
    S.length ≤ (L.filter fun p => isTTB p.2).length := by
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
      have hfs : isTTB s.2 = true := htt s List.mem_cons_self
      have hf1 : ((L1 ++ s :: L2).filter fun p => isTTB p.2).length =
          (L1.filter fun p => isTTB p.2).length +
            ((s :: L2).filter fun p => isTTB p.2).length := by
        simp only [List.filter_append, List.length_append]
      have hf2 : ((s :: L2).filter fun p => isTTB p.2).length =
          (L2.filter fun p => isTTB p.2).length + 1 := by
        simp only [List.filter_cons, hfs, ↓reduceIte, List.length_cons]
      simp only [List.length_cons]
      rw [hf1, hf2]
      omega

end Gabbro.Core.Goal
