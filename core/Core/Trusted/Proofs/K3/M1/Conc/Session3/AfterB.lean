module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.InvSuccB
public import Core.Trusted.Proofs.K3.PG.AfterFactB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Suffixes of thread derivations at the session body over machine B
  (assignment K3-W5b r2, task 2; the `AfterF1B` pattern of W1e): a thread
  derivation has a suffix control after consuming the events below any bound
  `N`, and this successor keeps the invariant `SessBInv`, controls the
  remaining suffix thread, and lists exactly the original events at or after
  `N`, in order. Silent steps are consumed, and the first event at or after
  `N` stops. Stop endings cannot occur: the only instructions are the ask,
  the take, the message payload, the send and the jump.
  -/

/-- A thread derivation at a session text from an invariant control has a
    suffix control after consuming the events below any bound `N`. -/
theorem sess_afterCtl_exists {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} (hcpu : hw.cpuFaults = false)
    {x : Execution} (hDom : ∀ i d, x.DomainAt 0 i d → d = 0)
    (hnow : ∀ j msg, x.event j = some (.recv 0 msg) →
      msg.label = 0 ∧ msg.payload < 2 ^ 64) (N : Nat) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw 0 t evs →
      SessBInv base t → evs.Pairwise (fun p q => p.1 < q.1) →
      ∃ u eh, SessBInv base u ∧ Thread x (M.code txt) hw 0 u eh ∧
        (∀ p, p ∈ eh ↔ p ∈ evs ∧ N ≤ p.1) ∧ eh.Pairwise (fun p q => p.1 < q.1) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _
    refine ⟨t, [], ht, Thread.done t, ?_, List.Pairwise.nil⟩
    intro p
    constructor
    · intro hp
      cases hp
    · intro hp
      cases hp.1
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hpair
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
      F.instrCases t.pc ins hins
    · rw [rins] at hs
      cases hs
    · subst rins
      have hsucc : SessBInv { t' with owed := some ⟨Instr.take 1 0,
          t.view (Instr.take 1 0), t.touchOf t' (Instr.take 1 0),
          hw.timingCell dm, w, false⟩ } :=
        sessBInv_silent_take (j := 0) (msg := ⟨0, 0, 0⟩) ht hpc1 hnow hs
      obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ := ih hsucc hpair
      exact ⟨u, eh, hB, hThread, hchar, hpairEh⟩
    · subst rins
      have hsucc : SessBInv { t' with owed := some ⟨Instr.msgPayload 2 1,
          t.view (Instr.msgPayload 2 1), t.touchOf t' (Instr.msgPayload 2 1),
          hw.timingCell dm, w, false⟩ } :=
        sessBInv_silent_msgPayload ht hpc1 hs
      obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ := ih hsucc hpair
      exact ⟨u, eh, hB, hThread, hchar, hpairEh⟩
    · rw [rins] at hs
      cases hs
    · subst rins
      have hsucc : SessBInv { t' with owed := some ⟨Instr.jump (base + 1),
          t.view (Instr.jump (base + 1)), t.touchOf t' (Instr.jump (base + 1)),
          hw.timingCell dm, w, false⟩ } :=
        sessBInv_silent_jump ht hs
      obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ := ih hsucc hpair
      exact ⟨u, eh, hB, hThread, hchar, hpairEh⟩
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
        F.instrCases t.pc ins hins
      · subst rins
        have hsucc : SessBInv { t' with owed := some ⟨Instr.ask 0,
            t.view (Instr.ask 0), t.touchOf t' (Instr.ask 0),
            hw.timingCell dm, w, false⟩ } :=
          sessBInv_emit_ask ht hpc1 hem
        obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
          ih hsucc (List.pairwise_cons.mp hpair).2
        exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · subst rins
        have hsucc : SessBInv { t' with owed := some ⟨Instr.send 0 2 0 0 false none,
            t.view (.send 0 2 0 0 false none),
            t.touchOf t' (.send 0 2 0 0 false none),
            hw.timingCell dm, w, false⟩ } :=
          sessBInv_emit_send ht hpc1 hem
        obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
          ih hsucc (List.pairwise_cons.mp hpair).2
        exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
      · rw [rins] at hem
        cases hem
    · exact ⟨t, (i, e) :: evs, ht, Thread.emit dm w hown hins hem hdm hsub,
        mem_iff_cons_stop hi hpair, hpair⟩
  | @tick t pd i evs hown htk hu hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
        ih (sessBInv_tick ht hown htk) (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, Ev.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) :: evs,
        ht, Thread.tick hown htk hu hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
        ih (sessBInv_touch ht hown htk) (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, Ev.touch 0 pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: evs,
        ht, Thread.touch hown htk hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
        ih ht (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, Ev.spec 0 pc n (hw.timingCell dm) w sc ds) :: evs,
        ht, Thread.spec dm hown hdom hpcEq hn htrans hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases t.pc .stop hins <;> cases heq
  | @answer t i m evs hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
        ih ht (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, Ev.recv 0 m) :: evs, ht, Thread.answer hsub,
        mem_iff_cons_stop hi hpair, hpair⟩
  | @crash t i evs hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
        ih (sessBInv_init F 0) (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, Ev.crash) :: evs, ht, Thread.crash hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
    rw [hcpu] at hg
    cases hg

end Gabbro.Core.Goal.M1.Session
