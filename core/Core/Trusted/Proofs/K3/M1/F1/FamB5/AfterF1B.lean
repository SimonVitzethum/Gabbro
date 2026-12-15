module

public import Core.Trusted.Proofs.K3.M1.F1.FamB5.ProcFormsB
public import Core.Trusted.Proofs.K3.PG.AfterFactB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  Suffixes of thread derivations at a family program (assignment K3-W1e): a thread
  derivation has a suffix control after consuming the events below any bound `N`, and
  this successor keeps the strengthened invariant `f1BInv`, controls the remaining
  suffix thread, and lists exactly the original events at or after `N`, in order.
  Silent steps are consumed, and the first event at or after `N` stops. Stop endings
  cannot occur: the only instructions are the send and the jump. The `p0` original is
  `Proofs/K3/PG/AfterFactB.lean` (without its `AfterCtl` certificate, which the chain
  part of progress does not use).
  -/

/-- A thread derivation at a family program from an invariant control has a suffix
    control after consuming the events below any bound `N`. -/
theorem f1_afterCtl_exists {C : Code} {head lbl ch : Nat}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head) {hw : Hw} (hcpu : hw.cpuFaults = false)
    {x : Execution} (hDom : ∀ i d, x.DomainAt 0 i d → d = 0) (N : Nat) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw 0 t evs →
      f1BInv head lbl ch t → evs.Pairwise (fun p q => p.1 < q.1) →
      ∃ u eh, f1BInv head lbl ch u ∧ Thread x C hw 0 u eh ∧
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
        obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ := ih hsucc hpair
        exact ⟨u, eh, hB, hThread, hchar, hpairEh⟩
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hins
      · subst rins
        have ht'eq : t' = (t.atJoin C.joinAt).next := by
          cases hem with
          | send q0 p0 lb ch0 rel auth ai hA => rfl
        have hsucc : f1BInv head lbl ch {(t.atJoin C.joinAt).next with
            owed := some ⟨.send 0 0 lbl ch false none,
            t.view (.send 0 0 lbl ch false none),
            t.touchOf (t.atJoin C.joinAt).next (.send 0 0 lbl ch false none),
            hw.timingCell dm, w, false⟩} :=
          f1BInv_emit_send ht hpc1
        rw [← ht'eq] at hsucc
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
        ih (f1BInv_tick ht hown htk) (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, Ev.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) :: evs,
        ht, Thread.tick hown htk hu hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
        ih (f1BInv_touch ht hown htk) (List.pairwise_cons.mp hpair).2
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
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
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
        ih (f1BInv_init hentry 0) (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, Ev.crash) :: evs, ht, Thread.crash hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
    rw [hcpu] at hg
    cases hg

end Gabbro.Core.Goal.M1.FamB5
