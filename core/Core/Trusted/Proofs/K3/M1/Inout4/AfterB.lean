module

public import Core.Trusted.Proofs.K3.M1.Inout4.PhaseB
public import Core.Trusted.Proofs.K3.PG.AfterFactB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Suffixes of thread derivations at the ask-once family over B (assignment K3-W2b
  r4): a thread derivation has a suffix control after consuming the events below
  any bound `N`, and this successor keeps `InoutBInv`, controls the remaining
  suffix thread, and lists exactly the original events at or after `N`, in order.
  The `p0` original is `Proofs/K3/PG/AfterFactB.lean`.
-/

/-- A thread derivation at the ask-once family from an invariant control has a
    suffix control after consuming the events below any bound `N`. -/
theorem inout_afterCtl_exists {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} (hcpu : hw.cpuFaults = false)
    {x : Execution}
    (hrecv : ∀ i m, x.event i = some (.recv 0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (N : Nat) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw 0 t evs →
      InoutBInv base t → evs.Pairwise (fun p q => p.1 < q.1) →
      ∃ u eh, InoutBInv base u ∧ Thread x (M.code txt) hw 0 u eh ∧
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
    have hsucc : InoutBInv base { t' with owed := some ⟨ins, t.view ins,
        t.touchOf t' ins, hw.timingCell dm, w, false⟩ } :=
      bInv_silent_inout F hrecv hown hins hs ht
    obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ := ih hsucc hpair
    exact ⟨u, eh, hB, hThread, hchar, hpairEh⟩
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · have hsucc : InoutBInv base { t' with owed := some ⟨ins, t.view ins,
          t.touchOf t' ins, hw.timingCell dm, w, false⟩ } :=
        bInv_emit_inout F hown hins hem ht
      obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
        ih hsucc (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, e) :: evs, ht, Thread.emit dm w hown hins hem hdm hsub,
        mem_iff_cons_stop hi hpair, hpair⟩
  | @tick t pd i evs hown htk hu hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
        ih (bInv_tick_inout ht hown) (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, Ev.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) :: evs,
        ht, Thread.tick hown htk hu hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hpair
    by_cases hi : i < N
    · obtain ⟨u, eh, hB, hThread, hchar, hpairEh⟩ :=
        ih (bInv_touch_inout ht hown) (List.pairwise_cons.mp hpair).2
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
        ht, Thread.spec dm hown hdom hpcEq hn htrans hsub, mem_iff_cons_stop hi hpair,
        hpair⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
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
        ih (bInv_init_inout F 0) (List.pairwise_cons.mp hpair).2
      exact ⟨u, eh, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
    · exact ⟨t, (i, Ev.crash) :: evs, ht, Thread.crash hsub,
        mem_iff_cons_stop hi hpair, hpair⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
    rw [hcpu] at hg
    cases hg

end Gabbro.Core.Goal.M1.Inout
