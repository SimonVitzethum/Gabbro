module

public import Core.Trusted.Proofs.K3.PG.AfterB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Facts about `AfterCtl` at `p0` (assignment K3-PG): a thread derivation has a suffix control
  after consuming the events below any bound `N`, and this successor keeps the strengthened
  invariant, controls the remaining suffix thread, and lists exactly the original events at
  or after `N`, in order. The successor control is not unique as a term (a silent jump may
  or may not have been consumed), but every fact used later is invariant under that choice.
  Stop endings cannot occur at `p0`: its only instructions are the send and the jump.
-/

/-- Consuming the events below `N` of a consumed head before the bound keeps the filter
    characterisation. -/
theorem mem_iff_cons_go {N i : Nat} {e : Ev} {evs eh : List (Nat × Ev)}
    (hi : i < N) (hchar : ∀ p, p ∈ eh ↔ p ∈ evs ∧ N ≤ p.1) :
    ∀ p, p ∈ eh ↔ p ∈ (i, e) :: evs ∧ N ≤ p.1 := by
  intro p
  constructor
  · intro hp
    obtain ⟨hmem, hge⟩ := (hchar p).mp hp
    exact ⟨List.mem_cons_of_mem _ hmem, hge⟩
  · intro hp
    obtain ⟨hmem, hge⟩ := hp
    rcases List.mem_cons.mp hmem with heq | hmem
    · have h1 : p.1 = i := congrArg Prod.fst heq
      exact False.elim (by omega)
    · exact (hchar p).mpr ⟨hmem, hge⟩

/-- At or after the bound, a stopped head list keeps the filter characterisation: every
    later index is above the head index by pairwise increase. -/
theorem mem_iff_cons_stop {N i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hi : ¬ i < N) (hpair : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1)) :
    ∀ p, p ∈ (i, e) :: evs ↔ p ∈ (i, e) :: evs ∧ N ≤ p.1 := by
  intro p
  constructor
  · intro hp
    refine ⟨hp, ?_⟩
    rcases List.mem_cons.mp hp with heq | hmem
    · have h1 : p.1 = i := congrArg Prod.fst heq
      omega
    · have hlt : i < p.1 := (List.pairwise_cons.mp hpair).1 p hmem
      omega
  · intro hp
    exact hp.1

/-- A thread derivation at `p0` from a strengthened-invariant control has a suffix control
    after consuming the events below any bound `N`: silent steps are consumed, and the first
    event at or after `N` stops. The successor keeps the strengthened invariant, controls
    the remaining suffix thread, and its event list is exactly the original events at or
    after `N`. -/
theorem afterCtl_exists_facts {hw : Hw} (hcpu : hw.cpuFaults = false) {x : Execution}
    (hDom : ∀ i d, x.DomainAt 0 i d → d = 0) (N : Nat) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)} (hth : Thread x (M0.code p0) hw 0 t evs),
      BInvD hw t → evs.Pairwise (fun p q => p.1 < q.1) →
      ∃ u eh, AfterCtl N hth u eh ∧ BInvD hw u ∧
        Thread x (M0.code p0) hw 0 u eh ∧ (∀ p, p ∈ eh ↔ p ∈ evs ∧ N ≤ p.1) ∧
        eh.Pairwise (fun p q => p.1 < q.1) := by
  intro t evs hth
  induction hth with
  | @done t =>
      intro ht _
      refine ⟨t, [], AfterCtl.done, ht, Thread.done t, ?_, List.Pairwise.nil⟩
      intro p
      constructor
      · intro hp
        cases hp
      · intro hp
        cases hp.1
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
      intro ht hpair
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            have hdm0 : dm = 0 := hDom _ dm hdm
            subst hdm0
            have hsucc : BInvD hw {{t.atJoin (M0.code p0).joinAt with pc := 0} with
                owed := some ⟨Instr.jump 0, t.view (Instr.jump 0),
                t.touchOf {t.atJoin (M0.code p0).joinAt with pc := 0} (Instr.jump 0),
                hw.timingCell 0, w, false⟩} :=
              bInvD_silent_jump (bInvD_atJoin ht (M0.code p0).joinAt) hpc1 rfl
            obtain ⟨u, eh, hAfter, hB, hThread, hchar, hpairEh⟩ := ih hsucc hpair
            exact ⟨u, eh, AfterCtl.silent (hown := hown) (hins := hins) (hs := Silent.jump 0)
              (hdm := hdm) (hsub := hsub) hAfter, hB, hThread, hchar, hpairEh⟩
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
      intro ht hpair
      by_cases hi : i < N
      · obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
        · subst rins
          have ht'eq : t' = (t.atJoin (M0.code p0).joinAt).next := by
            cases hem with
            | send q0 p0 lb ch rel auth ai hA => rfl
          have hpcj : (t.atJoin (M0.code p0).joinAt).pc = 0 := hpc1
          have hsucc : BInvD hw {(t.atJoin (M0.code p0).joinAt).next with
              owed := some ⟨Instr.send 0 0 0 0 false none,
              t.view (Instr.send 0 0 0 0 false none),
              t.touchOf (t.atJoin (M0.code p0).joinAt).next
                (Instr.send 0 0 0 0 false none), hw.timingCell dm, w, false⟩} :=
            bInvD_emit_send (w := w) (bInvD_atJoin ht _) hpcj (hDom i dm hdm)
          rw [← ht'eq] at hsucc
          obtain ⟨u, eh, hAfter, hB, hThread, hchar, hpairEh⟩ :=
            ih hsucc (List.pairwise_cons.mp hpair).2
          exact ⟨u, eh, AfterCtl.emitGo (hown := hown) (hins := hins) (hem := hem)
            (hdm := hdm) (hsub := hsub) hi hAfter, hB, hThread,
            mem_iff_cons_go hi hchar, hpairEh⟩
        · rw [rins] at hem
          cases hem
      · exact ⟨t, (i, e) :: evs, AfterCtl.emitStop (hown := hown) (hins := hins) (hem := hem)
          (hdm := hdm) (hsub := hsub) hi, ht, Thread.emit dm w hown hins hem hdm hsub,
          mem_iff_cons_stop hi hpair, hpair⟩
  | @tick t p i evs hown htk hu hsub ih =>
      intro ht hpair
      by_cases hi : i < N
      · obtain ⟨u, eh, hAfter, hB, hThread, hchar, hpairEh⟩ :=
          ih (bInvD_tick ht hown htk) (List.pairwise_cons.mp hpair).2
        exact ⟨u, eh, AfterCtl.tickGo (hown := hown) (htk := htk) (hu := hu) (hsub := hsub)
          hi hAfter, hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
      · exact ⟨t, (i, Ev.tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs,
          AfterCtl.tickStop (hown := hown) (htk := htk) (hu := hu) (hsub := hsub) hi, ht,
          Thread.tick hown htk hu hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @touch t p i evs hown htk hsub ih =>
      intro ht hpair
      by_cases hi : i < N
      · obtain ⟨u, eh, hAfter, hB, hThread, hchar, hpairEh⟩ :=
          ih (bInvD_touch ht hown htk) (List.pairwise_cons.mp hpair).2
        exact ⟨u, eh, AfterCtl.touchGo (hown := hown) (htk := htk) (hsub := hsub) hi hAfter,
          hB, hThread, mem_iff_cons_go hi hchar, hpairEh⟩
      · exact ⟨t, (i, Ev.touch 0 p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs,
          AfterCtl.touchStop (hown := hown) (htk := htk) (hsub := hsub) hi, ht,
          Thread.touch hown htk hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
      intro ht hpair
      by_cases hi : i < N
      · obtain ⟨u, eh, hAfter, hB, hThread, hchar, hpairEh⟩ :=
          ih ht (List.pairwise_cons.mp hpair).2
        exact ⟨u, eh, AfterCtl.specGo (hown := hown) (hdom := hdom) (hpcEq := hpcEq)
          (hn := hn) (htrans := htrans) (hsub := hsub) hi hAfter, hB, hThread,
          mem_iff_cons_go hi hchar, hpairEh⟩
      · exact ⟨t, (i, Ev.spec 0 pc n (hw.timingCell dm) w sc ds) :: evs,
          AfterCtl.specStop (hown := hown) (hdom := hdom) (hpcEq := hpcEq) (hn := hn)
            (htrans := htrans) (hsub := hsub) hi, ht,
          Thread.spec dm hown hdom hpcEq hn htrans hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @stop t i evs dm hown hins hdom htail =>
      intro _ _
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
      intro _ _
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @answer t i m evs hsub ih =>
      intro ht hpair
      by_cases hi : i < N
      · obtain ⟨u, eh, hAfter, hB, hThread, hchar, hpairEh⟩ :=
          ih ht (List.pairwise_cons.mp hpair).2
        exact ⟨u, eh, AfterCtl.answerGo (i := i) (m := m) (hsub := hsub) hi hAfter, hB, hThread,
          mem_iff_cons_go hi hchar, hpairEh⟩
      · exact ⟨t, (i, Ev.recv 0 m) :: evs, AfterCtl.answerStop (hsub := hsub) hi, ht,
          Thread.answer hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @crash t i evs hsub ih =>
      intro ht hpair
      by_cases hi : i < N
      · obtain ⟨u, eh, hAfter, hB, hThread, hchar, hpairEh⟩ :=
          ih (bInvD_init hw 0) (List.pairwise_cons.mp hpair).2
        exact ⟨u, eh, AfterCtl.crashGo (t := t) (i := i) (hsub := hsub) hi hAfter, hB, hThread,
          mem_iff_cons_go hi hchar, hpairEh⟩
      · exact ⟨t, (i, Ev.crash) :: evs, AfterCtl.crashStop (hsub := hsub) hi, ht,
          Thread.crash hsub, mem_iff_cons_stop hi hpair, hpair⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
      rw [hcpu] at hg
      cases hg

end Gabbro.Core.Goal
