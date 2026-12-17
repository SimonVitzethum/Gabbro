module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale310Visits

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  NV:310 over B: the stale execution `x310` of `r309stale` breaks
  `AnswersCurrentB` at its store: register `4` depends on the event index `5`
  of the first answer, while the last answer taken for question `7` is the
  second answer at index `10`.
-/

/-- NV:310: a refused well-formed text breaking current answers over B. -/
theorem k3m1_nv310 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r309stale = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ¬ AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl p).outside := by
  obtain ⟨h0, hplat, -, -, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hdur : ∀ ins w v, h0.dur ins w v = 1 := fun ins w v => by simp only [hdurEq]
  have htouch : ∀ w ins t, h0.touch w ins t = 0 := fun w ins t => by simp only [htouchEq]
  have htcell : ∀ d, h0.timingCell d = 0 := fun d => by simp only [htcellEq]
  have hrows : M.rowsHold r309stale h0 := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r309stale_rowsOf hE] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hholds 7 (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hholds 3 List.mem_cons_self
    · rw [r309stale_os (M := M)]
      exact hblindH
  have hx310 : M.execsB r309stale h0 x310 := by
    refine ⟨⟨x310_wellFormed, ?_, runtime310,
      fun i l v hi => (no310_fault hi).elim,
      fun i hi => (no310_crash hi).elim,
      fun _ => mca310 (fun c => r309stale_outside c),
      fun i cell w hi => (no310_noise hi).elim,
      fun i l hi => (no310_writeBack hi).elim, ?_, rfl⟩,
      r309stale_durable_none.symm, ?_, ?_,
      fun i l v hi => (no310_fault hi).elim,
      fun i c b s g o l kk p du ly shp hi => (no310_alloc hi).elim⟩
    · funext c
      exact (r309stale_domains (M := M) c).symm
    · intro c
      by_cases hc : c = 0
      · subst hc
        refine ⟨pairs310, eventsOf310_zero, fun _ => ⟨?_, fun hne => (hne rfl).elim,
          fun j c₀ hs hj => (no310_preempt hj).elim,
          fun j c₀ hs hj => (no310_preempt hj).elim⟩,
          fun ht => absurd ht (by rw [r309stale_outside (M := M) 0]; exact Bool.false_ne_true)⟩
        exact thread310 hE hdur htouch htcell
      · refine ⟨[], eventsOf310_ne hc, fun _ => ⟨Thread.done _,
          fun _ p hp => absurd hp List.not_mem_nil,
          fun j c₀ hs hj => (no310_preempt hj).elim,
          fun j c₀ hs hj => (no310_preempt hj).elim⟩,
          fun ht => absurd ht (by rw [r309stale_outside (M := M) c]; exact Bool.false_ne_true)⟩
    · intro i c m hi
      have hlab : labelOfText r309stale 7 = 0 := r309stale_qlabel (M := M)
      have hc16 := evs310_cases hi
      rcases hc16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · simp only [tickEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [askEv310, reduceCtorEq] at h
      · simp only [tickEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [recvAEv310, Ev.recv.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨hlab.symm, (by omega : (1 : Nat) < 2 ^ 64)⟩
      · simp only [tickTEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [tickEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [recvBEv310, Ev.recv.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨hlab.symm, (by omega : (2 : Nat) < 2 ^ 64)⟩
      · simp only [tickTEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
      · simp only [accessEv310, reduceCtorEq] at h
      · simp only [tickEv310, reduceCtorEq] at h
      · simp only [touchEv310, reduceCtorEq] at h
    · intro i hh e a d hi ho
      obtain ⟨-, -, -, -, hctx, -⟩ := access310_cases hi
      rw [hctx, r309stale_outside (M := M) 0] at ho
      cases ho
  refine ⟨r309stale, h0, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r309stale_wellFormed, hrows, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  intro hcur
  have hinstr5 : (M.code r309stale).instr (tB5 (M := M)).pc =
      some (.store 0 5 4 .rlx 0 8 none) := by
    rw [tB5_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((6 : Nat) = 1) by omega,
      show ¬ ((6 : Nat) = 2) by omega, show ¬ ((6 : Nat) = 3) by omega,
      show ¬ ((6 : Nat) = 4) by omega, show ¬ ((6 : Nat) = 5) by omega]
  have hemitsStore : Emits x310 h0 (fun ins' => h0.dur ins' 0
        ((tB5 (M := M)).view ins')) 0 13
      (tB5 (M := M))
      (.store 0 5 4 .rlx 0 8 none) accessEv310 (tB6 (M := M)) := by
    have h0e := Emits.store (x := x310) (hw := h0)
      (dur := fun ins' => h0.dur ins' 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view ins'))
      (c := 0) (i := 13) (k := 0) (off := 5) (v := 4) (order := .rlx) (ty := 0) (width := 8)
      (auth := none) (ai := none) (t := (tB5 (M := M)).atJoin (M.code r309stale).joinAt) rfl
    rw [show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).cap 0) = ⟨0, 0, false⟩ from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).addr 0 5) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).reg 4) = 1 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 4) = 0 from tB5_lab4,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 5) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).capLab 0) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab) = 0 from rfl,
      show (h0.dur (.store 0 5 4 .rlx 0 8 none) 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view (.store 0 5 4 .rlx 0 8 none))) = 1
        from hdur _ _ _] at h0e
    simp only [joinLabel, Nat.or_zero] at h0e
    exact h0e
  have hdeps : (((shB5 (M := M)).at (tB5 (M := M)).pc).deps (.store 0 5 4 .rlx 0 8 none)
      (fun m => (((tB5 (M := M)).msg m).map Prod.fst).toList)) = [5] := by
    obtain ⟨h4, h5, hcap, hctl, -⟩ := shB5_facts (M := M)
    simp only [Shadow.deps, Instr.effect, Shadow.inAns, Instr.flow, Shadow.at,
      Shadow.ctlAns, h4, h5, hcap, hctl, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, if_true,
      Option.toList_none]
  have hvisits := shadowVisits310 hE hdur htouch htcell
  have hres : (5 : Nat) = x310.size + 1 ∨
      ∃ c' msg, x310.event 5 = some (.recv c' msg) ∧
        ((shB5 (M := M)).taken msg.qid) = some 5 :=
    hcur.1 x310 hx310 0 pairs310 (tB5 (M := M)) (shB5 (M := M)) 13
      accessEv310 [(14, tickEv310), (15, touchEv310)] (.store 0 5 4 .rlx 0 8 none) 0
      (tB6 (M := M)) (r309stale_outside (M := M) 0) eventsOf310_zero
      hvisits tB5_owed hinstr5 hemitsStore 5
      (by rw [hdeps]; exact List.mem_cons_self)
  rcases hres with h | ⟨c', msg, hev, htaken⟩
  · have hsize : x310.size = 16 := rfl
    omega
  · rw [show x310.event 5 = some recvAEv310 from rfl] at hev
    simp only [recvAEv310, Ev.recv.injEq, Option.some.injEq] at hev
    obtain ⟨-, hmsg⟩ := hev
    rw [← hmsg] at htaken
    dsimp only at htaken
    obtain ⟨-, -, -, -, htaken10⟩ := shB5_facts (M := M)
    rw [htaken10] at htaken
    simp only [Option.some.injEq] at htaken
    omega

end Gabbro.Core.Goal.M1.RefNamed
