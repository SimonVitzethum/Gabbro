module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBProg.CtlEq

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The end control of a thread, read as visits (assignment K3-W8, continuation r5):
  by induction on the `Thread` derivation, a thread from a control that agrees with
  the starting control on the fields of `CtlEqCore` is a `Visits` to an end control
  keeping the invariant, and on a crash-free thread the ticks spent plus the
  remaining potential do not exceed the starting potential (or the exceptional
  predicate `Bad` of the program holds). The hypotheses are the invariant and
  potential steps of the program (over its instruction table), the transport of an
  emitting step across `CtlEqCore`, and the transport of a transient run; a silent
  step transports by `silent_ctlEqCore`. A plain end of the thread is excluded by
  the hypothesis that every end in the event list is followed by a crash in it.
-/

/-- The thread of context `0` is a visit to its end control, with the potential
    bound of `VisitsEnd`. -/
theorem thread_exists_visits_end {x : Execution} {code : Code} {hw : Hw}
    {Inv : Execution → TCtl → Prop} {pot : TCtl → Nat} {Bad : Prop}
    (hc : hw.cpuFaults = false) (hinit : Inv x (TCtl.init code 0))
    (hInvCtl : ∀ {a b : TCtl}, CtlEqCore a b → Inv x a → Inv x b)
    (hPotCtl : ∀ {a b : TCtl}, CtlEqCore a b → pot a = pot b)
    (hnotpick : ∀ {pc ins}, code.instr pc = some ins → ∀ k i, ins ≠ .pick k i)
    (hsilentInvPot : ∀ {t t' ins evs dm w}, t.owed = none →
        code.instr t.pc = some ins →
        Silent x hw.hash 0 (nextIndex x evs) (t.atJoin code.joinAt) ins t' → Inv x t →
        Inv x { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } ∧
          (pot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ } ≤ pot t ∨ Bad))
    (hemitInvPotTick : ∀ {t t' ins i e evs dm w}, t.owed = none →
        code.instr t.pc = some ins →
        Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i
          (t.atJoin code.joinAt) ins e t' → Inv x t →
        Inv x { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } ∧
          (pot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ } ≤ pot t ∨ Bad) ∧
          ticksOf ((i, e) :: evs) = ticksOf evs)
    (htickInvPot : ∀ {t : TCtl} {p : Pending}, t.owed = some p → p.ticked = false →
        Inv x t → Inv x { t with owed := some { p with ticked := true } } ∧
          pot t = pot { t with owed := some { p with ticked := true } } + 1)
    (htouchInvPot : ∀ {t : TCtl} {p : Pending}, t.owed = some p → p.ticked = true →
        Inv x t → Inv x { t with owed := none } ∧ pot { t with owed := none } = pot t)
    (hemitConv : ∀ {t t0 t' ins i e w}, CtlEqCore t0 t →
        Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i t ins e t' →
        code.instr t.pc = some ins →
        ∃ t'', Emits x hw (fun ins' => hw.dur ins' w (t0.view ins')) 0 i t0 ins e t'' ∧
          CtlEqCore t'' t')
    (hspecConv : ∀ {t t0 i pc n w ds sc dm}, CtlEqCore t0 t →
        TransientB x code hw 0 i [] [] n { t with pc := pc }
          (x.uarchAt i (hw.timingCell dm)) w ds sc →
        TransientB x code hw 0 i [] [] n { t0 with pc := pc }
          (x.uarchAt i (hw.timingCell dm)) w ds sc) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x code hw 0 t evs →
      ∀ {t0 : TCtl}, CtlEqCore t0 t → Inv x t0 →
        evs.Pairwise (fun p q => p.1 < q.1) →
        (∀ p ∈ evs, p.2 = .endCtx 0 → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash) →
        ∃ u, Visits x code hw 0 t0 evs u [] ∧ Inv x u ∧
          ((∀ p ∈ evs, p.2 ≠ .crash) → ticksOf evs + pot u ≤ pot t0 ∨ Bad) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro t0 _ ht _ _
    refine ⟨t0, Visits.here (Thread.done t0), ht, fun _ => Or.inl ?_⟩
    simp only [ticksOf, List.filter_nil, List.length_nil, Nat.zero_add]
  | @silent t t' ins evs dm w hown hinstr hs hdm _ ih =>
    intro t0 heq ht hIdx hEnd
    obtain ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, howned⟩ := heq
    have htT : Inv x t := hInvCtl heq ht
    obtain ⟨hInvSucc, hPotSucc⟩ := hsilentInvPot hown hinstr hs htT
    obtain ⟨t'', hsil0, heqSucc⟩ :=
      silent_ctlEqCore (ctlEqCore_atJoin heq) (hnotpick hinstr) hs
    have hCtlSucc : CtlEqCore { t'' with owed := some ⟨ins, t0.view ins,
        t0.touchOf t'' ins, hw.timingCell dm, w, false⟩ }
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } := by
      refine ⟨heqSucc.1, heqSucc.2.1, heqSucc.2.2.1, heqSucc.2.2.2.1,
        heqSucc.2.2.2.2.1, heqSucc.2.2.2.2.2.1, ?_⟩
      have hpend : (⟨ins, t0.view ins, t0.touchOf t'' ins, hw.timingCell dm, w,
          false⟩ : Pending) = ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w,
          false⟩ := by
        simp only [Pending.mk.injEq]
        exact ⟨rfl, view_eq_of_ctlEqCore heq ins,
          touchOf_eq_of_ctlEqCore heq heqSucc ins, rfl, rfl, rfl⟩
      rw [hpend]
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih hCtlSucc
      (hInvCtl (ctlEqCore_symm hCtlSucc) hInvSucc) (List.pairwise_cons.mp hIdx).2
      (fun p hp => hEnd p (List.mem_cons_of_mem _ hp))
    refine ⟨u, Visits.silent dm w (by rw [howned]; exact hown)
      (by rw [hpc]; exact hinstr) hsil0 hdm hvis, huInv, fun hnc => ?_⟩
    have hpot0 : pot t0 = pot t := hPotCtl heq
    have hpots : pot { t'' with owed := some ⟨ins, t0.view ins, t0.touchOf t'' ins,
        hw.timingCell dm, w, false⟩ } =
        pot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } := hPotCtl hCtlSucc
    rcases hpotcond (fun p hp => hnc p (List.mem_cons_of_mem _ hp)) with hle | hBad
    · rcases hPotSucc with hle2 | hBad2
      · exact Or.inl (by omega)
      · exact Or.inr hBad2
    · exact Or.inr hBad
  | @emit t t' ins i e evs dm w hown hinstr hem hdm _ ih =>
    intro t0 heq ht hIdx hEnd
    obtain ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, howned⟩ := heq
    have htT : Inv x t := hInvCtl heq ht
    obtain ⟨hInvSucc, hPotSucc, hTickEq⟩ := hemitInvPotTick hown hinstr hem htT
    have hinstrAt : code.instr (t.atJoin code.joinAt).pc = some ins := hinstr
    obtain ⟨t'', hem0, heqSucc⟩ :=
      hemitConv (t := t.atJoin code.joinAt) (ctlEqCore_atJoin heq) hem hinstrAt
    have hCtlSucc : CtlEqCore { t'' with owed := some ⟨ins, t0.view ins,
        t0.touchOf t'' ins, hw.timingCell dm, w, false⟩ }
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } := by
      refine ⟨heqSucc.1, heqSucc.2.1, heqSucc.2.2.1, heqSucc.2.2.2.1,
        heqSucc.2.2.2.2.1, heqSucc.2.2.2.2.2.1, ?_⟩
      have hpend : (⟨ins, t0.view ins, t0.touchOf t'' ins, hw.timingCell dm, w,
          false⟩ : Pending) = ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w,
          false⟩ := by
        simp only [Pending.mk.injEq]
        exact ⟨rfl, view_eq_of_ctlEqCore heq ins,
          touchOf_eq_of_ctlEqCore heq heqSucc ins, rfl, rfl, rfl⟩
      rw [hpend]
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih hCtlSucc
      (hInvCtl (ctlEqCore_symm hCtlSucc) hInvSucc) (List.pairwise_cons.mp hIdx).2
      (fun p hp => hEnd p (List.mem_cons_of_mem _ hp))
    refine ⟨u, Visits.emit dm w (by rw [howned]; exact hown)
      (by rw [hpc]; exact hinstr) hem0 hdm hvis, huInv, fun hnc => ?_⟩
    have hpot0 : pot t0 = pot t := hPotCtl heq
    have hpots : pot { t'' with owed := some ⟨ins, t0.view ins, t0.touchOf t'' ins,
        hw.timingCell dm, w, false⟩ } =
        pot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } := hPotCtl hCtlSucc
    rcases hpotcond (fun p hp => hnc p (List.mem_cons_of_mem _ hp)) with hle | hBad
    · rcases hPotSucc with hle2 | hBad2
      · refine Or.inl ?_
        rw [hTickEq]
        omega
      · exact Or.inr hBad2
    · exact Or.inr hBad
  | @tick t p i evs hown htk huarch _ ih =>
    intro t0 heq ht hIdx hEnd
    obtain ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, howned⟩ := heq
    have htT : Inv x t := hInvCtl heq ht
    obtain ⟨hInvSucc, hPotSucc⟩ := htickInvPot hown htk htT
    have hown0 : t0.owed = some p := by rw [howned]; exact hown
    have hCtlSucc : CtlEqCore { t0 with owed := some { p with ticked := true } }
        { t with owed := some { p with ticked := true } } :=
      ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, rfl⟩
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih hCtlSucc
      (hInvCtl (ctlEqCore_symm hCtlSucc) hInvSucc) (List.pairwise_cons.mp hIdx).2
      (fun p hp => hEnd p (List.mem_cons_of_mem _ hp))
    refine ⟨u, Visits.tick hown0 htk huarch hvis, huInv, fun hnc => ?_⟩
    have hpot0 : pot t0 = pot t := hPotCtl heq
    have hpots : pot { t0 with owed := some { p with ticked := true } } =
        pot { t with owed := some { p with ticked := true } } := hPotCtl hCtlSucc
    rcases hpotcond (fun p hp => hnc p (List.mem_cons_of_mem _ hp)) with hle | hBad
    · refine Or.inl ?_
      rw [ticksOf_cons_tick]
      omega
    · exact Or.inr hBad
  | @touch t p i evs hown htk _ ih =>
    intro t0 heq ht hIdx hEnd
    obtain ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, howned⟩ := heq
    have htT : Inv x t := hInvCtl heq ht
    obtain ⟨hInvSucc, hPotSucc⟩ := htouchInvPot hown htk htT
    have hown0 : t0.owed = some p := by rw [howned]; exact hown
    have hCtlSucc : CtlEqCore { t0 with owed := none } { t with owed := none } :=
      ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, rfl⟩
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih hCtlSucc
      (hInvCtl (ctlEqCore_symm hCtlSucc) hInvSucc) (List.pairwise_cons.mp hIdx).2
      (fun p hp => hEnd p (List.mem_cons_of_mem _ hp))
    refine ⟨u, Visits.touch hown0 htk hvis, huInv, fun hnc => ?_⟩
    have hpot0 : pot t0 = pot t := hPotCtl heq
    have hpots : pot { t0 with owed := none } = pot { t with owed := none } :=
      hPotCtl hCtlSucc
    rcases hpotcond (fun p hp => hnc p (List.mem_cons_of_mem _ hp)) with hle | hBad
    · refine Or.inl ?_
      have hnt : ticksOf ((i, .touch 0 p.cell
          (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) = ticksOf evs := by
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      rw [hnt]
      omega
    · exact Or.inr hBad
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans _ ih =>
    intro t0 heq ht hIdx hEnd
    obtain ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, howned⟩ := heq
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih heq ht (List.pairwise_cons.mp hIdx).2
      (fun p hp => hEnd p (List.mem_cons_of_mem _ hp))
    refine ⟨u, Visits.spec dm (by rw [howned]; exact hown) hdom
      (hpcEq.trans hpc.symm) hn (hspecConv heq htrans) hvis, huInv, fun hnc => ?_⟩
    rcases hpotcond (fun p hp => hnc p (List.mem_cons_of_mem _ hp)) with hle | hBad
    · refine Or.inl ?_
      have hnt : ticksOf ((i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs) =
          ticksOf evs := by
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      rw [hnt]
      exact hle
    · exact Or.inr hBad
  | @stop t i evs dm hown hinstr hdom htail =>
    intro t0 _ _ _ hEnd
    obtain ⟨q, hqmem, -, hqcrash⟩ := hEnd (i, .endCtx 0) List.mem_cons_self rfl
    rcases List.mem_cons.mp hqmem with rfl | hq
    · cases hqcrash
    · obtain (⟨m, hm⟩ | hm | hm) := htail.1 q hq <;> rw [hm] at hqcrash <;> cases hqcrash
  | @stopCrash t i k evs rest dm hown hinstr hdom htail _ ih =>
    intro t0 heq ht hIdx hEnd
    obtain ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, howned⟩ := heq
    have hIdxRest : rest.Pairwise (fun p q => p.1 < q.1) :=
      (List.pairwise_cons.mp
        ((List.pairwise_cons.mp hIdx).2.sublist (List.sublist_append_right _ _))).2
    have hEndRest : ∀ p ∈ rest, p.2 = .endCtx 0 →
        ∃ q ∈ rest, p.1 < q.1 ∧ q.2 = .crash := by
      intro p hp hpEnd
      obtain ⟨q, hqmem, hqgt, hqcrash⟩ := hEnd p
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ hp))) hpEnd
      refine ⟨q, ?_, hqgt, hqcrash⟩
      rcases List.mem_cons.mp hqmem with rfl | hq2
      · cases hqcrash
      · rcases List.mem_append.mp hq2 with hq3 | hq3
        · obtain (⟨m, hm⟩ | hm | hm) := htail.1 q hq3 <;> rw [hm] at hqcrash <;>
            cases hqcrash
        · rcases List.mem_cons.mp hq3 with rfl | hq4
          · have hklt : k < p.1 :=
              (List.pairwise_cons.mp hIdxRest).1 p hp
            change p.1 < k at hqgt
            omega
          · exact hq4
    obtain ⟨u, hvis, huInv, -⟩ := ih (ctlEqCore_refl _) hinit hIdxRest hEndRest
    have heqT : CtlEqCore t0 t := by
      exact ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, howned⟩
    have htail0 : StopTail x hw 0 dm t0 evs := by
      refine ⟨?_, htail.2.1, htail.2.2⟩
      intro p hp
      rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm
      · exact Or.inl ⟨m, hm⟩
      · exact Or.inr (Or.inl (by rw [hm, view_eq_of_ctlEqCore heqT]))
      · exact Or.inr (Or.inr (by rw [hm, touchOf_eq_of_ctlEqCore heqT heqT]))
    refine ⟨u, Visits.stopCrash dm (by rw [howned]; exact hown)
      (by rw [hpc]; exact hinstr) hdom htail0 hvis, huInv, fun hnc => ?_⟩
    exact (hnc (k, .crash) (List.mem_cons_of_mem _
      (List.mem_append_right _ List.mem_cons_self)) rfl).elim
  | @answer t i m evs _ ih =>
    intro t0 heq ht hIdx hEnd
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih heq ht (List.pairwise_cons.mp hIdx).2
      (fun p hp => hEnd p (List.mem_cons_of_mem _ hp))
    refine ⟨u, Visits.answer hvis, huInv, fun hnc => ?_⟩
    rcases hpotcond (fun p hp => hnc p (List.mem_cons_of_mem _ hp)) with hle | hBad
    · refine Or.inl ?_
      have hnt : ticksOf ((i, .recv 0 m) :: evs) = ticksOf evs := by
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      rw [hnt]
      exact hle
    · exact Or.inr hBad
  | @crash t i evs _ ih =>
    intro t0 _ _ _ hEnd
    obtain ⟨u, hvis, huInv, -⟩ := ih (ctlEqCore_refl _) hinit (List.pairwise_cons.mp hIdx).2
      (fun p hp => hEnd p (List.mem_cons_of_mem _ hp))
    refine ⟨u, Visits.crash hvis, huInv, fun hnc => ?_⟩
    exact (hnc (i, .crash) List.mem_cons_self rfl).elim
  | @glitch t i r v hh evs hg hown _ ih =>
    intro _ _ _ _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.ProbB
