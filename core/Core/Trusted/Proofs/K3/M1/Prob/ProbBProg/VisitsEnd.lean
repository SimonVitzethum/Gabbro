module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBProg.CtlEq
public import Core.Trusted.Proofs.K3.M1.Prob.ProbBProg.TransientRel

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


/-- The end-followed-by-crash property passes to a tail whose head is no crash. -/
theorem end_property_tail {a : Nat × Ev} {evs : List (Nat × Ev)} (ha : a.2 ≠ .crash)
    (hEnd : ∀ p ∈ a :: evs, ∀ shp, p.2 = .endCtx 0 shp →
      ∃ q ∈ a :: evs, p.1 < q.1 ∧ q.2 = .crash) :
    ∀ p ∈ evs, ∀ shp, p.2 = .endCtx 0 shp → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash := by
  intro p hp shp hpEnd
  obtain ⟨q, hqmem, hqgt, hqcrash⟩ := hEnd p (List.mem_cons_of_mem _ hp) shp hpEnd
  refine ⟨q, ?_, hqgt, hqcrash⟩
  rcases List.mem_cons.mp hqmem with rfl | hq
  · exact absurd hqcrash ha
  · exact hq

/-- The end-followed-by-crash property passes a crash head in index order. -/
theorem end_property_tail_crash {i : Nat} {evs : List (Nat × Ev)}
    (hIdx : ((i, .crash) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hEnd : ∀ p ∈ (i, .crash) :: evs, ∀ shp, p.2 = .endCtx 0 shp →
      ∃ q ∈ (i, .crash) :: evs, p.1 < q.1 ∧ q.2 = .crash) :
    ∀ p ∈ evs, ∀ shp, p.2 = .endCtx 0 shp → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash := by
  intro p hp shp hpEnd
  obtain ⟨q, hqmem, hqgt, hqcrash⟩ := hEnd p (List.mem_cons_of_mem _ hp) shp hpEnd
  refine ⟨q, ?_, hqgt, hqcrash⟩
  rcases List.mem_cons.mp hqmem with rfl | hq
  · have hilt := (List.pairwise_cons.mp hIdx).1 p hp
    change i < p.1 at hilt
    change p.1 < i at hqgt
    omega
  · exact hq

/-- The thread of context `0` is a visit to its end control, with the potential
    bound of `VisitsEnd`. -/
theorem thread_exists_visits_end {x : Execution} {code : Code} {hw : Hw}
    {Inv : Execution → TCtl → Prop} {pot : TCtl → Nat} {Bad : Prop}
    (hc : hw.cpuFaults = false) (hinit : Inv x (TCtl.init code 0))
    (hInvCtl : ∀ {a b : TCtl}, CtlRelT a b → Inv x a → Inv x b)
    (hRelTJoin : ∀ {a t : TCtl}, CtlRelT a t → Inv x a → Inv x t →
        CtlRelT a (t.atJoin code.joinAt))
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
          ticksOf ((i, e) :: evs) = ticksOf evs ∧ e ≠ .crash)
    (htickInvPot : ∀ {t : TCtl} {p : Pending}, t.owed = some p → p.ticked = false →
        Inv x t → Inv x { t with owed := some { p with ticked := true } } ∧
          pot t = pot { t with owed := some { p with ticked := true } } + 1)
    (htouchInvPot : ∀ {t : TCtl} {p : Pending}, t.owed = some p → p.ticked = true →
        Inv x t → Inv x { t with owed := none } ∧ pot { t with owed := none } = pot t)
    (hemitConv : ∀ {t t0 t' ins i e w}, CtlRelT t0 t → Inv x t → Inv x t0 →
        Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i t ins e t' →
        code.instr t.pc = some ins →
        ∃ t'', Emits x hw (fun ins' => hw.dur ins' w (t0.view ins')) 0 i t0 ins e t'' ∧
          CtlRelT t'' t')
    (hemitConvT : ∀ {s s0 t' ins i e w}, CtlRelT s0 s →
        Emits x hw (fun ins' => hw.dur ins' w (s.view ins')) 0 i s ins e t' →
        code.instr s.pc = some ins →
        ∃ s'', Emits x hw (fun ins' => hw.dur ins' w (s0.view ins')) 0 i s0 ins e s'' ∧
          CtlRelT s'' t')
    (hclock : ∀ pc r, code.instr pc ≠ some (.clock r))
    (hload : ∀ pc r k off o ty w, code.instr pc ≠ some (.load r k off o ty w))
    (halloc : ∀ pc k s l kd p la ex, code.instr pc ≠ some (.alloc k s l kd p la ex))
    (hallocS : ∀ pc k st s l kd p la ex, code.instr pc ≠ some (.allocS k st s l kd p la ex))
    (hallocP : ∀ pc k st pg l p, code.instr pc ≠ some (.allocP k st pg l p))
    (hpass : ∀ {pc ins}, code.instr pc = some ins → ins.passable = false) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x code hw 0 t evs →
      ∀ {t0 : TCtl}, CtlRelT t0 t → Inv x t0 →
        evs.Pairwise (fun p q => p.1 < q.1) →
        (∀ p ∈ evs, ∀ shp, p.2 = .endCtx 0 shp → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash) →
        ∃ u, Visits x code hw 0 t0 evs u [] ∧ Inv x u ∧
          ((∀ p ∈ evs, p.2 ≠ .crash) → ticksOf evs + pot u ≤ pot t0 ∨ Bad) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro t0 _ ht _ _
    refine ⟨t0, Visits.here (Thread.done t0), ht, fun _ => Or.inl ?_⟩
    simp only [ticksOf, List.filter_nil, List.length_nil, Nat.zero_add]
    exact le_rfl
  | @silent t t' ins evs dm w hown hinstr hs hdm _ ih =>
    intro t0 heq ht hIdx hEnd
    have hpc : t0.pc = t.pc := heq.1.1
    have hreg : t0.reg = t.reg := heq.1.2.1
    have howned : t0.owed = t.owed := heq.1.2.2.2.2.2.2
    have htT : Inv x t := hInvCtl heq ht
    obtain ⟨hInvSucc, hPotSucc⟩ := hsilentInvPot hown hinstr hs htT
    obtain ⟨t'', hsil0, hRelSucc⟩ :=
      silent_ctlRelT (hRelTJoin heq ht htT) (hnotpick hinstr) hs
    have hRelSuccOwed : CtlRelT { t'' with owed := some ⟨ins, t0.view ins,
        t0.touchOf t'' ins, hw.timingCell dm, w, false⟩ }
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } := by
      have hpend : (⟨ins, t0.view ins, t0.touchOf t'' ins, hw.timingCell dm, w,
          false⟩ : Pending) = ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w,
          false⟩ := by
        simp only [Pending.mk.injEq]
        exact ⟨trivial, view_eq_of_ctlEqCore heq.1 ins,
          touchOf_eq_of_ctlEqCore heq.1 hRelSucc.1 ins, trivial, trivial, trivial⟩
      refine ⟨⟨hRelSucc.1.1, hRelSucc.1.2.1, hRelSucc.1.2.2.1, hRelSucc.1.2.2.2.1,
        hRelSucc.1.2.2.2.2.1, hRelSucc.1.2.2.2.2.2.1, ?_⟩, hRelSucc.2.1,
        hRelSucc.2.2.1, hRelSucc.2.2.2⟩
      rw [hpend]
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih hRelSuccOwed
      (hInvCtl (ctlRelT_symm hRelSuccOwed) hInvSucc) hIdx hEnd
    refine ⟨u, Visits.silent dm w (by rw [howned]; exact hown)
      (by rw [hpc]; exact hinstr) hsil0 hdm hvis, huInv, fun hnc => ?_⟩
    have hpot0 : pot t0 = pot t := hPotCtl heq.1
    have hpots : pot { t'' with owed := some ⟨ins, t0.view ins, t0.touchOf t'' ins,
        hw.timingCell dm, w, false⟩ } =
        pot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } := hPotCtl hRelSuccOwed.1
    rcases hpotcond hnc with hle | hBad
    · rcases hPotSucc with hle2 | hBad2
      · exact Or.inl (by omega)
      · exact Or.inr hBad2
    · exact Or.inr hBad
  | @emit t t' ins i e evs dm w hown hinstr hem hdm _ ih =>
    intro t0 heq ht hIdx hEnd
    have hpc : t0.pc = t.pc := heq.1.1
    have hreg : t0.reg = t.reg := heq.1.2.1
    have howned : t0.owed = t.owed := heq.1.2.2.2.2.2.2
    have htT : Inv x t := hInvCtl heq ht
    obtain ⟨hInvSucc, hPotSucc, hTickEq, heNe⟩ := hemitInvPotTick hown hinstr hem htT
    have hinstrAt : code.instr (t.atJoin code.joinAt).pc = some ins := hinstr
    obtain ⟨t'', hem0, hRelSucc⟩ :=
      hemitConv (hRelTJoin heq ht htT) (hInvCtl (hRelTJoin heq ht htT) ht) ht hem hinstrAt
    have hRelSuccOwed : CtlRelT { t'' with owed := some ⟨ins, t0.view ins,
        t0.touchOf t'' ins, hw.timingCell dm, w, false⟩ }
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } := by
      have hpend : (⟨ins, t0.view ins, t0.touchOf t'' ins, hw.timingCell dm, w,
          false⟩ : Pending) = ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w,
          false⟩ := by
        simp only [Pending.mk.injEq]
        exact ⟨trivial, view_eq_of_ctlEqCore heq.1 ins,
          touchOf_eq_of_ctlEqCore heq.1 hRelSucc.1 ins, trivial, trivial, trivial⟩
      refine ⟨⟨hRelSucc.1.1, hRelSucc.1.2.1, hRelSucc.1.2.2.1, hRelSucc.1.2.2.2.1,
        hRelSucc.1.2.2.2.2.1, hRelSucc.1.2.2.2.2.2.1, ?_⟩, hRelSucc.2.1,
        hRelSucc.2.2.1, hRelSucc.2.2.2⟩
      rw [hpend]
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih hRelSuccOwed
      (hInvCtl (ctlRelT_symm hRelSuccOwed) hInvSucc) (List.pairwise_cons.mp hIdx).2
      (end_property_tail heNe hEnd)
    refine ⟨u, Visits.emit dm w (by rw [howned]; exact hown)
      (by rw [hpc]; exact hinstr) hem0 hdm hvis, huInv, fun hnc => ?_⟩
    have hpot0 : pot t0 = pot t := hPotCtl heq.1
    have hpots : pot { t'' with owed := some ⟨ins, t0.view ins, t0.touchOf t'' ins,
        hw.timingCell dm, w, false⟩ } =
        pot { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } := hPotCtl hRelSuccOwed.1
    rcases hpotcond (fun p hp => hnc p (List.mem_cons_of_mem _ hp)) with hle | hBad
    · rcases hPotSucc with hle2 | hBad2
      · refine Or.inl ?_
        rw [hTickEq]
        omega
      · exact Or.inr hBad2
    · exact Or.inr hBad
  | @tick t p i evs hown htk huarch _ ih =>
    intro t0 heq ht hIdx hEnd
    have hpc : t0.pc = t.pc := heq.1.1
    have hreg : t0.reg = t.reg := heq.1.2.1
    have hcap : t0.cap = t.cap := heq.1.2.2.1
    have hmsg : t0.msg = t.msg := heq.1.2.2.2.1
    have hcapLab : t0.capLab = t.capLab := heq.1.2.2.2.2.1
    have hrel : t0.rel = t.rel := heq.1.2.2.2.2.2.1
    have howned : t0.owed = t.owed := heq.1.2.2.2.2.2.2
    have htT : Inv x t := hInvCtl heq ht
    obtain ⟨hInvSucc, hPotSucc⟩ := htickInvPot hown htk htT
    have hown0 : t0.owed = some p := by rw [howned]; exact hown
    have hRelSucc : CtlRelT { t0 with owed := some { p with ticked := true } }
        { t with owed := some { p with ticked := true } } :=
      ⟨⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, rfl⟩, heq.2.1, heq.2.2.1, heq.2.2.2⟩
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih hRelSucc
      (hInvCtl (ctlRelT_symm hRelSucc) hInvSucc) (List.pairwise_cons.mp hIdx).2
      (end_property_tail (by intro hh; cases hh) hEnd)
    refine ⟨u, Visits.tick hown0 htk huarch hvis, huInv, fun hnc => ?_⟩
    have hpot0 : pot t0 = pot t := hPotCtl heq.1
    have hpots : pot { t0 with owed := some { p with ticked := true } } =
        pot { t with owed := some { p with ticked := true } } := hPotCtl hRelSucc.1
    rcases hpotcond (fun p hp => hnc p (List.mem_cons_of_mem _ hp)) with hle | hBad
    · refine Or.inl ?_
      rw [ticksOf_cons_tick]
      omega
    · exact Or.inr hBad
  | @touch t p i evs hown htk _ ih =>
    intro t0 heq ht hIdx hEnd
    have hpc : t0.pc = t.pc := heq.1.1
    have hreg : t0.reg = t.reg := heq.1.2.1
    have hcap : t0.cap = t.cap := heq.1.2.2.1
    have hmsg : t0.msg = t.msg := heq.1.2.2.2.1
    have hcapLab : t0.capLab = t.capLab := heq.1.2.2.2.2.1
    have hrel : t0.rel = t.rel := heq.1.2.2.2.2.2.1
    have howned : t0.owed = t.owed := heq.1.2.2.2.2.2.2
    have htT : Inv x t := hInvCtl heq ht
    obtain ⟨hInvSucc, hPotSucc⟩ := htouchInvPot hown htk htT
    have hown0 : t0.owed = some p := by rw [howned]; exact hown
    have hRelSucc : CtlRelT { t0 with owed := none } { t with owed := none } :=
      ⟨⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, rfl⟩, heq.2.1, heq.2.2.1, heq.2.2.2⟩
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih hRelSucc
      (hInvCtl (ctlRelT_symm hRelSucc) hInvSucc) (List.pairwise_cons.mp hIdx).2
      (end_property_tail (by intro hh; cases hh) hEnd)
    refine ⟨u, Visits.touch hown0 htk hvis, huInv, fun hnc => ?_⟩
    have hpot0 : pot t0 = pot t := hPotCtl heq.1
    have hpots : pot { t0 with owed := none } = pot { t with owed := none } :=
      hPotCtl hRelSucc.1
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
    have hpc : t0.pc = t.pc := heq.1.1
    have howned : t0.owed = t.owed := heq.1.2.2.2.2.2.2
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih heq ht (List.pairwise_cons.mp hIdx).2
      (end_property_tail (by intro hh; cases hh) hEnd)
    refine ⟨u, Visits.spec dm (by rw [howned]; exact hown) hdom
      (hpcEq.trans hpc.symm) hn
      (transientB_ctlRelT hnotpick hclock hload halloc hallocS hallocP hpass hemitConvT
        htrans ⟨⟨rfl, heq.1.2⟩, heq.2⟩) hvis, huInv, fun hnc => ?_⟩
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
    obtain ⟨q, hqmem, -, hqcrash⟩ := hEnd _ List.mem_cons_self _ rfl
    rcases List.mem_cons.mp hqmem with rfl | hq
    · cases hqcrash
    · obtain (⟨m, hm⟩ | hm | hm) := htail.1 q hq <;> rw [hm] at hqcrash <;> cases hqcrash
  | @stopCrash t i k evs rest dm hown hinstr hdom htail _ ih =>
    intro t0 heq ht hIdx hEnd
    have hpc : t0.pc = t.pc := heq.1.1
    have howned : t0.owed = t.owed := heq.1.2.2.2.2.2.2
    have hIdxCrash : ((k, .crash) :: rest).Pairwise (fun p q => p.1 < q.1) :=
      (List.pairwise_cons.mp hIdx).2.sublist (List.sublist_append_right _ _)
    have hIdxRest : rest.Pairwise (fun p q => p.1 < q.1) :=
      (List.pairwise_cons.mp hIdxCrash).2
    have hEndRest : ∀ p ∈ rest, ∀ shp, p.2 = .endCtx 0 shp →
        ∃ q ∈ rest, p.1 < q.1 ∧ q.2 = .crash := by
      intro p hp shp hpEnd
      obtain ⟨q, hqmem, hqgt, hqcrash⟩ := hEnd p
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ hp))) shp hpEnd
      refine ⟨q, ?_, hqgt, hqcrash⟩
      rcases List.mem_cons.mp hqmem with rfl | hq2
      · cases hqcrash
      · rcases List.mem_append.mp hq2 with hq3 | hq3
        · obtain (⟨m, hm⟩ | hm | hm) := htail.1 q hq3 <;> rw [hm] at hqcrash <;>
            cases hqcrash
        · rcases List.mem_cons.mp hq3 with rfl | hq4
          · have hklt := (List.pairwise_cons.mp hIdxCrash).1 p hp
            change k < p.1 at hklt
            change p.1 < k at hqgt
            omega
          · exact hq4
    obtain ⟨u, hvis, huInv, -⟩ := ih ctlRelT_init hinit hIdxRest hEndRest
    have htail0 : StopTail x hw 0 dm t0 evs := by
      refine ⟨?_, htail.2.1, htail.2.2⟩
      intro p hp
      rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm
      · exact Or.inl ⟨m, hm⟩
      · exact Or.inr (Or.inl (by rw [hm, view_eq_of_ctlEqCore heq.1]))
      · exact Or.inr (Or.inr (by rw [hm, touchOf_eq_of_ctlEqCore heq.1 heq.1]))
    have hctlLabEq : (t0.atJoin code.joinAt).ctlLab = (t.atJoin code.joinAt).ctlLab := by
      apply ctlLab_eq_of_ctlRelT
      obtain ⟨hcore, hlab, hmsgLab, l, la, lb, ha, hb, hla, hlb⟩ := heq
      refine ⟨hcore, hlab, hmsgLab, l.filter (fun e => code.joinAt e.2 != some t0.pc),
        la.filter (fun e => code.joinAt e.2 != some t0.pc),
        lb.filter (fun e => code.joinAt e.2 != some t0.pc), ?_, ?_, ?_, ?_⟩
      · show (t0.atJoin code.joinAt).ctl =
          l.filter (fun e => code.joinAt e.2 != some t0.pc) ++
            la.filter (fun e => code.joinAt e.2 != some t0.pc)
        simp only [TCtl.atJoin, ha, List.filter_append]
      · show (t.atJoin code.joinAt).ctl =
          l.filter (fun e => code.joinAt e.2 != some t0.pc) ++
            lb.filter (fun e => code.joinAt e.2 != some t0.pc)
        simp only [TCtl.atJoin, hb, List.filter_append, ← hpc]
      · intro e he
        exact hla e (List.mem_filter.mp he).1
      · intro e he
        exact hlb e (List.mem_filter.mp he).1
    rw [← hctlLabEq]
    refine ⟨u, Visits.stopCrash dm (by rw [howned]; exact hown)
      (by rw [hpc]; exact hinstr) hdom htail0 hvis, huInv, fun hnc => ?_⟩
    exact (hnc (k, .crash) (List.mem_cons_of_mem _
      (List.mem_append_right _ List.mem_cons_self)) rfl).elim
  | @answer t i m evs _ ih =>
    intro t0 heq ht hIdx hEnd
    obtain ⟨u, hvis, huInv, hpotcond⟩ := ih heq ht (List.pairwise_cons.mp hIdx).2
      (end_property_tail (by intro hh; cases hh) hEnd)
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
    intro t0 _ _ hIdx hEnd
    obtain ⟨u, hvis, huInv, -⟩ := ih ctlRelT_init hinit (List.pairwise_cons.mp hIdx).2
      (end_property_tail_crash hIdx hEnd)
    refine ⟨u, Visits.crash hvis, huInv, fun hnc => ?_⟩
    exact (hnc (i, .crash) List.mem_cons_self rfl).elim
  | @glitch t i r v hh evs hg hown _ ih =>
    intro _ _ _ _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.ProbB
