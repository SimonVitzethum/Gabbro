module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.ExecEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The ask of `p_ends` is asked at most once per start over B (assignment K3-W8,
  continuation r4): by induction on the thread derivation with the control
  invariant of `RunsBEnds.lean`, an ask of a thread stands only at the initial
  phase or after a crash of the thread, and two asks of a thread are equal or a
  crash of the thread lies between them. Hence every execution of `p_ends` keeps
  `AskOnce`: at the unique ask of its start no ask stands before it.
-/

/-- A control at the initial address `2` under the invariant of `p_ends` owes
    nothing. -/
theorem endsInvX_owed_none_of_pc_two {x : Execution} {t : TCtl} (ht : endsInvX x t)
    (hpc2 : t.pc = pEndsD.length) : t.owed = none := by
  obtain ⟨-, -, -, -, -, -, hph⟩ := ht
  rcases hph with (⟨ho, hpc⟩ | ⟨q, ho, -, hpc⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, -, -, -⟩ |
    ⟨ho, hpc⟩ |
    ⟨q, ho, -, hpc⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, -, hpc, -, -, -⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, -, hpc, -, -, -⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, -, hpc, -, -, -⟩)
  · exact ho
  · omega
  · exact ho
  · omega
  · exact ho
  · omega
  · exact ho
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- Thread asks of `p_ends`: an ask stands only at the initial phase or after a
    crash of the thread, and two asks are equal or a thread crash lies between. -/
theorem thread_ends_ask_separated {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = pEndsD.length ∧ i = .ask 0) ∨ (pc = pEndsD.length + 1 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 2 ∧ i = .msgPayload 2 1) ∨ (pc = pEndsD.length + 3 ∧ i = .branch 2 (pEndsD.length + 5)) ∨
      (pc = pEndsD.length + 4 ∧ i = .stop) ∨ (pc = pEndsD.length + 5 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 6 ∧ i = .send 0 0 0 0 false none)
      ∨ (pc = pEndsD.length + 7 ∧ i = .jump (pEndsD.length + 5)))
    (hentry : C.entry 0 = 6)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw 0 t evs → endsInvX x t →
      evs.Pairwise (fun p q => p.1 < q.1) →
      (∀ p ∈ evs, p.2 = .ask 0 0 → (t.pc = pEndsD.length ∧ t.owed = none) ∨
        ∃ k, (k, .crash) ∈ evs ∧ k < p.1) ∧
      (∀ p ∈ evs, ∀ q ∈ evs, p.2 = .ask 0 0 → q.2 = .ask 0 0 → p.1 = q.1 ∨
        ∃ k, (k, .crash) ∈ evs ∧ ((p.1 < k ∧ k < q.1) ∨ (q.1 < k ∧ k < p.1))) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _
    refine ⟨fun p hp => (List.not_mem_nil hp).elim, fun p hp => (List.not_mem_nil hp).elim⟩
  | @silent t t' ins evs dm w hown hinstr hs hdm hsub ih =>
    intro ht hpair
    have hcontinv : endsInvX x { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } :=
      endsInvX_silent hInstr ht hown hinstr hs
    obtain ⟨ih1, ih2⟩ := ih hcontinv hpair
    have hpcne : ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } : TCtl).pc ≠ pEndsD.length :=
      endsInvX_pc_ne_two_of_owed_some hcontinv rfl
    refine ⟨?_, ?_⟩
    · intro p hp hpask
      rcases ih1 p hp hpask with hinit | ⟨k, hk, hklt⟩
      · exact absurd hinit.1 hpcne
      · exact Or.inr ⟨k, hk, hklt⟩
    · intro p hp q hq hpask hqask
      rcases ih2 p hp q hq hpask hqask with heq | ⟨k, hk, hklt⟩
      · exact Or.inl heq
      · exact Or.inr ⟨k, hk, hklt⟩
  | @emit t t' ins i e evs dm w hown hinstr hem hdm hsub ih =>
    intro ht hpair
    obtain ⟨heform, hcontinv⟩ : (_ ∨ _) ∧ endsInvX x { t' with owed := some ⟨ins,
      t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } :=
      endsInvX_emit hInstr ht hown hinstr hem
    obtain ⟨ih1, ih2⟩ := ih hcontinv (List.pairwise_cons.mp hpair).2
    have hpcne : ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } : TCtl).pc ≠ pEndsD.length :=
      endsInvX_pc_ne_two_of_owed_some hcontinv rfl
    have hheadlt : ∀ p ∈ evs, i < p.1 :=
      (List.pairwise_cons.mp hpair).1
    have ih1' : ∀ p ∈ evs, p.2 = .ask 0 0 →
        ∃ k, (k, .crash) ∈ evs ∧ k < p.1 := by
      intro p hp hpask
      rcases ih1 p hp hpask with hinit | hcr
      · exact absurd hinit.1 hpcne
      · exact hcr
    refine ⟨?_, ?_⟩
    · intro p hp hpask
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases heform with rfl | ⟨m, rfl, -, -⟩
        · exact Or.inl ⟨endsInvX_emit_ask_pc hInstr ht hown hinstr hem rfl, hown⟩
        · cases hpask
      · obtain ⟨k, hk, hklt⟩ := ih1' p hp hpask
        exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
    · intro p hp q hq hpask hqask
      rcases List.mem_cons.mp hp with rfl | hp <;>
        rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl rfl
      · obtain ⟨k, hk, hklt⟩ := ih1' q hq hqask
        exact Or.inr ⟨k, List.mem_cons_of_mem _ hk,
          Or.inl ⟨hheadlt (k, .crash) hk, hklt⟩⟩
      · obtain ⟨k, hk, hklt⟩ := ih1' p hp hpask
        exact Or.inr ⟨k, List.mem_cons_of_mem _ hk,
          Or.inr ⟨hheadlt (k, .crash) hk, hklt⟩⟩
      · rcases ih2 p hp q hq hpask hqask with heq | ⟨k, hk, hklt⟩
        · exact Or.inl heq
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
  | @tick t p i evs hown htk _ _ ih =>
    intro ht hpair
    obtain ⟨ih1, ih2⟩ := ih (endsInvX_ticked ht hown) (List.pairwise_cons.mp hpair).2
    refine ⟨?_, fun u hu v hv huask hvask => ?_⟩
    · intro q hq hqask
      rcases List.mem_cons.mp hq with rfl | hq
      · cases hqask
      · rcases ih1 q hq hqask with hinit | ⟨k, hk, hklt⟩
        · cases hinit.2
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · cases huask
      · rcases List.mem_cons.mp hv with rfl | hv
        · cases hvask
        · rcases ih2 u hu v hv huask hvask with heq | ⟨k, hk, hklt⟩
          · exact Or.inl heq
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
  | @touch t p i evs hown htk _ ih =>
    intro ht hpair
    obtain ⟨ih1, ih2⟩ := ih (endsInvX_unticked ht hown) (List.pairwise_cons.mp hpair).2
    refine ⟨?_, fun u hu v hv huask hvask => ?_⟩
    · intro q hq hqask
      rcases List.mem_cons.mp hq with rfl | hq
      · cases hqask
      · rcases ih1 q hq hqask with hinit | ⟨k, hk, hklt⟩
        · exact absurd (endsInvX_owed_none_of_pc_two ht hinit.1)
            (by rw [hown]; exact Option.some_ne_none p)
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · cases huask
      · rcases List.mem_cons.mp hv with rfl | hv
        · cases hvask
        · rcases ih2 u hu v hv huask hvask with heq | ⟨k, hk, hklt⟩
          · exact Or.inl heq
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq _ _ _ ih =>
    intro ht hpair
    obtain ⟨ih1, ih2⟩ := ih ht (List.pairwise_cons.mp hpair).2
    refine ⟨?_, fun u hu v hv huask hvask => ?_⟩
    · intro q hq hqask
      rcases List.mem_cons.mp hq with rfl | hq
      · cases hqask
      · rcases ih1 q hq hqask with hinit | ⟨k, hk, hklt⟩
        · exact Or.inl hinit
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · cases huask
      · rcases List.mem_cons.mp hv with rfl | hv
        · cases hvask
        · rcases ih2 u hu v hv huask hvask with heq | ⟨k, hk, hklt⟩
          · exact Or.inl heq
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
  | @answer t i m evs _ ih =>
    intro ht hpair
    obtain ⟨ih1, ih2⟩ := ih ht (List.pairwise_cons.mp hpair).2
    refine ⟨?_, fun u hu v hv huask hvask => ?_⟩
    · intro q hq hqask
      rcases List.mem_cons.mp hq with rfl | hq
      · cases hqask
      · rcases ih1 q hq hqask with hinit | ⟨k, hk, hklt⟩
        · exact Or.inl hinit
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · cases huask
      · rcases List.mem_cons.mp hv with rfl | hv
        · cases hvask
        · rcases ih2 u hu v hv huask hvask with heq | ⟨k, hk, hklt⟩
          · exact Or.inl heq
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain ⟨hstopforms, -, -⟩ := htail
    have hnoask : ∀ p ∈ evs, p.2 ≠ .ask 0 0 := by
      intro p hp hpask
      cases hstopforms p hp with
      | inl h =>
        obtain ⟨m, hm⟩ := h
        simp only [hpask, reduceCtorEq] at hm
      | inr h =>
        cases h with
        | inl hm =>
          simp only [hpask, reduceCtorEq] at hm
        | inr h =>
          simp only [hpask, reduceCtorEq] at h
    refine ⟨fun p hp hpask => ?_, fun p hp q hq hpask hqask => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · cases hpask
      · exact (hnoask p hp hpask).elim
    · rcases List.mem_cons.mp hp with rfl | hp
      · cases hpask
      · exact (hnoask p hp hpask).elim
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ hpair
    obtain ⟨hstopforms, -, -⟩ := htail
    have hpair1 : (evs ++ (k, .crash) :: rest).Pairwise (fun p q => p.1 < q.1) :=
      (List.pairwise_cons.mp hpair).2
    have hpair2 : ((k, .crash) :: rest).Pairwise (fun p q => p.1 < q.1) :=
      hpair1.sublist (List.sublist_append_right _ _)
    obtain ⟨ih1, ih2⟩ := ih (endsInvX_init hentry x).1
      (List.pairwise_cons.mp hpair2).2
    have hnoask : ∀ p ∈ evs, p.2 ≠ .ask 0 0 := by
      intro p hp hpask
      cases hstopforms p hp with
      | inl h =>
        obtain ⟨m, hm⟩ := h
        simp only [hpask, reduceCtorEq] at hm
      | inr h =>
        cases h with
        | inl hm =>
          simp only [hpask, reduceCtorEq] at hm
        | inr h =>
          simp only [hpask, reduceCtorEq] at h
    have hcrlt : ∀ p ∈ rest, k < p.1 :=
      (List.pairwise_cons.mp hpair2).1
    have hmemcr : (k, .crash) ∈ (i, .endCtx 0) :: (evs ++ (k, .crash) :: rest) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨fun p hp hpask => ?_, fun p hp q hq hpask hqask => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · cases hpask
      · rcases List.mem_append.mp hp with hp | hp
        · exact (hnoask p hp hpask).elim
        · rcases List.mem_cons.mp hp with rfl | hp
          · cases hpask
          · rcases ih1 p hp hpask with - | ⟨k', hk', hk'lt⟩
            · exact Or.inr ⟨k, hmemcr, hcrlt p hp⟩
            · exact Or.inr ⟨k', List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_cons_of_mem _ hk')), hk'lt⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · cases hpask
      · rcases List.mem_append.mp hp with hp | hp
        · exact (hnoask p hp hpask).elim
        · rcases List.mem_cons.mp hp with rfl | hp
          · cases hpask
          · rcases List.mem_cons.mp hq with rfl | hq
            · cases hqask
            · rcases List.mem_append.mp hq with hq | hq
              · exact (hnoask q hq hqask).elim
              · rcases List.mem_cons.mp hq with rfl | hq
                · cases hqask
                · rcases ih2 p hp q hq hpask hqask with heq | ⟨k', hk', hk'lt⟩
                  · exact Or.inl heq
                  · exact Or.inr ⟨k', List.mem_cons_of_mem _
                      (List.mem_append_right _ (List.mem_cons_of_mem _ hk')), hk'lt⟩
  | @crash t i evs _ ih =>
    intro _ hpair
    obtain ⟨ih1, ih2⟩ := ih (endsInvX_init hentry x).1 (List.pairwise_cons.mp hpair).2
    have hheadlt : ∀ p ∈ evs, i < p.1 :=
      (List.pairwise_cons.mp hpair).1
    refine ⟨?_, fun u hu v hv huask hvask => ?_⟩
    · intro p hp hpask
      rcases List.mem_cons.mp hp with rfl | hp
      · cases hpask
      · rcases ih1 p hp hpask with - | ⟨k, hk, hklt⟩
        · exact Or.inr ⟨i, List.mem_cons_self, hheadlt p hp⟩
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · cases huask
      · rcases List.mem_cons.mp hv with rfl | hv
        · cases hvask
        · rcases ih2 u hu v hv huask hvask with heq | ⟨k, hk, hklt⟩
          · exact Or.inl heq
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hklt⟩
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _
    rw [hc] at hg
    cases hg

/-- Happens-before between two thread events ordered by index, from the pairwise
    happens-before and index orders of the thread list. -/
theorem pairwise_hb_of_index_lt {x : Execution} {evs : List (Nat × Ev)}
    (hHb : evs.Pairwise (fun p q => Hb x p.1 q.1))
    (hidx : evs.Pairwise (fun p q => p.1 < q.1)) :
    ∀ {p q : Nat × Ev}, p ∈ evs → q ∈ evs → p.1 < q.1 → Hb x p.1 q.1 := by
  induction evs with
  | nil =>
    intro p q hp
    cases hp
  | cons a evs ih =>
    intro p q hp hq hlt
    have hHb2 : ∀ r ∈ evs, Hb x a.1 r.1 := (List.pairwise_cons.mp hHb).1
    have hidx2 : ∀ r ∈ evs, a.1 < r.1 := (List.pairwise_cons.mp hidx).1
    rcases List.mem_cons.mp hp with rfl | hp
    · rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · exact hHb2 q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · have hp' : p ∈ evs := by
          rcases List.mem_cons.mp hp with heq | hp'
          · subst heq
            omega
          · exact hp'
        have h2 := hidx2 p hp'
        omega
      · exact ih (List.pairwise_cons.mp hHb).2 (List.pairwise_cons.mp hidx).2 hp hq hlt

/-- A count over a list none of whose elements satisfies a false predicate is zero. -/
theorem countP_eq_zero_of_forall_false {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = false) : l.countP p = 0 := by
  induction l with
  | nil =>
    rfl
  | cons a l ih =>
    have ha : p a = false := h a List.mem_cons_self
    have hl : ∀ b ∈ l, p b = false :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [List.countP_cons, ha, Bool.false_eq_true, ↓reduceIte, ih hl, Nat.add_zero]

/-- Every execution of `p_ends` keeps `AskOnce`. -/
theorem pEnds_askOnce {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) {x : Execution} (hx : M.execsB p_ends h x) :
    AskOnce x := by
  obtain ⟨evs, hevOf, hpairIdx, hth⟩ := pEnds_thread0 hE hrows hx
  have hcpu : h.cpuFaults = false := (pEnds_rowsHold_faultfree hE hrows).2
  obtain ⟨-, hsep⟩ := thread_ends_ask_separated
    (fun pc i hi => pEnds_instr_cases hE hi) (pEnds_entry hE 0) hcpu
    hth (endsInvX_init (pEnds_entry hE 0) x).1 hpairIdx
  intro j c q hj
  have hform := (pEnds_b_class hE hrows hx).1 j _ hj
  have hc0q0 : c = 0 ∧ q = 0 := by
    rcases hform with heq | ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
      exact ⟨rfl, rfl⟩
    all_goals cases heq
  obtain ⟨hc0, hq0⟩ := hc0q0
  subst hc0
  subst hq0
  have hmemj : (j, .ask 0 0) ∈ evs :=
    hevOf.1 j _ hj (Or.inl ⟨rfl, rfl⟩)
  have hcount0 : x.askCount j 0 0 = 0 := by
    unfold Execution.askCount
    apply countP_eq_zero_of_forall_false
    intro k hk
    rw [List.mem_range] at hk
    cases hke : x.event k with
    | none => rfl
    | some e =>
      cases e with
      | ask c' q' =>
        by_cases hc' : c' = 0
        · by_cases hq' : q' = 0
          · subst hc'
            subst hq'
            by_cases hcr : x.CrashBetween k j
            · have hdcr : ∀ d : Decidable (x.CrashBetween k j),
                  @decide (x.CrashBetween k j) d = true := by
                intro d
                rw [decide_eq_true_eq]
                exact hcr
              simp only [hdcr, Bool.not_true, Bool.and_false]
            · exfalso
              have hmemk : (k, .ask 0 0) ∈ evs :=
                hevOf.1 k _ hke (Or.inl ⟨rfl, rfl⟩)
              rcases hsep (k, .ask 0 0) hmemk (j, .ask 0 0) hmemj rfl rfl with
                heq | ⟨m, hm, hlt⟩
              · change k = j at heq
                omega
              · rcases hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hcrashEv : x.event m = some .crash :=
                    (hevOf.2.1 (m, .crash) hm).1
                  have hHb1 : Hb x k m :=
                    pairwise_hb_of_index_lt hevOf.2.2 hpairIdx hmemk hm h1
                  have hHb2 : Hb x m j :=
                    pairwise_hb_of_index_lt hevOf.2.2 hpairIdx hm hmemj h2
                  exact hcr ⟨m, hcrashEv, hHb1, hHb2⟩
                · omega
          · rcases Bool.eq_false_or_eq_true (q' == 0) with hb | hb
            · exact absurd (beq_iff_eq.mp hb) hq'
            · simp only [hb, Bool.and_false, Bool.false_and]
        · rcases Bool.eq_false_or_eq_true (c' == 0) with hb | hb
          · exact absurd (beq_iff_eq.mp hb) hc'
          · simp only [hb, Bool.false_and]
      | _ => rfl
  rw [hcount0]
  exact Nat.zero_le _

end Gabbro.Core.Goal.M1.ProbB
