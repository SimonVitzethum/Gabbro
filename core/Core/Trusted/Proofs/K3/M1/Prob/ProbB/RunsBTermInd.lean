module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.RunsBTermClass
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.RunsBTermClass2

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread classification of `p_term` (assignment K3-W8): by induction on the
  `Thread` derivation with the invariant and potential of `RunsBTerm.lean` and the
  step lemmas of `RunsBTermClass.lean`, every event of a crash-free thread is allowed
  and the ticks are at most the potential.
-/

/-- A stop tail with pairwise indices has at most one tick. -/
theorem ticksOf_le_one_stop {tail : List (Nat × Ev)}
    (huniq : ∀ p ∈ tail, ∀ q ∈ tail, (∃ d rd, p.2 = .tick 0 d rd) →
      (∃ d rd, q.2 = .tick 0 d rd) → p.1 = q.1)
    (hpair : tail.Pairwise (fun p q => p.1 < q.1)) : ticksOf tail ≤ 1 := by
  by_cases hlen : ticksOf tail ≤ 1
  · exact hlen
  · exfalso
    have h2 : 2 ≤ (tail.filter (fun p => match p.2 with
        | .tick c _ _ => c == 0 | _ => false)).length :=
      Nat.lt_of_not_ge hlen
    cases hF : tail.filter (fun p => match p.2 with | .tick c _ _ => c == 0 | _ => false) with
    | nil => simp only [hF, List.length_nil] at h2; omega
    | cons a l =>
      cases l with
      | nil => simp only [hF, List.length_cons, List.length_nil] at h2; omega
      | cons b l =>
        have haF : a ∈ tail.filter (fun p => match p.2 with
            | .tick c _ _ => c == 0 | _ => false) := by
          rw [hF]; exact List.mem_cons_self
        have hbF : b ∈ tail.filter (fun p => match p.2 with
            | .tick c _ _ => c == 0 | _ => false) := by
          rw [hF]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have ha := List.mem_filter.mp haF
        have hb := List.mem_filter.mp hbF
        obtain ⟨da, rda, hae⟩ : ∃ d rd, a.2 = .tick 0 d rd := by
          cases h2a : a.2 with
          | tick c d rd =>
            simp only [h2a] at ha
            have hc : c = 0 := by simpa only [beq_iff_eq] using ha.2
            exact ⟨d, rd, by rw [hc]⟩
          | _ => simp only [h2a] at ha; cases ha.2
        obtain ⟨db, rdb, hbe⟩ : ∃ d rd, b.2 = .tick 0 d rd := by
          cases h2b : b.2 with
          | tick c d rd =>
            simp only [h2b] at hb
            have hc : c = 0 := by simpa only [beq_iff_eq] using hb.2
            exact ⟨d, rd, by rw [hc]⟩
          | _ => simp only [h2b] at hb; cases hb.2
        have hidx : a.1 = b.1 := huniq a ha.1 b hb.1 ⟨da, rda, hae⟩ ⟨db, rdb, hbe⟩
        have hpairF : (tail.filter (fun p => match p.2 with
            | .tick c _ _ => c == 0 | _ => false)).Pairwise (fun p q => p.1 < q.1) :=
          hpair.filter _
        rw [hF] at hpairF
        have hlt := (List.pairwise_cons.mp hpairF).1 b List.mem_cons_self
        omega

/-- Thread classification for `p_term` (`thread_term_class`): by induction on the
    derivation, under hardware without register faults, every event of a thread from
    an invariant control is allowed, and a crash-free thread has at most the
    potential ticks. -/
theorem thread_term_class {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = pTermD.length ∧ i = .ask 0) ∨ (pc = pTermD.length + 1 ∧ i = .const 3 0) ∨
      (pc = pTermD.length + 2 ∧ i = .const 4 10) ∨ (pc = pTermD.length + 3 ∧ i = .const 5 1) ∨
      (pc = pTermD.length + 4 ∧ i = .take 1 0) ∨ (pc = pTermD.length + 5 ∧ i = .msgPayload 2 1) ∨
      (pc = pTermD.length + 6 ∧ i = .branch 2 (pTermD.length + 10)) ∨ (pc = pTermD.length + 7 ∧ i = .arith .add 3 3 5) ∨
      (pc = pTermD.length + 8 ∧ i = .arith .sub 6 4 3) ∨ (pc = pTermD.length + 9 ∧ i = .branch 6 (pTermD.length + 4)) ∨
      (pc = pTermD.length + 10 ∧ i = .stop))
    (hentry : C.entry 0 = 7)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw 0 t evs → termInv t →
      evs.Pairwise (fun p q => p.1 < q.1) →
      (∀ p ∈ evs, termAllowedEv 0 p.2) ∧
        ((∀ p ∈ evs, p.2 ≠ .crash) → ticksOf evs ≤ termPot t) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _
    refine ⟨?_, ?_⟩
    · intro p hp; cases hp
    · intro _
      simp only [ticksOf, List.filter_nil, List.length_nil]; exact Nat.zero_le _
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht hpair
    obtain ⟨hcontinv, hpot⟩ := termInv_silent hInstr ht hown hins hs
    obtain ⟨hforms, hticks⟩ := ih hcontinv hpair
    exact ⟨hforms, fun hnc => (hticks hnc).trans hpot⟩
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht hpair
    obtain ⟨he, hcontinv, hpot⟩ := termInv_emit hInstr ht hown hins hem
    obtain ⟨hforms, hticks⟩ := ih hcontinv (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl he
      · exact hforms q hq
    · intro hnc
      have hnt : ticksOf ((i, e) :: evs) = ticksOf evs := by
        rw [he]
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      rw [hnt]
      exact (hticks (fun p hp => hnc p (List.mem_cons_of_mem _ hp))).trans hpot
  | @tick t p i evs hown htk _ _ ih =>
    intro ht hpair
    obtain ⟨hforms, hticks⟩ := ih (termInv_ticked ht hown)
      (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact hforms q hq
    · intro hnc
      have hpot : termPot t = termPot { t with owed := some { p with ticked := true } } + 1 := by
        simp only [termPot, hown, htk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      calc ticksOf ((i, .tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs)
          = ticksOf evs + 1 := ticksOf_cons_tick
        _ ≤ termPot { t with owed := some { p with ticked := true } } + 1 :=
          Nat.add_le_add_right (hticks (fun q hq => hnc q (List.mem_cons_of_mem _ hq))) 1
        _ = termPot t := hpot.symm
  | @touch t p i evs hown htk _ ih =>
    intro ht hpair
    obtain ⟨hforms, hticks⟩ := ih (termInv_unticked ht hown)
      (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · exact hforms q hq
    · intro hnc
      have hnt : ticksOf ((i, .touch 0 p.cell
          (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) = ticksOf evs := by
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      have hpot : termPot { t with owed := none } = termPot t := by
        simp only [termPot, hown, htk, ↓reduceIte]
      rw [hnt]
      exact (hticks (fun q hq => hnc q (List.mem_cons_of_mem _ hq))).trans (le_of_eq hpot)
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq _ _ _ ih =>
    intro ht hpair
    obtain ⟨hforms, hticks⟩ := ih ht (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl, ?_⟩)))))
        rw [hpcEq]
        obtain ⟨_, _, _, _, _, _, hph⟩ := ht
        rcases hph with (⟨-, hpc3⟩ | ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ |
          ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ | ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ |
          ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ | ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ |
          ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ | ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ |
          ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ | ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ |
          ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩ | ⟨-, -, -, hpc3⟩ |
          ⟨-, -, -, hpc3⟩ | ⟨-, hpc3⟩) <;> omega
      · exact hforms q hq
    · intro hnc2
      have hnt : ticksOf ((i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs)
          = ticksOf evs := by
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      rw [hnt]
      exact hticks (fun q hq => hnc2 q (List.mem_cons_of_mem _ hq))
  | @stop t i evs dm hown hins hdom htail =>
    intro ht hpair
    obtain ⟨hstopforms, hstoptick, -⟩ := htail
    have hticks1 : ticksOf evs ≤ 1 :=
      ticksOf_le_one_stop hstoptick (List.pairwise_cons.mp hpair).2
    have hpc13 : t.pc = pTermD.length + 10 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr t.pc .stop hins <;> first | exact h1 | cases h2
    have hpot : termPot t = 1 := by
      simp only [termPot, termPot0, hpc13, hown, Nat.add_zero]
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · cases hstopforms q hq with
        | inl h =>
          obtain ⟨m, hm⟩ := h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm⟩)))
        | inr h =>
          cases h with
          | inl hm => exact Or.inr (Or.inl ⟨_, _, hm⟩)
          | inr h =>
            exact Or.inr (Or.inr (Or.inl ⟨hw.timingCell dm,
              hw.touch (x.uarchAt q.1 (hw.timingCell dm)) .stop (t.touchOf t .stop),
              h⟩))
    · intro _
      have hnt : ticksOf ((i, .endCtx 0) :: evs) = ticksOf evs := by
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      rw [hnt, hpot]
      exact hticks1
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro ht hpair
    obtain ⟨hstopforms, -, -⟩ := htail
    have hpair1 : (evs ++ (k, .crash) :: rest).Pairwise (fun p q => p.1 < q.1) :=
      (List.pairwise_cons.mp hpair).2
    have hpair2 : ((k, .crash) :: rest).Pairwise (fun p q => p.1 < q.1) :=
      hpair1.sublist (List.sublist_append_right _ _)
    obtain ⟨hrestforms, -⟩ := ih (termInv_init hentry).1
      (List.pairwise_cons.mp hpair2).2
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · rcases List.mem_append.mp hq with hq | hq
        · cases hstopforms q hq with
          | inl h =>
            obtain ⟨m, hm⟩ := h
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm⟩)))
          | inr h =>
            cases h with
            | inl hm => exact Or.inr (Or.inl ⟨_, _, hm⟩)
            | inr h =>
              exact Or.inr (Or.inr (Or.inl ⟨hw.timingCell dm,
                hw.touch (x.uarchAt q.1 (hw.timingCell dm)) .stop (t.touchOf t .stop),
                h⟩))
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact hrestforms q hq
    · intro hnc
      exact (hnc (k, .crash)
        (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl).elim
  | @answer t i m evs _ ih =>
    intro ht hpair
    obtain ⟨hforms, hticks⟩ := ih ht (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))
      · exact hforms q hq
    · intro hnc
      have hnt : ticksOf ((i, .recv 0 m) :: evs) = ticksOf evs := by
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      rw [hnt]
      exact hticks (fun q hq => hnc q (List.mem_cons_of_mem _ hq))
  | @crash t i evs _ ih =>
    intro ht hpair
    obtain ⟨hforms, -⟩ := ih (termInv_init hentry).1
      (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hforms q hq
    · intro hnc
      exact (hnc (i, .crash) List.mem_cons_self rfl).elim
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.ProbB
