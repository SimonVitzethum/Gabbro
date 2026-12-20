module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.RunsBEndsPot
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.RunsBTermInd

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread classification of `p_ends` (assignment K3-W8, continuation r4): by
  induction on the `Thread` derivation with the invariant of `RunsBEnds.lean` and the
  step lemmas, every event of a thread is allowed, a crash-free thread has at most
  the potential ticks or a nonzero answer stands in the execution, and the ask of
  question `0` occurs at most once before any crash.
-/

/-- A control owing an instruction under the invariant of `p_ends` is not at the
    initial address `2`. -/
theorem endsInvX_pc_ne_two_of_owed_some {x : Execution} {t : TCtl} {p : Pending}
    (ht : endsInvX x t) (hown : t.owed = some p) : t.pc ≠ pEndsD.length := by
  obtain ⟨-, -, -, -, -, -, hph⟩ := ht
  rcases hph with (⟨ho, hpc, -, -⟩ | ⟨q, ho, -, hpc, -, -⟩ |
    ⟨ho, hpc, -, -⟩ | ⟨q, ho, -, hpc, -, -⟩ |
    ⟨ho, hpc, -, -⟩ | ⟨q, ho, -, hpc, -, -⟩ |
    ⟨ho, hpc, -, -⟩ | ⟨q, ho, -, hpc, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -⟩ |
    ⟨q, ho, -, hpc, -, -⟩ | ⟨ho, hpc, -, -⟩ |
    ⟨q, ho, -, hpc, -, -, -⟩ | ⟨ho, hpc, -, -, -⟩ |
    ⟨q, ho, -, hpc, -, -, -⟩ | ⟨ho, hpc, -, -, -⟩ |
    ⟨q, ho, -, hpc, -, -, -⟩)
  · exact absurd (hown.symm.trans ho) (Option.some_ne_none p)
  · omega
  · exact absurd (hown.symm.trans ho) (Option.some_ne_none p)
  · omega
  · exact absurd (hown.symm.trans ho) (Option.some_ne_none p)
  · omega
  · exact absurd (hown.symm.trans ho) (Option.some_ne_none p)
  · omega
  · exact absurd (hown.symm.trans ho) (Option.some_ne_none p)
  · omega
  · exact absurd (hown.symm.trans ho) (Option.some_ne_none p)
  · omega
  · exact absurd (hown.symm.trans ho) (Option.some_ne_none p)
  · omega
  · exact absurd (hown.symm.trans ho) (Option.some_ne_none p)
  · omega

/-- An emitting step producing the ask of `p_ends` stands at the initial address. -/
theorem endsInvX_emit_ask_pc {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = pEndsD.length ∧ i = .ask 0) ∨ (pc = pEndsD.length + 1 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 2 ∧ i = .msgPayload 2 1) ∨ (pc = pEndsD.length + 3 ∧ i = .branch 2 (pEndsD.length + 5)) ∨
      (pc = pEndsD.length + 4 ∧ i = .stop) ∨ (pc = pEndsD.length + 5 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 6 ∧ i = .send 0 0 0 0 false none)
      ∨ (pc = pEndsD.length + 7 ∧ i = .jump (pEndsD.length + 5)))
    {x : Execution} {hw : Hw} {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev}
    {w : Nat}
    (ht : endsInvX x t) (hown : t.owed = none) (hins : C.instr t.pc = some ins)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i
      (t.atJoin C.joinAt) ins e t') (he : e = .ask 0 0) : t.pc = pEndsD.length := by
  obtain ⟨-, -, -, -, -, -, hph⟩ := ht
  have hins' : ∀ pc, t.pc = pc → C.instr pc = some ins := fun pc hpc => hpc ▸ hins
  rcases hph with (⟨ho, hpc, -, -⟩ | ⟨p, ho, -, hpc, -, -⟩ |
    ⟨ho, hpc, -, -⟩ | ⟨p, ho, -, hpc, -, -⟩ |
    ⟨ho, hpc, -, -⟩ | ⟨p, ho, -, hpc, -, -⟩ |
    ⟨ho, hpc, -, -⟩ | ⟨p, ho, -, hpc, -, -, -, -⟩ |
    ⟨ho, hpc, -, -, -⟩ |
    ⟨p, ho, -, hpc, -, -⟩ | ⟨ho, hpc, -, -⟩ |
    ⟨p, ho, -, hpc, -, -, -⟩ | ⟨ho, hpc, -, -, -⟩ |
    ⟨p, ho, -, hpc, -, -, -⟩ | ⟨ho, hpc, -, -, -⟩ |
    ⟨p, ho, -, hpc, -, -, -⟩)
  · exact hpc
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 7 ins (hins' 7 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .msgPayload 2 1 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 8 ins (hins' 8 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .branch 2 (pEndsD.length + 5) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 9 ins (hins' 9 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .take 1 0 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 11 ins (hins' 11 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .stop := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 10 ins (hins' 10 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .send 0 0 0 0 false none := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 12 ins (hins' 12 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem
    cases hem with
    | send q p label channel released auth ai hAuth => cases he
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim
  · have hie : ins = .jump (pEndsD.length + 5) := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr 13 ins (hins' 13 hpc) <;> first | exact h2 | cases h1
    rw [hie] at hem; cases hem
  · exact (Option.some_ne_none p (ho.symm.trans hown)).elim

/-- A list with no ask of question `0` has ask count zero. -/
theorem askCountOf_eq_zero {evs : List (Nat × Ev)}
    (h : ∀ p ∈ evs, ∀ c q, p.2 ≠ .ask c q ∨ c ≠ 0 ∨ q ≠ 0) :
    askCountOf evs = 0 := by
  induction evs with
  | nil => rfl
  | cons a evs ih =>
    obtain ⟨i, e⟩ := a
    rw [askCountOf_cons_notask (h (i, e) List.mem_cons_self)]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- Thread classification for `p_ends` (`thread_ends_class`): by induction on the
    derivation, under hardware without register faults, every event of a thread from
    an invariant control is allowed, a crash-free thread has at most the potential
    ticks or a nonzero answer stands in the execution, and the ask occurs at most
    once at the initial address. -/
theorem thread_ends_class {C : Code}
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
      (∀ p ∈ evs, endsAllowedEv 0 p.2) ∧
        ((∀ p ∈ evs, p.2 ≠ .crash) → ticksOf evs ≤ endsPot t ∨ endsBadRecv x) ∧
        ((∀ p ∈ evs, p.2 ≠ .crash) →
          askCountOf evs ≤ (if t.pc = pEndsD.length then 1 else 0)) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; cases hp
    · intro _
      exact Or.inl (by simp only [ticksOf, List.filter_nil, List.length_nil]; omega)
    · intro _
      simp only [askCountOf, List.filter_nil, List.length_nil]
      omega
  | @silent t t' ins evs dm w hown hinstr hs hdm _ ih =>
    intro ht hpair
    have hcontinv : endsInvX x { t' with owed := some ⟨ins, t.view ins,
        t.touchOf t' ins, hw.timingCell dm, w, false⟩ } :=
      endsInvX_silent hInstr ht hown hinstr hs
    obtain ⟨hforms, hticks, hask⟩ := ih hcontinv hpair
    refine ⟨hforms, ?_, ?_⟩
    · intro hnc
      rcases hticks hnc with hle | hbad
      · rcases endsPot_silent hInstr ht hown hinstr hs with hpot | hbad2
        · exact Or.inl (hle.trans hpot)
        · exact Or.inr hbad2
      · exact Or.inr hbad
    · intro hnc
      have hb := hask hnc
      have hpcne : ({ t' with owed := some ⟨ins, t.view ins, t.touchOf
            t' ins, hw.timingCell dm, w, false⟩ } : TCtl).pc ≠ pEndsD.length :=
        endsInvX_pc_ne_two_of_owed_some hcontinv rfl
      rw [if_neg hpcne] at hb
      omega
  | @emit t t' ins i e evs dm w hown hinstr hem hdm _ ih =>
    intro ht hpair
    obtain ⟨heform, hcontinv⟩ : (_ ∨ _) ∧ endsInvX x { t' with owed := some ⟨ins,
      t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } :=
      endsInvX_emit hInstr ht hown hinstr hem
    obtain ⟨hforms, hticks, hask⟩ := ih hcontinv (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rcases heform with rfl | ⟨m, rfl, hqid, hpay⟩
        · exact Or.inl rfl
        · apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          exact Or.inl ⟨m, rfl, hqid, hpay⟩
      · exact hforms q hq
    · intro hnc
      rcases hticks (fun p hp => hnc p (List.mem_cons_of_mem _ hp)) with hle | hbad
      · rcases endsPot_emit hInstr ht hown hinstr hem with hpot | hbad2
        · refine Or.inl ?_
          have hnt : ticksOf ((i, e) :: evs) = ticksOf evs := by
            rcases heform with rfl | ⟨m, rfl, -, -⟩
            · apply ticksOf_cons_notick
              intro d rd hh
              cases hh
            · apply ticksOf_cons_notick
              intro d rd hh
              cases hh
          rw [hnt]
          exact hle.trans hpot
        · exact Or.inr hbad2
      · exact Or.inr hbad
    · intro hnc
      have hb := hask (fun p hp => hnc p (List.mem_cons_of_mem _ hp))
      have hpcne : ({ t' with owed := some ⟨ins, t.view ins, t.touchOf
            t' ins, hw.timingCell dm, w, false⟩ } : TCtl).pc ≠ pEndsD.length :=
        endsInvX_pc_ne_two_of_owed_some hcontinv rfl
      rw [if_neg hpcne] at hb
      rcases heform with rfl | ⟨m, rfl, -, -⟩
      · rw [askCountOf_cons_ask]
        have hpc2 := endsInvX_emit_ask_pc hInstr ht hown hinstr hem rfl
        simp only [hpc2, ↓reduceIte]
        omega
      · rw [askCountOf_cons_notask (fun c q => Or.inl fun hh => by cases hh)]
        omega
  | @tick t p i evs hown htk _ _ ih =>
    intro ht hpair
    obtain ⟨hforms, hticks, hask⟩ := ih (endsInvX_ticked ht hown)
      (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact hforms q hq
    · intro hnc
      have hpot : endsPot t =
          endsPot { t with owed := some { p with ticked := true } } + 1 := by
        simp only [endsPot, hown, htk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rcases hticks (fun q hq => hnc q (List.mem_cons_of_mem _ hq)) with hle | hbad
      · refine Or.inl ?_
        rw [ticksOf_cons_tick, hpot]
        omega
      · exact Or.inr hbad
    · intro hnc
      have hb := hask (fun q hq => hnc q (List.mem_cons_of_mem _ hq))
      rw [askCountOf_cons_notask (fun c q => Or.inl fun hh => by cases hh)]
      exact hb
  | @touch t p i evs hown htk _ ih =>
    intro ht hpair
    obtain ⟨hforms, hticks, hask⟩ := ih (endsInvX_unticked ht hown)
      (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · exact hforms q hq
    · intro hnc
      have hpot : endsPot { t with owed := none } = endsPot t := by
        simp only [endsPot, hown, htk, ↓reduceIte, ↓reduceIte]
      have hnt : ticksOf ((i, .touch 0 p.cell
          (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) = ticksOf evs := by
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      rw [hnt]
      rcases hticks (fun q hq => hnc q (List.mem_cons_of_mem _ hq)) with hle | hbad
      · exact Or.inl (hpot ▸ hle)
      · exact Or.inr hbad
    · intro hnc
      have hb := hask (fun q hq => hnc q (List.mem_cons_of_mem _ hq))
      rw [askCountOf_cons_notask (fun c q => Or.inl fun hh => by cases hh)]
      exact hb
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq _ _ _ ih =>
    intro ht hpair
    obtain ⟨hforms, hticks, hask⟩ := ih ht (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        refine ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl, ?_⟩
        rw [hpcEq]
        obtain ⟨-, -, -, -, -, -, hph⟩ := ht
        rcases hph with (⟨-, hpc⟩ | ⟨-, -, -, hpc⟩ | ⟨-, hpc⟩ |
          ⟨-, -, -, hpc⟩ | ⟨-, hpc⟩ | ⟨-, -, -, hpc⟩ | ⟨-, hpc⟩ |
          ⟨-, -, -, hpc⟩ | ⟨-, hpc⟩ | ⟨-, -, -, hpc⟩ | ⟨-, hpc⟩ |
          ⟨-, -, -, hpc⟩ | ⟨-, hpc⟩ | ⟨-, -, -, hpc⟩ | ⟨-, hpc⟩ |
          ⟨-, -, -, hpc⟩) <;> omega
      · exact hforms q hq
    · intro hnc2
      have hnt : ticksOf ((i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs)
          = ticksOf evs := by
        apply ticksOf_cons_notick
        intro d rd hh
        cases hh
      rw [hnt]
      exact hticks (fun q hq => hnc2 q (List.mem_cons_of_mem _ hq))
    · intro hnc2
      have hb := hask (fun q hq => hnc2 q (List.mem_cons_of_mem _ hq))
      rw [askCountOf_cons_notask (fun c q => Or.inl fun hh => by cases hh)]
      exact hb
  | @stop t i evs dm hown hins hdom htail =>
    intro ht hpair
    obtain ⟨hstopforms, hstoptick, -⟩ := htail
    have hticks1 : ticksOf evs ≤ 1 :=
      ticksOf_le_one_stop hstoptick (List.pairwise_cons.mp hpair).2
    have hpc6 : t.pc = pEndsD.length + 4 := by
      obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
        hInstr t.pc .stop hins <;> first | exact h1 | cases h2
    have hpot : endsPot t = 1 := by
      simp only [endsPot, endsPot0, hpc6, hown, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inl
        rfl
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
      exact Or.inl hticks1
    · intro _
      rw [askCountOf_cons_notask (fun c q => Or.inl fun hh => by cases hh),
        askCountOf_eq_zero (fun q hq c qq => ?_)]
      · omega
      · cases hstopforms q hq with
        | inl h =>
          obtain ⟨m, hm⟩ := h
          rw [hm]
          exact Or.inl (fun hh => by cases hh)
        | inr h =>
          cases h with
          | inl hm =>
            rw [hm]
            exact Or.inl (fun hh => by cases hh)
          | inr h =>
            rw [h]
            exact Or.inl (fun hh => by cases hh)
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro ht hpair
    obtain ⟨hstopforms, -, -⟩ := htail
    have hpair1 : (evs ++ (k, .crash) :: rest).Pairwise (fun p q => p.1 < q.1) :=
      (List.pairwise_cons.mp hpair).2
    have hpair2 : ((k, .crash) :: rest).Pairwise (fun p q => p.1 < q.1) :=
      hpair1.sublist (List.sublist_append_right _ _)
    obtain ⟨hrestforms, -, -⟩ := ih (endsInvX_init hentry x).1
      (List.pairwise_cons.mp hpair2).2
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inl
        rfl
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
    · intro hnc
      exact (hnc (k, .crash)
        (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl).elim
  | @answer t i m evs _ ih =>
    intro ht hpair
    obtain ⟨hforms, hticks, hask⟩ := ih ht (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_, ?_⟩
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
    · intro hnc
      have hb := hask (fun q hq => hnc q (List.mem_cons_of_mem _ hq))
      rw [askCountOf_cons_notask (fun c q => Or.inl fun hh => by cases hh)]
      exact hb
  | @crash t i evs _ ih =>
    intro ht hpair
    obtain ⟨hforms, -, -⟩ := ih (endsInvX_init hentry x).1
      (List.pairwise_cons.mp hpair).2
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hforms q hq
    · intro hnc
      exact (hnc (i, .crash) List.mem_cons_self rfl).elim
    · intro hnc
      exact (hnc (i, .crash) List.mem_cons_self rfl).elim
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.ProbB
