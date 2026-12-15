module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj2

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  Remaining finished-thread appendages at `p_spawnjoin` (assignment K3-W6 r5):
  finishing an owed tick/touch, the silent chains from the const and the jumps to
  the next send, the spawn and join chains, the stop appendage of context `1`,
  and the finished-thread appendage consumed by the transfer.
-/

/-- The instruction at address `1` of the spawnjoin table. -/
theorem sj_instr1 {C : Code} (hF : SjInstrTableF C) :
    C.instr 1 = some (.const 0 1) := by
  have hh := hF 1
  simpa only [↓reduceIte, ite_false] using hh

/-- The instruction at address `3` of the spawnjoin table. -/
theorem sj_instr3 {C : Code} (hF : SjInstrTableF C) :
    C.instr 3 = some (.spawn 0 0) := by
  have hh := hF 3
  simpa only [↓reduceIte, ite_false, show ¬((3 : Nat) = 1) by omega,
    show ¬((3 : Nat) = 2) by omega] using hh

/-- The instruction at address `5` of the spawnjoin table. -/
theorem sj_instr5 {C : Code} (hF : SjInstrTableF C) :
    C.instr 5 = some (.join 0) := by
  have hh := hF 5
  simpa only [↓reduceIte, ite_false, show ¬((5 : Nat) = 1) by omega,
    show ¬((5 : Nat) = 2) by omega, show ¬((5 : Nat) = 3) by omega,
    show ¬((5 : Nat) = 4) by omega] using hh

/-- The instruction at address `7` of the spawnjoin table. -/
theorem sj_instr7 {C : Code} (hF : SjInstrTableF C) :
    C.instr 7 = some (.jump 9) := by
  have hh := hF 7
  simpa only [↓reduceIte, ite_false, show ¬((7 : Nat) = 1) by omega,
    show ¬((7 : Nat) = 2) by omega, show ¬((7 : Nat) = 3) by omega,
    show ¬((7 : Nat) = 4) by omega, show ¬((7 : Nat) = 5) by omega,
    show ¬((7 : Nat) = 6) by omega] using hh

/-- The instruction at address `8` of the spawnjoin table. -/
theorem sj_instr8 {C : Code} (hF : SjInstrTableF C) :
    C.instr 8 = some .stop := by
  have hh := hF 8
  simpa only [↓reduceIte, ite_false, show ¬((8 : Nat) = 1) by omega,
    show ¬((8 : Nat) = 2) by omega, show ¬((8 : Nat) = 3) by omega,
    show ¬((8 : Nat) = 4) by omega, show ¬((8 : Nat) = 5) by omega,
    show ¬((8 : Nat) = 6) by omega, show ¬((8 : Nat) = 7) by omega] using hh

/-- The instruction at address `10` of the spawnjoin table. -/
theorem sj_instr10 {C : Code} (hF : SjInstrTableF C) :
    C.instr 10 = some (.jump 9) := by
  have hh := hF 10
  simpa only [↓reduceIte, ite_false, show ¬((10 : Nat) = 1) by omega,
    show ¬((10 : Nat) = 2) by omega, show ¬((10 : Nat) = 3) by omega,
    show ¬((10 : Nat) = 4) by omega, show ¬((10 : Nat) = 5) by omega,
    show ¬((10 : Nat) = 6) by omega, show ¬((10 : Nat) = 7) by omega,
    show ¬((10 : Nat) = 8) by omega, show ¬((10 : Nat) = 9) by omega] using hh

/-- The full spawnjoin table, as a function, gives the instruction table. -/
theorem sjInstrTable_of_F {C : Code} (hF : SjInstrTableF C) : SjInstrTable C := by
  intro pc i hi
  by_cases h1 : pc = 1
  · subst h1
    rw [sj_instr1 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inl ⟨rfl, rfl⟩
  by_cases h2 : pc = 2
  · subst h2
    rw [sj_instr2 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  by_cases h3 : pc = 3
  · subst h3
    rw [sj_instr3 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  by_cases h4 : pc = 4
  · subst h4
    rw [sj_instr4 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  by_cases h5 : pc = 5
  · subst h5
    rw [sj_instr5 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  by_cases h6 : pc = 6
  · subst h6
    rw [sj_instr6 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  by_cases h7 : pc = 7
  · subst h7
    rw [sj_instr7 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  by_cases h8 : pc = 8
  · subst h8
    rw [sj_instr8 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  by_cases h9 : pc = 9
  · subst h9
    rw [sj_instr9 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  by_cases h10 : pc = 10
  · subst h10
    rw [sj_instr10 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))
  · have hh := hF pc
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte, ite_false] at hh
    rw [hh] at hi
    cases hi

/-- Finishing an unticked owed instruction: its tick and touch extend the thread. -/
theorem thread_append_finish_tick {C : Code} {hw : Hw} {c : Nat} {L : List Ev}
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} {t : TCtl} {p : Pending}
    (h0 : t.owed = some p) (htk : p.ticked = false) :
    ∃ tickEv touchEv,
      Thread (Execution.ofList (L ++ [tickEv, touchEv]) dom0 dur) C hw c
          { t with owed := some { p with w := cellFold p.cell L } }
          (idxList L.length [tickEv, touchEv]) ∧
      tickEv = .tick c (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival ∧
      touchEv = .touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch) ∧
      CtrlRel t { t with owed := some { p with w := cellFold p.cell L } } := by
  refine ⟨.tick c (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
    .touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch), ?_, rfl, rfl, ?_⟩
  · have huarch : (Execution.ofList (L ++ [.tick c (hw.dur p.ins (cellFold p.cell L) p.view)
        p.ins.readsArrival,
      .touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)]) dom0 dur).uarchAt
      L.length p.cell = cellFold p.cell L := uarchAt_append_take_term
    have huarch1 : (Execution.ofList (L ++ [.tick c
        (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
      .touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)]) dom0 dur).uarchAt
      (L.length + 1) p.cell = cellFold p.cell L := by
      have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
        (tail := [.tick c (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
          .touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)]) 1 p.cell
      rw [h1]
      exact cellFold_append_single_none rfl
    have hderTouch : Thread (Execution.ofList (L ++ [.tick c
        (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
      .touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)]) dom0 dur) C hw c
        { t with owed := some { p with w := cellFold p.cell L, ticked := true } }
        [(L.length + 1, .touch c p.cell (hw.touch
          ((Execution.ofList (L ++ [.tick c (hw.dur p.ins (cellFold p.cell L) p.view)
            p.ins.readsArrival,
          .touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)]) dom0 dur).uarchAt
            (L.length + 1) p.cell) p.ins p.touch))] := by
      refine Thread.touch (p := { p with w := cellFold p.cell L, ticked := true }) ?_ ?_
        (Thread.done _)
      · rfl
      · rfl
    have heqTouch : hw.touch ((Execution.ofList (L ++ [.tick c
        (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival,
      .touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)]) dom0 dur).uarchAt
        (L.length + 1) p.cell) p.ins p.touch =
        hw.touch (cellFold p.cell L) p.ins p.touch := by
      rw [huarch1]
    rw [heqTouch] at hderTouch
    refine Thread.tick (p := { p with w := cellFold p.cell L }) ?_ ?_ huarch ?_
    · rfl
    · exact htk
    · exact hderTouch
  · exact Or.inr ⟨p, { p with w := cellFold p.cell L }, h0, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, fun ht' => by rw [htk] at ht'; cases ht'⟩

/-- Finishing a ticked owed instruction: its touch extends the thread. -/
theorem thread_append_finish_touch {C : Code} {hw : Hw} {c : Nat} {L : List Ev}
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} {t : TCtl} {p : Pending}
    (h0 : t.owed = some p) (htk : p.ticked = true) :
    ∃ touchEv,
      Thread (Execution.ofList (L ++ [touchEv]) dom0 dur) C hw c t
          (idxList L.length [touchEv]) ∧
      touchEv = .touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch) := by
  refine ⟨.touch c p.cell (hw.touch (cellFold p.cell L) p.ins p.touch), ?_, rfl⟩
  have huarch : (Execution.ofList (L ++ [.touch c p.cell
      (hw.touch (cellFold p.cell L) p.ins p.touch)]) dom0 dur).uarchAt L.length p.cell =
      cellFold p.cell L := uarchAt_append_take_term
  have hder : Thread (Execution.ofList (L ++ [.touch c p.cell
      (hw.touch (cellFold p.cell L) p.ins p.touch)]) dom0 dur) C hw c t
      [(L.length, .touch c p.cell (hw.touch
        ((Execution.ofList (L ++ [.touch c p.cell
          (hw.touch (cellFold p.cell L) p.ins p.touch)]) dom0 dur).uarchAt L.length p.cell)
        p.ins p.touch))] :=
    Thread.touch h0 htk (Thread.done _)
  have heq : hw.touch ((Execution.ofList (L ++ [.touch c p.cell
      (hw.touch (cellFold p.cell L) p.ins p.touch)]) dom0 dur).uarchAt L.length p.cell)
      p.ins p.touch =
      hw.touch (cellFold p.cell L) p.ins p.touch := by
    rw [huarch]
  rw [heq] at hder
  exact hder


/-- From a control standing at a jump owing nothing, the jump's tick and touch
    and the next send extend the thread. -/
theorem sj0_thread_append_jump {C : Code} (hF : SjInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, SjBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : SjBInv0 t) (h0 : t.owed = none)
    (hpc : t.pc = 7 ∨ t.pc = 10) :
    ∃ tickEv touchEv tick2Ev touch2Ev,
      Thread (Execution.ofList (L ++ [tickEv, touchEv, .send 0 ⟨1, 0, 1⟩ 0 false none,
        tick2Ev, touch2Ev]) dom0 dur) C hw 0 t
        (idxList L.length [tickEv, touchEv, .send 0 ⟨1, 0, 1⟩ 0 false none, tick2Ev,
          touch2Ev]) ∧
      tickEv = .tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
        (t.view (.jump 9))) (Instr.jump 9).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.jump 9) (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))) ∧
      tick2Ev = .tick 0 (hw.dur (.send 0 0 0 0 false none)
        (cellFold (hw.timingCell 0) (L ++ [tickEv, touchEv]))
        (({ ({ t.atJoin C.joinAt with pc := 9 }) with owed := none }).view
          (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival ∧
      touch2Ev = .touch 0 (hw.timingCell 0)
        (hw.touch (cellFold (hw.timingCell 0) (L ++ [tickEv, touchEv]))
          (.send 0 0 0 0 false none)
          (({ ({ t.atJoin C.joinAt with pc := 9 }) with owed := none }).touchOf
            (({ ({ t.atJoin C.joinAt with pc := 9 }) with owed := none }).atJoin C.joinAt).next
            (.send 0 0 0 0 false none))) := by
  have hins : C.instr t.pc = some (.jump 9) := by
    rcases hpc with h | h <;> rw [h]
    · exact sj_instr7 hF
    · exact sj_instr10 hF
  have ht1 : SjBInv0 { { t.atJoin C.joinAt with pc := 9 } with owed := some ⟨.jump 9,
      t.view (.jump 9), t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ } :=
    sjBInv0_pres_silent (x := Execution.ofList L dom0 dur) (hashf := hw.hash) (n := 0)
      (sjInstrTable_of_F hF) h0 hins (Silent.jump 9) ht
  have ht1t : SjBInv0 { { t.atJoin C.joinAt with pc := 9 } with owed := some ({ ⟨.jump 9, t.view (.jump 9),
        t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩
      with ticked := true }) } :=
    sjBInv0_pres_tick (t := { { t.atJoin C.joinAt with pc := 9 } with owed := some ⟨.jump 9, t.view (.jump 9),
        t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ })
      (p := ⟨.jump 9, t.view (.jump 9),
        t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩) rfl rfl ht1
  have ht2 : SjBInv0 { { t.atJoin C.joinAt with pc := 9 } with owed := some ({ ⟨.jump 9, t.view (.jump 9),
        t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩
      with ticked := true }) with owed := none } :=
    sjBInv0_pres_touch (t := { { t.atJoin C.joinAt with pc := 9 } with owed := some
        ({ ⟨.jump 9, t.view (.jump 9),
        t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩
          with ticked := true }) })
      (p := { ⟨.jump 9, t.view (.jump 9),
        t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩
        with ticked := true }) rfl rfl ht1t
  have hL' : ∀ e ∈ L ++ [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
        (t.view (.jump 9))) (Instr.jump 9).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9)))],
      SjBEventForm qlab e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  obtain ⟨tick2, touch2, hH1, htick2, htouch2⟩ :=
    sj0_thread_append_send hF hdom0 hL' ht2 (Or.inr (Or.inr (Or.inr rfl))) rfl
  have hList : (L ++ [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
        (t.view (.jump 9))) (Instr.jump 9).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9)))]) ++
      [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] =
      L ++ [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
        (t.view (.jump 9))) (Instr.jump 9).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] := List.append_assoc _ _ _
  have hLen : List.length (L ++ [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
        (t.view (.jump 9))) (Instr.jump 9).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9)))]) = L.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hH1
  have huarch1 : (Execution.ofList (L ++ [.tick 0
        (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L) (t.view (.jump 9)))
        (Instr.jump 9).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
          (t.view (.jump 9))) (Instr.jump 9).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
          (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) 1 (hw.timingCell 0)
    rw [h1]
    exact cellFold_append_single_none rfl
  have hder : Thread (Execution.ofList (L ++ [.tick 0
        (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L) (t.view (.jump 9)))
        (Instr.jump 9).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur) C hw 0
      { { t.atJoin C.joinAt with pc := 9 } with owed := some ⟨.jump 9, t.view (.jump 9),
          t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ }
      ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList
        (L ++ [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
          (t.view (.jump 9))) (Instr.jump 9).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
          (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
        (L.length + 1) (hw.timingCell 0)) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))))) ::
        idxList (L.length + 2) [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) :=
    Thread.touch (t := { { t.atJoin C.joinAt with pc := 9 } with owed := some ⟨.jump 9,
        t.view (.jump 9),
        t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨.jump 9, t.view (.jump 9),
        t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl hH1
  have hevEq : ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList
        (L ++ [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
          (t.view (.jump 9))) (Instr.jump 9).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
          (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
        (L.length + 1) (hw.timingCell 0)) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))))) ::
        idxList (L.length + 2) [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) =
      idxList (L.length + 1) [.touch 0 (hw.timingCell 0) (hw.touch
        (cellFold (hw.timingCell 0) L) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2] := by
    show ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch ((Execution.ofList
        (L ++ [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
          (t.view (.jump 9))) (Instr.jump 9).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
          (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))),
        .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) dom0 dur).uarchAt
        (L.length + 1) (hw.timingCell 0)) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))))) ::
        idxList (L.length + 2) [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2]) =
      ((L.length + 1, (.touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.jump 9) (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))))) ::
        idxList (L.length + 2) [.send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2])
    rw [huarch1]
  rw [hevEq] at hder
  have htailfull : ∀ e ∈ [.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
        (t.view (.jump 9))) (Instr.jump 9).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
        (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))),
      .send 0 ⟨1, 0, 1⟩ 0 false none, tick2, touch2], SjTailForm e := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inl rfl
    · rw [htick2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · rw [htouch2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  refine ⟨.tick 0 (hw.dur (.jump 9) (cellFold (hw.timingCell 0) L)
      (t.view (.jump 9))) (Instr.jump 9).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.jump 9)
      (t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9))), tick2, touch2, ?_,
    rfl, rfl, htick2, htouch2⟩
  refine Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 hins (Silent.jump 9)
    (sj_domainAt_append hdom0 hL htailfull _) ?_
  refine Thread.tick (p := ⟨.jump 9, t.view (.jump 9),
    t.touchOf { t.atJoin C.joinAt with pc := 9 } (.jump 9), hw.timingCell 0,
    cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch1 ?_
  exact hder

end Gabbro.Core.Goal.M1.Spawn5
