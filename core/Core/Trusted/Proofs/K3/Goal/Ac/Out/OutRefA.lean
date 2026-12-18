module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutInvA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the reference invariant of `p_out` under the steps its runs take:
  a tick, a label-`0` write, a one-page allocation at label `0`, a grant or share at
  shape `0` of a live held handle, and a revoke of a live held handle. A failed
  allocation and a send apply as the identity.
-/

/-- A tick keeps the reference invariant: it charges only the elapsed time. -/
theorem outRefInv_tick {hw : Hw} {s : State} (hs : OutRefInv hw s) (c d : Nat) (rd : Bool) :
    OutRefInv hw (Step.apply s (.tick c d rd)) :=
  hs

/-- A send keeps the reference invariant. -/
theorem outRefInv_send {hw : Hw} {s : State} (hs : OutRefInv hw s)
    (c : Ctx) (m : Msg) (ch : Nat) (rel : Bool) (a : Option Msg) :
    OutRefInv hw (Step.apply s (.send c m ch rel a)) :=
  hs

/-- A write at label `0` keeps the reference invariant: it changes no cell, handle
    or bookkeeping the invariant reads, and records no secret write. -/
theorem outRefInv_access_label0 {hw : Hw} {s : State} (hs : OutRefInv hw s)
    {c : Ctx} {via : Cap} {ev : Event} {a : Option Msg} {d : Nat} (hl : ev.label = 0) :
    OutRefInv hw (Step.apply s (.access c via ev a d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩ := hs
  have hsw : (Step.apply s (.access c via ev a d)).secretWrites = [] := by
    show (if ev.kind.writes && decide (0 < ev.label) then
      (s.dom c, ev.loc, via.loc, via.gen) :: s.secretWrites else s.secretWrites) = []
    have hdec : decide (0 < ev.label) = false := by rw [hl]; rfl
    rw [hdec]
    simp only [Bool.and_false, ↓reduceIte]
    exact h15
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsw, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩

/-- The cell a page allocation creates, in the invariant's terms. -/
theorem outRefInv_allocP {hw : Hw} (hpw : hw.pageWords ≠ 0) {s : State}
    (hs : OutRefInv hw s) {c : Ctx} {base d : Nat}
    (halign : base % hw.pageWords = 0)
    (hover : ∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
      b + cell.size ≤ base ∨ base + hw.pageWords ≤ b)
    (hfreed : ∀ cell, s.cells base = some cell → cell.state = .freed)
    (hbound : base + hw.pageWords ≤ 2 ^ 64) :
    OutRefInv hw (Step.apply s (.alloc c base hw.pageWords 0 .data 0 d
      (rawLayout hw.pageWords) false 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩ := hs
  have hpos : 0 < hw.pageWords := Nat.pos_of_ne_zero hpw
  have hmod : hw.pageWords % hw.pageWords = 0 := Nat.mod_self _
  have hcellnew : ∀ b cell, (Step.apply s (.alloc c base hw.pageWords 0 .data 0 d
      (rawLayout hw.pageWords) false 0)).cells b = some cell →
      (b = base ∧ cell = { size := hw.pageWords, owner := s.dom c,
        gen := (s.cells base).elim 0 fun x => x.gen + 1, label := 0, kind := .data,
        purpose := 0, state := .live, layout := rawLayout hw.pageWords, exec := false }) ∨
      (b ≠ base ∧ s.cells b = some cell) := by
    intro b cell hb
    by_cases hbb : b = base
    · refine Or.inl ⟨hbb, ?_⟩
      subst hbb
      have h := hb
      show upd s.cells base _ base = some cell at h
      rw [updAtSelf] at h
      exact (Option.some.inj h).symm
    · refine Or.inr ⟨hbb, ?_⟩
      have h := hb
      show upd s.cells base _ b = some cell at h
      rw [updAtOther _ _ hbb] at h
      exact h
  have hheldnew : ∀ c' cap, cap ∈ (Step.apply s (.alloc c base hw.pageWords 0 .data 0 d
      (rawLayout hw.pageWords) false 0)).held c' →
      (c' = c ∧ (cap ∈ ({ loc := base, gen := (s.cells base).elim 0 fun x => x.gen + 1,
        write := true } :: s.held c) : List Cap)) ∨ (c' ≠ c ∧ cap ∈ s.held c') := by
    intro c' cap hcap
    by_cases hcc : c' = c
    · refine Or.inl ⟨hcc, ?_⟩
      subst hcc
      have h := hcap
      show upd s.held c _ c = _ at h
      rw [updAtSelf] at h
      exact h
    · refine Or.inr ⟨hcc, ?_⟩
      have h := hcap
      show upd s.held c _ c' = _ at h
      rw [updAtOther _ _ hcc] at h
      exact h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_, ?_, ?_, by
    show s.shapeLab ||| 0 = 0
    rw [h14, Nat.or_zero], by
    show s.secretWrites.filter _ = []
    rw [h15]; rfl, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  · intro b cell hb
    rcases hcellnew b cell hb with ⟨-, rfl⟩ | ⟨-, hb'⟩
    · exact ⟨hpos, hbound, halign, hmod, rfl, rfl, rfl, rfl, h2 c⟩
    · exact h10 b cell hb'
  · intro b b' cell cell' hb hb' hne hst hst'
    rcases hcellnew b cell hb with ⟨rfl, rfl⟩ | ⟨hbne, hb'old⟩
    · rcases hcellnew b' cell' hb' with ⟨hbeq, -⟩ | ⟨-, hb'old⟩
      · exact absurd hbeq hne
      · rcases hover b' cell' hb'old hst' with h | h
        · exact Or.inl h
        · exact Or.inr h
    · rcases hcellnew b' cell' hb' with ⟨rfl, rfl⟩ | ⟨-, hb'old⟩
      · rcases hover b cell hb'old hst with h | h
        · exact Or.inr h
        · exact Or.inl h
      · exact h11 b b' cell cell' hb'old hb'old hne hst hst'
  · intro b cell hb hst
    rcases hcellnew b cell hb with ⟨rfl, -⟩ | ⟨-, hb'⟩
    · show base ∈ base :: s.sinceStart
      exact List.mem_cons_self
    · have hmem := h12 b cell hb' hst
      show b ∈ base :: s.sinceStart
      exact List.mem_cons_of_mem base hmem
  · intro c' cap hcap
    rcases hheldnew c' cap hcap with ⟨rfl, hmem⟩ | ⟨hne, hmem⟩
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · refine ⟨rfl, { size := hw.pageWords, owner := s.dom c,
          gen := (s.cells base).elim 0 fun x => x.gen + 1, label := 0, kind := .data,
          purpose := 0, state := .live, layout := rawLayout hw.pageWords,
          exec := false }, ?_, rfl, Or.inl rfl⟩
        show upd s.cells base _ base = some _
        rw [updAtSelf]
      · obtain ⟨hw13, cell', hcell', hgen', hstate'⟩ := h13 c cap hmem
        have hloc : cap.loc ≠ base := by
          intro hl
          rw [hl] at hcell'
          have hfr := hfreed cell' hcell'
          rcases hstate' with hstt | hstt <;> rw [hstt] at hfr <;> cases hfr
        refine ⟨hw13, cell', ?_, hgen', hstate'⟩
        rcases hcellnew cap.loc cell' (by
          show (Step.apply s (.alloc c base hw.pageWords 0 .data 0 d
            (rawLayout hw.pageWords) false 0)).cells cap.loc = some cell'
          have h := hcell'
          show upd s.cells base _ cap.loc = some cell' at h ⊢
          rw [updAtOther _ _ hloc] at h
          exact h) with ⟨hbeq, -⟩ | ⟨-, hold⟩
        · exact absurd hbeq hloc
        · exact hcell'
    · obtain ⟨hw13, cell', hcell', hgen', hstate'⟩ := h13 c' cap hmem
      have hloc : cap.loc ≠ base := by
        intro hl
        rw [hl] at hcell'
        have hfr := hfreed cell' hcell'
        rcases hstate' with hstt | hstt <;> rw [hstt] at hfr <;> cases hfr
      refine ⟨hw13, cell', ?_, hgen', hstate'⟩
      have h := hcell'
      show (Step.apply s (.alloc c base hw.pageWords 0 .data 0 d
        (rawLayout hw.pageWords) false 0)).cells cap.loc = some cell'
      show upd s.cells base _ cap.loc = some cell'
      rw [updAtOther _ _ hloc]
      exact h

/-- A grant at shape `0` of a live held handle keeps the reference invariant. -/
theorem outRefInv_grant {hw : Hw} {s : State} (hs : OutRefInv hw s)
    {c d : Ctx} {cap : Cap} {a : Option Msg} (hwr : cap.write = true)
    (hlive : ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧
      cell.state = .live) :
    OutRefInv hw (Step.apply s (.grant c d cap a 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, by
    show s.shapeLab ||| 0 = 0
    rw [h14, Nat.or_zero], h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  intro c' cap' hcap'
  by_cases hcc : c = d
  · subst hcc
    by_cases hc' : c' = d
    · subst hc'
      have h : cap' ∈ cap :: s.held d := hcap'
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · obtain ⟨cell, hc, hg, hst⟩ := hlive
        exact ⟨hwr, cell, hc, hg, Or.inl hst⟩
      · exact h13 d cap' h
    · have h : cap' ∈ s.held c' := by
        have h2 := hcap'
        show upd (upd s.held d (s.held d.filter fun x => decide (x ≠ cap))) d
          (cap :: s.held d) c' = _ at h2
        rw [updAtOther _ _ hc', updAtOther _ _ hc'] at h2
        exact h2
      exact h13 c' cap' h
  · by_cases hc' : c' = d
    · subst hc'
      have h : cap' ∈ cap :: s.held d := hcap'
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · obtain ⟨cell, hc, hg, hst⟩ := hlive
        exact ⟨hwr, cell, hc, hg, Or.inl hst⟩
      · exact h13 d cap' h
    · by_cases hc'c : c' = c
      · subst hc'c
        have h : cap' ∈ s.held c.filter (fun x => decide (x ≠ cap)) := hcap'
        exact h13 c cap' (List.mem_filter.mp h).1
      · have h : cap' ∈ s.held c' := by
          have h2 := hcap'
          show upd (upd s.held c (s.held c.filter fun x => decide (x ≠ cap))) d
            (cap :: s.held d) c' = _ at h2
          rw [updAtOther _ _ hc', updAtOther _ _ hc'c] at h2
          exact h2
        exact h13 c' cap' h

/-- A share at shape `0` of a live held handle keeps the reference invariant. -/
theorem outRefInv_share {hw : Hw} {s : State} (hs : OutRefInv hw s)
    {c d : Ctx} {cap : Cap} (hwr : cap.write = true)
    (hlive : ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧
      cell.state = .live) :
    OutRefInv hw (Step.apply s (.share c d cap 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, by
    show s.shapeLab ||| 0 = 0
    rw [h14, Nat.or_zero], h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  intro c' cap' hcap'
  by_cases hc' : c' = d
  · subst hc'
    have h : cap' ∈ cap :: s.held d := hcap'
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨cell, hc, hg, hst⟩ := hlive
      exact ⟨hwr, cell, hc, hg, Or.inl hst⟩
    · exact h13 d cap' h
  · have h : cap' ∈ s.held c' := by
      have h2 := hcap'
      show upd s.held d (cap :: s.held d) c' = _ at h2
      rw [updAtOther _ _ hc'] at h2
      exact h2
    exact h13 c' cap' h

/-- A revoke of a live held handle keeps the reference invariant: the cell becomes
    quarantined (its other facts unchanged), the handle leaves the revoker's list,
    and a handle another context still holds to it now names a quarantined cell. -/
theorem outRefInv_revoke {hw : Hw} {s : State} (hs : OutRefInv hw s)
    {c : Ctx} {via : Cap}
    (hlive : ∃ cell, s.cells via.loc = some cell ∧ via.gen = cell.gen ∧
      cell.state = .live) :
    OutRefInv hw (Step.apply s (.revoke c via)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩ := hs
  have hcellmap : ∀ b cell, (Step.apply s (.revoke c via)).cells b = some cell →
      (b = via.loc ∧ ∃ cell0, s.cells via.loc = some cell0 ∧
        cell = { cell0 with state := .quarantined }) ∨
      (b ≠ via.loc ∧ s.cells b = some cell) := by
    intro b cell hb
    by_cases hbb : b = via.loc
    · refine Or.inl ⟨hbb, ?_⟩
      subst hbb
      have h := hb
      show upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with
        state := .quarantined }) via.loc = some cell at h
      rw [updAtSelf] at h
      rcases hcell : s.cells via.loc with _ | cell0
      · rw [hcell] at h
        cases h
      · refine ⟨cell0, hcell, ?_⟩
        rw [hcell] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact h.symm
    · refine Or.inr ⟨hbb, ?_⟩
      have h := hb
      show upd s.cells via.loc _ b = some cell at h
      rw [updAtOther _ _ hbb] at h
      exact h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_, ?_, ?_, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩
  · intro b cell hb
    rcases hcellmap b cell hb with ⟨rfl, cell0, hb0, rfl⟩ | ⟨-, hb0⟩
    · obtain ⟨hsz, hbnd, hbase, hszm, hkind, hexec, hlab, hlay, hown⟩ := h10 _ cell0 hb0
      exact ⟨hsz, hbnd, hbase, hszm, hkind, hexec, hlab, hlay, hown⟩
    · exact h10 b cell hb0
  · intro b b' cell cell' hb hb' hne hst hst'
    rcases hcellmap b cell hb with ⟨rfl, cell0, hb0, rfl⟩ |
      ⟨hbne, hb0⟩
    · rcases hcellmap b' cell' hb' with ⟨hbeq, -⟩ | ⟨-, hb'0⟩
      · exact absurd hbeq hne
      · obtain ⟨cellv, hvcell, _, hvstate⟩ := hlive
        have hcc : cell0 = cellv := Option.some.inj (hb0.symm.trans hvcell)
        subst hcc
        have hst0 : cellv.state ≠ .freed := by
          rw [hvstate]
          exact fun h => by cases h
        exact h11 via.loc b' cellv cell' hvcell hb'0 hne hst0 hst'
    · rcases hcellmap b' cell' hb' with ⟨rfl, cell0', hb0', rfl⟩ | ⟨-, hb'0⟩
      · obtain ⟨cellv, hvcell, _, hvstate⟩ := hlive
        have hcc : cell0' = cellv := Option.some.inj (hb0'.symm.trans hvcell)
        subst hcc
        have hst0 : cellv.state ≠ .freed := by
          rw [hvstate]
          exact fun h => by cases h
        exact h11 b _ cell cellv hb0 hvcell hne hst hst0
      · exact h11 b b' cell cell' hb0 hb'0 hne hst hst'
  · intro b cell hb hst
    rcases hcellmap b cell hb with ⟨rfl, cell0, hb0, -⟩ | ⟨-, hb0⟩
    · obtain ⟨cellv, hvcell, _, hvstate⟩ := hlive
      have hcc : cell0 = cellv := Option.some.inj (hb0.symm.trans hvcell)
      subst hcc
      have hst0 : cellv.state ≠ .freed := by
        rw [hvstate]
        exact fun h => by cases h
      exact h12 via.loc cellv hvcell hst0
    · exact h12 b cell hb0 hst
  · intro c' cap' hcap'
    have hmem : cap' ∈ s.held c' := by
      by_cases hc' : c' = c
      · subst hc'
        have h : cap' ∈ s.held c.filter (fun x => x ≠ via) := hcap'
        exact (List.mem_filter.mp h).1
      · have h := hcap'
        show upd s.held c (s.held c.filter fun x => x ≠ via) c' = _ at h
        rw [updAtOther _ _ hc'] at h
        exact h
    obtain ⟨hwr, cell', hcell', hgen', hstate'⟩ := h13 c' cap' hmem
    by_cases hloc : cap'.loc = via.loc
    · subst hloc
      refine ⟨hwr, { cell' with state := .quarantined }, ?_, hgen', Or.inr rfl⟩
      show upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with
        state := .quarantined }) via.loc = some _
      rw [updAtSelf, hcell']
      simp only [Option.map_some]
    · refine ⟨hwr, cell', ?_, hgen', hstate'⟩
      show upd s.cells via.loc _ cap'.loc = some cell'
      rw [updAtOther _ _ hloc]
      exact hcell'

end Gabbro.Core.Goal.M1.Ac
