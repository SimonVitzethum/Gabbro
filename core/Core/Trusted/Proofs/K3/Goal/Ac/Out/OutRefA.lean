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
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  have hsw : (Step.apply s (.access c via ev a d)).secretWrites = [] := by
    show (if ev.kind.writes && decide (0 < ev.label) then
      (s.dom c, ev.loc, via.loc, via.gen) :: s.secretWrites else s.secretWrites) = []
    have hdec : decide (0 < ev.label) = false := by rw [hl]; rfl
    rw [hdec]
    simp only [Bool.and_false, ↓reduceIte]
    exact h15
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsw, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩

/-- An allocation of a whole number of pages at label `0` and shape `0` keeps the
    reference invariant: the new cell is aligned, disjoint from every cell that is
    not freed, and its handle is held by the allocating context. -/
theorem outRefInv_allocCell {hw : Hw} {s : State}
    (hs : OutRefInv hw s) {c : Ctx} {base size pup d : Nat}
    (hpos : 0 < size) (hmod : size % hw.pageWords = 0)
    (halign : base % hw.pageWords = 0)
    (hover : ∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
      b + cell.size ≤ base ∨ base + size ≤ b)
    (hfreed : ∀ cell, s.cells base = some cell → cell.state = .freed)
    (hbound : base + size ≤ 2 ^ 64) :
    OutRefInv hw (Step.apply s (.alloc c base size 0 .data pup d
      (rawLayout size) false 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  have hcellnew : ∀ b cell, (Step.apply s (.alloc c base size 0 .data pup d
      (rawLayout size) false 0)).cells b = some cell →
      (b = base ∧ cell.size = size ∧
        cell.gen = (s.cells base).elim 0 (fun x => x.gen + 1) ∧ cell.state = .live ∧
        cell.kind = .data ∧ cell.label = 0 ∧ cell.layout = rawLayout size ∧
        cell.exec = false ∧ cell.purpose = pup ∧ cell.owner = s.dom c) ∨
      (b ≠ base ∧ s.cells b = some cell) := by
    intro b cell hb
    by_cases hbb : b = base
    · rw [hbb] at hb
      have h := hb
      change upd s.cells base _ base = some cell at h
      rw [updAtSelf] at h
      simp only [Option.some.injEq] at h
      subst h
      exact Or.inl ⟨hbb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine Or.inr ⟨hbb, ?_⟩
      have h := hb
      change upd s.cells base _ b = some cell at h
      rw [updAtOther _ _ hbb] at h
      exact h
  have hheldnew : ∀ c' cap, cap ∈ (Step.apply s (.alloc c base size 0 .data pup d
      (rawLayout size) false 0)).held c' →
      (c' = c ∧ (cap = ⟨base, (s.cells base).elim 0 (fun x => x.gen + 1), true⟩ ∨
        cap ∈ s.held c)) ∨ (c' ≠ c ∧ cap ∈ s.held c') := by
    intro c' cap hcap
    by_cases hcc : c' = c
    · refine Or.inl ⟨hcc, ?_⟩
      rw [hcc] at hcap
      have h := hcap
      change cap ∈ upd s.held c _ c at h
      rw [updAtSelf] at h
      simp only [List.mem_cons] at h
      exact h
    · refine Or.inr ⟨hcc, ?_⟩
      have h := hcap
      change cap ∈ upd s.held c _ c' at h
      rw [updAtOther _ _ hcc] at h
      exact h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_, ?_, ?_, by
    change s.shapeLab ||| 0 = 0
    rw [h14, Nat.or_zero], by
    change s.secretWrites.filter _ = []
    rw [h15]; rfl, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, ?_⟩
  · intro b cell hb
    rcases hcellnew b cell hb with ⟨hbb, hsz, -, -, hkind, hlab, hlay, hexec, -, hown⟩ |
      ⟨-, hb'⟩
    · subst hbb
      refine ⟨?_, ?_, halign, ?_, hkind, hexec, hlab, ?_, ?_⟩
      · rw [hsz]; exact hpos
      · rw [hsz]; exact hbound
      · rw [hsz]; exact hmod
      · rw [hsz]; exact hlay
      · rw [hown]; exact h2 c
    · exact h10 b cell hb'
  · intro b b' cell cell' hb hb' hne hst hst'
    rcases hcellnew b cell hb with ⟨rfl, hsz, -⟩ | ⟨hbne, hb1old⟩
    · rcases hcellnew b' cell' hb' with ⟨hbeq, -⟩ | ⟨-, hb'old⟩
      · exact (hne hbeq.symm).elim
      · rw [hsz]
        rcases hover b' cell' hb'old hst' with h | h
        · exact Or.inr h
        · exact Or.inl h
    · rcases hcellnew b' cell' hb' with ⟨rfl, hsz', -⟩ | ⟨-, hb'old⟩
      · rw [hsz']
        rcases hover b cell hb1old hst with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact h11 b b' cell cell' hb1old hb'old hne hst hst'
  · intro b cell hb hst
    rcases hcellnew b cell hb with ⟨rfl, -⟩ | ⟨-, hb'⟩
    · exact List.mem_cons_self
    · have hmem := h12 b cell hb' hst
      show b ∈ base :: s.sinceStart
      exact List.mem_cons_of_mem base hmem
  · intro c' cap hcap
    rcases hheldnew c' cap hcap with ⟨hcc, hmem⟩ | ⟨hne, hmem⟩
    · rcases hmem with rfl | hmem
      · have hnewEq : (Step.apply s (.alloc c base size 0 .data pup d
            (rawLayout size) false 0)).cells base =
            some ⟨size, s.dom c, (s.cells base).elim 0 (fun x => x.gen + 1), 0,
              .data, pup, .live, rawLayout size, false⟩ := by
          change upd s.cells base _ base = some _
          rw [updAtSelf]
        refine ⟨rfl, _, hnewEq, rfl, ?_⟩
        exact Or.inl rfl
      · obtain ⟨hw13, cell', hcell', hgen', hstate'⟩ := h13 c cap hmem
        have hloc : cap.loc ≠ base := by
          intro hl
          rw [hl] at hcell'
          have hfr := hfreed cell' hcell'
          rcases hstate' with hstt | ⟨hstt, -⟩ <;> rw [hstt] at hfr <;> cases hfr
        refine ⟨hw13, cell', ?_, hgen', hstate'⟩
        change upd s.cells base _ cap.loc = some cell'
        rw [updAtOther _ _ hloc]
        exact hcell'
    · obtain ⟨hw13, cell', hcell', hgen', hstate'⟩ := h13 c' cap hmem
      have hloc : cap.loc ≠ base := by
        intro hl
        rw [hl] at hcell'
        have hfr := hfreed cell' hcell'
        rcases hstate' with hstt | ⟨hstt, -⟩ <;> rw [hstt] at hfr <;> cases hfr
      refine ⟨hw13, cell', ?_, hgen', hstate'⟩
      change upd s.cells base _ cap.loc = some cell'
      rw [updAtOther _ _ hloc]
      exact hcell'
  · intro c0 loc gen sz hmem
    obtain ⟨hszmod, hex, hgenle, hszle⟩ := h26 c0 loc gen sz hmem
    refine ⟨hszmod, ?_, ?_, ?_⟩
    · by_cases hloc : loc = base
      · cases hloc
        exact ⟨⟨size, s.dom c, (s.cells base).elim 0 (fun x => x.gen + 1), 0,
          .data, pup, .live, rawLayout size, false⟩, by
          change upd s.cells base _ base = some _
          rw [updAtSelf]⟩
      · obtain ⟨cell0, hcell0⟩ := hex
        exact ⟨cell0, by
          change upd s.cells base _ loc = some cell0
          rw [updAtOther _ _ hloc]
          exact hcell0⟩
    · by_cases hloc : loc = base
      · cases hloc
        cases hcell0 : s.cells base with
        | none =>
          obtain ⟨cell0, hcell0'⟩ := hex
          rw [hcell0] at hcell0'
          cases hcell0'
        | some cell0 =>
          rw [hcell0] at hgenle
          simp only [Option.elim_some] at hgenle
          change gen ≤ (upd s.cells base _ base).elim 0 Cell.gen
          rw [updAtSelf, hcell0]
          simp only [Option.elim_some]
          omega
      · have heq : (Step.apply s (.alloc c base size 0 .data pup d
            (rawLayout size) false 0)).cells loc = s.cells loc := by
          change upd s.cells base _ loc = s.cells loc
          rw [updAtOther _ _ hloc]
        rw [heq]
        exact hgenle
    · intro cell hcell hgen
      rcases hcellnew loc cell hcell with ⟨hloc, hsize, hgennew, -⟩ | ⟨-, hcell0⟩
      · cases hloc
        cases hcell0 : s.cells base with
        | none =>
          obtain ⟨cell0, hcell0'⟩ := hex
          rw [hcell0] at hcell0'
          cases hcell0'
        | some cell0 =>
          simp only [hcell0, Option.elim_some] at hgennew hgenle
          omega
      · exact hszle cell hcell0 hgen

/-- A grant at shape `0` of a live held handle keeps the reference invariant. -/
theorem outRefInv_grant {hw : Hw} {s : State} (hs : OutRefInv hw s)
    {c d : Ctx} {cap : Cap} {a : Option Msg} (hwr : cap.write = true)
    (hlive : ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧
      cell.state = .live) :
    OutRefInv hw (Step.apply s (.grant c d cap a 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, by
    change s.shapeLab ||| 0 = 0
    rw [h14, Nat.or_zero], h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
  intro c' cap' hcap'
  by_cases hc' : c' = d
  · rw [hc'] at hcap'
    have h : cap' ∈ cap :: s.held d := by
      have h2 := hcap'
      change cap' ∈ upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d
        (cap :: s.held d) d at h2
      rw [updAtSelf] at h2
      exact h2
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨cell, hc, hg, hst⟩ := hlive
      exact ⟨hwr, cell, hc, hg, Or.inl hst⟩
    · exact h13 d cap' h
  · by_cases hc'c : c' = c
    · rw [hc'c] at hcap'
      have hcd : c ≠ d := by rw [← hc'c]; exact hc'
      have h : cap' ∈ (s.held c).filter (fun x => decide (x ≠ cap)) := by
        have h2 := hcap'
        change cap' ∈ upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d
          (cap :: s.held d) c at h2
        rw [updAtOther _ _ hcd, updAtSelf] at h2
        exact h2
      exact h13 c cap' (List.mem_filter.mp h).1
    · have h : cap' ∈ s.held c' := by
        have h2 := hcap'
        change cap' ∈ upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d
          (cap :: s.held d) c' at h2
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
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, by
    show s.shapeLab ||| 0 = 0
    rw [h14, Nat.or_zero], h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
  intro c' cap' hcap'
  by_cases hc' : c' = d
  · rw [hc'] at hcap'
    have h : cap' ∈ cap :: s.held d := by
      have h2 := hcap'
      change cap' ∈ upd s.held d (cap :: s.held d) d at h2
      rw [updAtSelf] at h2
      exact h2
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨cell, hc, hg, hst⟩ := hlive
      exact ⟨hwr, cell, hc, hg, Or.inl hst⟩
    · exact h13 d cap' h
  · have h : cap' ∈ s.held c' := by
      have h2 := hcap'
      change cap' ∈ upd s.held d (cap :: s.held d) c' at h2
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
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  have hcellmap : ∀ b cell, (Step.apply s (.revoke c via)).cells b = some cell →
      (b = via.loc ∧ ∃ cell0, s.cells via.loc = some cell0 ∧
        cell = { cell0 with state := .quarantined }) ∨
      (b ≠ via.loc ∧ s.cells b = some cell) := by
    intro b cell hb
    by_cases hbb : b = via.loc
    · refine Or.inl ⟨hbb, ?_⟩
      subst hbb
      have h := hb
      change upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with
        state := .quarantined }) via.loc = some cell at h
      rw [updAtSelf] at h
      rcases hcell : s.cells via.loc with _ | cell0
      · rw [hcell] at h
        cases h
      · refine ⟨cell0, rfl, ?_⟩
        rw [hcell] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact h.symm
    · refine Or.inr ⟨hbb, ?_⟩
      have h := hb
      change upd s.cells via.loc _ b = some cell at h
      rw [updAtOther _ _ hbb] at h
      exact h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_, ?_, ?_, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, ?_⟩
  · intro b cell hb
    rcases hcellmap b cell hb with ⟨rfl, cell0, hb0, rfl⟩ | ⟨-, hb0⟩
    · obtain ⟨hsz, hbnd, hbase, hszm, hkind, hexec, hlab, hlay, hown⟩ := h10 _ cell0 hb0
      exact ⟨hsz, hbnd, hbase, hszm, hkind, hexec, hlab, hlay, hown⟩
    · exact h10 b cell hb0
  · intro b b' cell cell' hb hb' hne hst hst'
    rcases hcellmap b cell hb with ⟨rfl, cell0, hb0, rfl⟩ |
      ⟨hbne, hb0⟩
    · rcases hcellmap b' cell' hb' with ⟨hbeq, -⟩ | ⟨-, hb'0⟩
      · exact (hne hbeq.symm).elim
      · obtain ⟨cellv, hvcell, _, hvstate⟩ := hlive
        have hcc : cell0 = cellv := Option.some.inj (hb0.symm.trans hvcell)
        have hst0 : cell0.state ≠ .freed := by
          rw [hcc, hvstate]
          intro h
          cases h
        exact h11 via.loc b' cell0 cell' hb0 hb'0 hne hst0 hst'
    · rcases hcellmap b' cell' hb' with ⟨rfl, cell0', hb0', rfl⟩ | ⟨-, hb'0⟩
      · obtain ⟨cellv, hvcell, _, hvstate⟩ := hlive
        have hcc : cell0' = cellv := Option.some.inj (hb0'.symm.trans hvcell)
        have hst0 : cell0'.state ≠ .freed := by
          rw [hcc, hvstate]
          intro h
          cases h
        exact h11 b _ cell cell0' hb0 hb0' hne hst hst0
      · exact h11 b b' cell cell' hb0 hb'0 hne hst hst'
  · intro b cell hb hst
    rcases hcellmap b cell hb with ⟨rfl, cell0, hb0, -⟩ | ⟨-, hb0⟩
    · obtain ⟨cellv, hvcell, _, hvstate⟩ := hlive
      have hcc : cell0 = cellv := Option.some.inj (hb0.symm.trans hvcell)
      have hst0 : cell0.state ≠ .freed := by
        rw [hcc, hvstate]
        intro h
        cases h
      exact h12 via.loc cell0 hb0 hst0
    · exact h12 b cell hb0 hst
  · intro c' cap' hcap'
    have hmem : cap' ∈ s.held c' := by
      by_cases hc' : c' = c
      · rw [hc'] at hcap'
        rw [hc']
        have h : cap' ∈ (s.held c).filter (fun x => x ≠ via) := by
          have h2 := hcap'
          change cap' ∈ upd s.held c ((s.held c).filter fun x => x ≠ via) c at h2
          rw [updAtSelf] at h2
          exact h2
        exact (List.mem_filter.mp h).1
      · have h := hcap'
        change cap' ∈ upd s.held c ((s.held c).filter fun x => x ≠ via) c' at h
        rw [updAtOther _ _ hc'] at h
        exact h
    obtain ⟨hwr, cell', hcell', hgen', hstate'⟩ := h13 c' cap' hmem
    by_cases hloc : cap'.loc = via.loc
    · rw [hloc] at hcell' ⊢
      obtain ⟨cellv, hvcell, hvgen, -⟩ := hlive
      have hcc : cell' = cellv := Option.some.inj (hcell'.symm.trans hvcell)
      have hgencap : cap'.gen = via.gen := hgen'.trans (by rw [hcc]; exact hvgen.symm)
      refine ⟨hwr, { cell' with state := .quarantined }, ?_, hgen', Or.inr ⟨rfl, ?_⟩⟩
      · change upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with
          state := .quarantined }) via.loc = some _
        rw [updAtSelf, hcell']
        simp only [Option.map_some]
      · change (via.loc, cap'.gen) ∈ (via.loc, via.gen) :: s.revoked
        rw [hgencap]
        exact List.mem_cons_self
    · refine ⟨hwr, cell', ?_, hgen', ?_⟩
      · change upd s.cells via.loc _ cap'.loc = some cell'
        rw [updAtOther _ _ hloc]
        exact hcell'
      · rcases hstate' with hstt | ⟨hstt, hmemr⟩
        · exact Or.inl hstt
        · refine Or.inr ⟨hstt, ?_⟩
          change (cap'.loc, cap'.gen) ∈ (via.loc, via.gen) :: s.revoked
          exact List.mem_cons_of_mem _ hmemr
  · intro c0 loc gen sz hmem
    obtain ⟨cellv, hvcell, hvgen, hvstate⟩ := hlive
    have hdc : (Step.apply s (.revoke c via)).devCache =
        s.staleEntries via cellv.size ++ s.devCache := by
      change (match s.cells via.loc with
        | some cell => if cell.gen = via.gen then s.staleEntries via cell.size ++ s.devCache
          else s.devCache
        | none => s.devCache) = _
      rw [hvcell]
      change (if cellv.gen = via.gen then s.staleEntries via cellv.size ++ s.devCache
        else s.devCache) = _
      rw [if_pos hvgen.symm]
    rw [hdc, List.mem_append] at hmem
    rcases hmem with hstale | hold
    · obtain ⟨d, -, hdeq⟩ := List.mem_filterMap.mp hstale
      by_cases hcond : (s.held d).any (fun x => x.loc == via.loc && x.gen == via.gen) = true
      · rw [if_pos hcond] at hdeq
        simp only [Option.some.injEq, Prod.mk.injEq] at hdeq
        obtain ⟨-, rfl, rfl, rfl⟩ := hdeq
        refine ⟨(h10 via.loc cellv hvcell).2.2.2.1, ?_, ?_, ?_⟩
        · exact ⟨{ cellv with state := .quarantined }, by
            change upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with
              state := .quarantined }) via.loc = some _
            rw [updAtSelf, hvcell]
            simp only [Option.map_some]⟩
        · change via.gen ≤ (upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with
              state := .quarantined }) via.loc).elim 0 Cell.gen
          rw [updAtSelf, hvcell]
          simp only [Option.map_some, Option.elim_some]
          exact Nat.le_of_eq hvgen
        · intro cell hcell hgen
          rcases hcellmap via.loc cell hcell with ⟨-, cell0, hb0, rfl⟩ | ⟨hbloc, -⟩
          · have hcc : cell0 = cellv := Option.some.inj (hb0.symm.trans hvcell)
            rw [hcc]
          · exact (hbloc rfl).elim
      · rw [if_neg (by simp only [hcond, Bool.false_eq_true, not_false_eq_true]; exact hcond)] at hdeq
        cases hdeq
    · obtain ⟨hszmod, hex, hgenle, hszle⟩ := h26 c0 loc gen sz hold
      refine ⟨hszmod, ?_, ?_, ?_⟩
      · obtain ⟨cell0, hcell0⟩ := hex
        by_cases hloc : loc = via.loc
        · cases hloc
          refine ⟨{ cell0 with state := .quarantined }, ?_⟩
          change upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with
            state := .quarantined }) via.loc = some _
          rw [updAtSelf, hcell0]
          simp only [Option.map_some]
        · exact ⟨cell0, by
            change upd s.cells via.loc _ loc = some cell0
            rw [updAtOther _ _ hloc]
            exact hcell0⟩
      · by_cases hloc : loc = via.loc
        · cases hloc
          obtain ⟨cell0, hcell0⟩ := hex
          have heq2 : (s.cells via.loc).elim 0 Cell.gen = cell0.gen := by simp only [hcell0, Option.elim_some]
          rw [heq2] at hgenle
          change gen ≤ (upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with
            state := .quarantined }) via.loc).elim 0 Cell.gen
          rw [updAtSelf, hcell0]
          simp only [Option.map_some, Option.elim_some]
          exact hgenle
        · have heq : (Step.apply s (.revoke c via)).cells loc = s.cells loc := by
            change upd s.cells via.loc _ loc = s.cells loc
            rw [updAtOther _ _ hloc]
          rw [heq]
          exact hgenle
      · intro cell hcell hgen
        rcases hcellmap loc cell hcell with ⟨hloc, cell0, hb0, rfl⟩ | ⟨-, hb0⟩
        · exact hszle cell0 (hloc.symm ▸ hb0) hgen
        · exact hszle cell hb0 hgen

/-- A flush of the outside party's cached translations keeps the reference
    invariant: the cell facts are unchanged and the cache only shrinks. -/
theorem outRefInv_flushDev {hw : Hw} {s : State} (hs : OutRefInv hw s)
    {c : Ctx} {loc gen : Nat} :
    OutRefInv hw (Step.apply s (.flushDev c loc gen)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, ?_⟩
  intro c0 loc0 gen0 sz hmem
  have hold : (c0, loc0, gen0, sz) ∈ s.devCache := by
    have h := hmem
    change (c0, loc0, gen0, sz) ∈ s.devCache.filter _ at h
    exact (List.mem_filter.mp h).1
  exact h26 c0 loc0 gen0 sz hold

end Gabbro.Core.Goal.M1.Ac
