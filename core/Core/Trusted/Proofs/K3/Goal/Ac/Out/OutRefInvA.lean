module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutActD

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.OutNV

/-!
  Preservation of the reference invariant of `p_out` under a receive, a preemption
  by the outside party and a crash, the outside-step classification at `p_out`
  (answers to context `0`, accesses, flushes and grants by party `1`, allocation
  and sharing by `1`, preemption `1 → 0`, crashes and write-backs; device writes
  and drains are refuted by row `13`), and the step classification.
-/

/-- A receive at label `0` of context `0` keeps the reference invariant. -/
theorem outRefInv_recv {hw : Hw} {s : State} (hs : OutRefInv hw s)
    {m : Msg} (hl : m.label = 0) (hp : m.payload < 2 ^ 64) :
    OutRefInv hw (Step.apply s (.recv 0 m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    ?_, ?_, h20, h21, h22, h23, h24, h25, h26⟩
  · intro p hp'
    change p ∈ s.received ++ [(0, m)] at hp'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with hp' | rfl
    · exact h18 p hp'
    · exact ⟨rfl, hl, hp⟩
  · change (if (0, m.qid) ∈ s.askedBy then s.prompted ++ [(0, m)] else s.prompted) = []
    rw [h16]
    simp only [List.not_mem_nil, ↓reduceIte]
    exact h19

/-- A preemption keeps the reference invariant: the forced context's handles pass
    to the forcing context, every cell fact unchanged. -/
theorem outRefInv_preempt {hw : Hw} {s : State} (hs : OutRefInv hw s)
    {c c' : Ctx} :
    OutRefInv hw (Step.apply s (.preempt c c')) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
  intro x cap hcap
  by_cases hxc' : x = c'
  · have h : cap ∈ ([] : List Cap) := by
      have h2 := hcap
      rw [hxc'] at h2
      change cap ∈ upd (upd s.held c (s.held c ++ s.held c')) c' [] c' at h2
      rwa [updAtSelf] at h2
    cases h
  · by_cases hxc : x = c
    · have h : cap ∈ s.held c ++ s.held c' := by
        have h2 := hcap
        rw [hxc] at h2
        change cap ∈ upd (upd s.held c (s.held c ++ s.held c')) c' [] c at h2
        rw [updAtOther _ _ (fun hh => hxc' (hxc.trans hh)), updAtSelf] at h2
        exact h2
      simp only [List.mem_append] at h
      rcases h with h | h
      · exact h13 c cap h
      · exact h13 c' cap h
    · have h : cap ∈ s.held x := by
        have h2 := hcap
        change cap ∈ upd (upd s.held c (s.held c ++ s.held c')) c' [] x at h2
        rw [updAtOther _ _ hxc', updAtOther _ _ hxc] at h2
        exact h2
      exact h13 x cap h

/-- A crash keeps the reference invariant: every cell is freed, every handle list
    is empty, the machine restarts in domain `0` with only context `0` started. -/
theorem outRefInv_crash {hw : Hw} {s : State} (hs : OutRefInv hw s) :
    OutRefInv hw (Step.apply s .crash) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  have hfr : ∀ b cell, (Step.apply s .crash).cells b = some cell →
      cell.state = .freed := by
    intro b cell hb
    change (s.cells b).map (fun cell => { cell with state := .freed }) = some cell at hb
    cases hcell : s.cells b with
    | none =>
      rw [hcell] at hb
      cases hb
    | some cell0 =>
      rw [hcell] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      rw [← hb]
  refine ⟨fun c => rfl, fun c => h3 c, h3, h4, fun l => rfl, h6, fun c l => rfl,
    fun l => h9 l, h9, ?_, ?_, ?_, ?_, h14, ?_, rfl, rfl, ?_, rfl, rfl, h21, h22, h23,
    fun c => rfl, rfl, ?_⟩
  · intro b cell hb
    change (s.cells b).map (fun cell => { cell with state := .freed }) = some cell at hb
    cases hcell : s.cells b with
    | none =>
      rw [hcell] at hb
      cases hb
    | some cell0 =>
      rw [hcell] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      obtain ⟨hsz, hbnd, hbase, hszm, hkind, hexec, hlab, hlay, hown⟩ := h10 b cell0 hcell
      exact ⟨hsz, hbnd, hbase, hszm, hkind, hexec, hlab, hlay, hown⟩
  · intro b b' cell cell' hb _ _ hst _
    exact absurd (hfr b cell hb) hst
  · intro b cell hb hst
    exact absurd (hfr b cell hb) hst
  · intro c cap hcap
    change cap ∈ ([] : List Cap) at hcap
    cases hcap
  · change s.secretWrites.filter _ = []
    rw [h15]
    exact List.filter_nil
  · intro p hp
    change p ∈ ([] : List (Ctx × Msg)) at hp
    cases hp
  · intro e he
    change e ∈ ([] : List (Ctx × Loc × Nat × Nat)) at he
    cases he

/-- A device-cache flush keeps the reference invariant: it only drops entries. -/
theorem outRefInv_flushDev {hw : Hw} {s : State} (hs : OutRefInv hw s)
    {c : Ctx} {loc gen : Nat} :
    OutRefInv hw (Step.apply s (.flushDev c loc gen)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, ?_⟩
  intro e he
  change e ∈ s.devCache.filter (fun e => !(e.1 = c ∧ e.2.1 = loc ∧ e.2.2.1 = gen)) at he
  exact h26 e (List.mem_filter.mp he).1

/-- The held fact of the reference invariant, read off its thirteenth component. -/
theorem outRefInv_held {hw : Hw} {s : State} (hs : OutRefInv hw s) :
    ∀ c cap, cap ∈ s.held c → cap.write = true ∧ ∃ cell, s.cells cap.loc = some cell ∧
      cap.gen = cell.gen ∧ (cell.state = .live ∨ (cell.state = .quarantined ∧ (cap.loc, cap.gen) ∈ s.revoked)) :=
  hs.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The started fact of the reference invariant. -/
theorem outRefInv_started {hw : Hw} {s : State} (hs : OutRefInv hw s) :
    ∀ c, s.started c = decide (c = 0) :=
  hs.1

end Gabbro.Core.Goal.M1.Ac
