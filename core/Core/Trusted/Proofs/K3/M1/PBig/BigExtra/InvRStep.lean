module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.InvR
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Guarantees

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Preservation of the secret-write and since-start fields of the reachable
  invariant at `p_big`: a classified access writes no secret (its label is
  `0`), allocations and erasures only filter the secret list, a crash
  filters it by the durable region; every live cell of a classified state
  was allocated in this start, because allocations prepend their base to
  `sinceStart` and no other step creates a cell.
-/

/-- The secret writes stay empty along a classified step. -/
theorem pBigInvR_secretWrites_step {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u : CSys} (hu : PBigInv u) (hsw : u.ref.secretWrites = [])
    {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v) :
    v.ref.secretWrites = [] := by
  obtain ⟨-, -, hform⟩ := cstep_pBig_class hM hc hf hpw hu hstep
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero hu hstarted
    subst hc0
    rename_i iS rS lS
    cases rS with
    | none => exact hsw
    | some st0 =>
      have hf0 : PBigForm u.ref st0 := hform st0 (by
        simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
          List.append_assoc, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl True.intro)
      rcases hf0 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
        ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
        ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
        ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
        ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
        ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, hUs⟩ |
        ⟨cap', heq, -⟩ | ⟨cap', heq, hUs⟩ | ⟨cap', heq, -⟩ |
        ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
        ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest', dcell', dcap', heq, -⟩ |
        ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
        ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
      cases heq
      all_goals
        first
          | have hevlab : ev'.label = 0 := hacc.2.2.2.2.2.2.2.2.2.2.2.2.1
            show (if ev'.kind.writes && decide (0 < ev'.label) then
              (u.ref.dom 0, ev'.loc, cap'.loc, cap'.gen) :: u.ref.secretWrites
            else u.ref.secretWrites) = []
            rw [hevlab, hsw]
            simp only [show decide (0 < 0) = false from rfl, Bool.and_false, ↓reduceIte]
          | exact hsw
          | show (Step.apply u.ref .crash).secretWrites = []
            simp only [Step.apply, hsw, List.filter_nil]
          | simp only [Step.apply, hsw, List.filter_nil]
  | env houtStep =>
    rcases outsideStep_pBig_class hf hu.started hu.devPending houtStep with
      (⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩)
    · exact hsw
    · simp only [Step.apply, hsw, List.filter_nil]
    · exact hsw
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    exact hsw
  | noise htouches =>
    exact hsw
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Every live cell along a classified step was allocated in this start. -/
theorem pBigInvR_sinceStart_step {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u : CSys} (hu : PBigInv u)
    (hcov : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
      b ∈ u.ref.sinceStart)
    {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v) :
    ∀ b cell, v.ref.cells b = some cell → cell.state ≠ .freed →
      b ∈ v.ref.sinceStart := by
  obtain ⟨-, -, hform⟩ := cstep_pBig_class hM hc hf hpw hu hstep
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero hu hstarted
    subst hc0
    rename_i iS rS lS
    cases rS with
    | none =>
      intro b cell hb hne
      exact hcov b cell hb hne
    | some st0 =>
      have hf0 : PBigForm u.ref st0 := hform st0 (by
        simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
          List.append_assoc, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl True.intro)
      rcases hf0 with ⟨c', dd', rd', rfl, -⟩ | ⟨c', cell', w', rfl, -⟩ |
        ⟨c', pc', n', cell', w', sc', ds', rfl, -⟩ | ⟨cell', w', rfl⟩ | ⟨m', rfl, -, -⟩ | rfl |
        ⟨l', rfl⟩ | ⟨cap', ev', aa', dd'', cell'', rfl, -, hUs, -, -, -, -, -, -, -, -, -, -,
          -, -, -⟩ |
        ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', rfl, -, -, -, -,
          -, -, -, -, -⟩ |
        ⟨size'', label', kind', purpose', dd'', layout', exec', rfl, -, -, -, -⟩ |
        ⟨cap', dd'', shp', rfl, -, -⟩ | ⟨cap', rfl, hUs, -⟩ | ⟨cap', rfl, hUs⟩ |
        ⟨cap', rfl, hUs⟩ | ⟨cap', rfl, hUs⟩ | ⟨cap', rfl, hUs, -⟩ |
        ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', rfl, -, -, -, -, -, -, -,
          -, -, -, -⟩ |
        ⟨key', purpose', dd'', cell'', rfl, -, -, -, -, -, -⟩ |
        ⟨key', dest', dcell', dcap', rfl, -, -, -, -, -⟩ |
        ⟨aa'', bb', dd'', rfl, -, -, -, -⟩ | ⟨o', rfl, -⟩ | rfl | rfl | rfl |
        rfl | rfl | rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl | ⟨m', ch', rfl, -, -, -, -⟩ |
        ⟨m', rfl, -, -⟩ | ⟨m', rfl, -, -⟩ | ⟨m', rfl, -, -⟩ | rfl
      all_goals
        first
          | intro b cell hb hne
            exact hcov b cell hb hne
          | intro b cell hb hne
            by_cases hb0 : b = base'
            · subst hb0
              exact List.mem_cons_self _ _
            · have hcc : (Step.apply u.ref (.alloc 0 base' size' label' kind' purpose' dd''
                layout' exec' shp')).cells =
                upd u.ref.cells base' (some
                  { size := size', owner := u.ref.dom 0,
                    gen := (u.ref.cells base').elim 0 fun cell0 => cell0.gen + 1,
                    label := label', kind := kind', purpose := purpose', state := .live,
                    layout := layout', exec := exec' }) := rfl
              have hb1 : (Step.apply u.ref (.alloc 0 base' size' label' kind' purpose' dd''
                  layout' exec' shp')).cells b = some cell := hb
              rw [hcc, updAtOther _ _ hb0] at hb1
              exact List.mem_cons_of_mem _ (hcov b cell hb1 hne)
          | intro b cell hb hne
            by_cases hb0 : b = cap'.loc
            · subst hb0
              have hcc : (Step.apply u.ref (.free 0 cap' dd'' shp')).cells =
                  upd u.ref.cells cap'.loc
                    ((u.ref.cells cap'.loc).map fun (cell0 : Cell) =>
                      { cell0 with state := .freed }) := rfl
              have hb1 : (Step.apply u.ref (.free 0 cap' dd'' shp')).cells cap'.loc =
                  some cell := hb
              rw [hcc, updAtSelf] at hb1
              cases hcb : u.ref.cells cap'.loc with
              | none =>
                rw [hcb] at hb1
                cases hb1
              | some c0 =>
                rw [hcb] at hb1
                simp only [Option.map_some, Option.some.injEq] at hb1
                subst hb1
                exact absurd rfl hne
            · have hcc : (Step.apply u.ref (.free 0 cap' dd'' shp')).cells =
                  upd u.ref.cells cap'.loc
                    ((u.ref.cells cap'.loc).map fun (cell0 : Cell) =>
                      { cell0 with state := .freed }) := rfl
              have hb1 : (Step.apply u.ref (.free 0 cap' dd'' shp')).cells b = some cell := hb
              rw [hcc, updAtOther _ _ hb0] at hb1
              exact hcov b cell hb1 hne
          | intro b cell hb hne
            by_cases hb0 : b = cap'.loc
            · subst hb0
              have hcc : (Step.apply u.ref (.quarantine 0 cap')).cells =
                  upd u.ref.cells cap'.loc
                    ((u.ref.cells cap'.loc).map fun (cell0 : Cell) =>
                      { cell0 with state := .quarantined }) := rfl
              have hb1 : (Step.apply u.ref (.quarantine 0 cap')).cells cap'.loc = some cell := hb
              rw [hcc, updAtSelf] at hb1
              cases hcb : u.ref.cells cap'.loc with
              | none =>
                rw [hcb] at hb1
                cases hb1
              | some c0 =>
                rw [hcb] at hb1
                simp only [Option.map_some, Option.some.injEq] at hb1
                obtain ⟨-, c1, hc1, hlive, -⟩ := hUs
                have hcc0 : c1 = c0 := Option.some.inj (hc1.symm.trans hcb)
                have hne0 : c0.state ≠ .freed := by
                  intro hfr
                  rw [← hcc0] at hfr
                  rw [hfr] at hlive
                  cases hlive
                exact hcov _ c0 hcb hne0
            · have hcc : (Step.apply u.ref (.quarantine 0 cap')).cells =
                  upd u.ref.cells cap'.loc
                    ((u.ref.cells cap'.loc).map fun (cell0 : Cell) =>
                      { cell0 with state := .quarantined }) := rfl
              have hb1 : (Step.apply u.ref (.quarantine 0 cap')).cells b = some cell := hb
              rw [hcc, updAtOther _ _ hb0] at hb1
              exact hcov b cell hb1 hne
          | intro b cell hb hne
            by_cases hb0 : b = cap'.loc
            · subst hb0
              have hcc : (Step.apply u.ref (.revoke 0 cap')).cells =
                  upd u.ref.cells cap'.loc
                    ((u.ref.cells cap'.loc).map fun (cell0 : Cell) =>
                      { cell0 with state := .quarantined }) := rfl
              have hb1 : (Step.apply u.ref (.revoke 0 cap')).cells cap'.loc = some cell := hb
              rw [hcc, updAtSelf] at hb1
              cases hcb : u.ref.cells cap'.loc with
              | none =>
                rw [hcb] at hb1
                cases hb1
              | some c0 =>
                rw [hcb] at hb1
                simp only [Option.map_some, Option.some.injEq] at hb1
                obtain ⟨-, c1, hc1, hlive, -⟩ := hUs
                have hcc0 : c1 = c0 := Option.some.inj (hc1.symm.trans hcb)
                have hne0 : c0.state ≠ .freed := by
                  intro hfr
                  rw [← hcc0] at hfr
                  rw [hfr] at hlive
                  cases hlive
                exact hcov _ c0 hcb hne0
            · have hcc : (Step.apply u.ref (.revoke 0 cap')).cells =
                  upd u.ref.cells cap'.loc
                    ((u.ref.cells cap'.loc).map fun (cell0 : Cell) =>
                      { cell0 with state := .quarantined }) := rfl
              have hb1 : (Step.apply u.ref (.revoke 0 cap')).cells b = some cell := hb
              rw [hcc, updAtOther _ _ hb0] at hb1
              exact hcov b cell hb1 hne
          | intro b cell hb hne
            have hb1 : (Step.apply u.ref .crash).cells b = some cell := hb
            have hcc : (Step.apply u.ref .crash).cells =
                fun l => (u.ref.cells l).map fun (cell0 : Cell) =>
                  { cell0 with state := .freed } := rfl
            rw [hcc] at hb1
            simp only [] at hb1
            cases hcb : u.ref.cells b with
            | none =>
              rw [hcb] at hb1
              cases hb1
            | some c0 =>
              rw [hcb] at hb1
              simp only [Option.map_some, Option.some.injEq] at hb1
              subst hb1
              exact absurd rfl hne
  | env houtStep =>
    rcases outsideStep_pBig_class hf hu.started hu.devPending houtStep with
      (⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩)
    · intro b cell hb hne
      exact hcov b cell hb hne
    · intro b cell hb hne
      have hcc : (Step.apply u.ref .crash).cells =
          fun l => (u.ref.cells l).map fun (cell0 : Cell) => { cell0 with state := .freed } := rfl
      rw [hcc] at hb
      simp only [] at hb
      cases hcb : u.ref.cells b with
      | none =>
        rw [hcb] at hb
        cases hb
      | some c0 =>
        rw [hcb] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        exact absurd rfl hne
    · intro b cell hb hne
      exact hcov b cell hb hne
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    intro b cell hb hne
    exact hcov b cell hb hne
  | noise htouches =>
    intro b cell hb hne
    exact hcov b cell hb hne
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1
