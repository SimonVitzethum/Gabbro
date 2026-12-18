module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemPredA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Crash scoping and the since-start tracking fact for `p_mem` (assignment K3-W2b):
  the handle of the allocated cell is created in the current start (the allocation
  conses its base onto `sinceStart`, a crash clears it and frees every cell), so a
  classified access of context `0` uses a cell created in this start. An allocation
  meets no durable region (`durableOfText p_mem = none`).
-/

/-- The per-step crash-scoping predicate of `CrashScoped`. -/
def MemCrashPred (outside : Ctx → Bool) (dur : Option (Nat × Nat)) (s : State)
    (st : Step) : Prop :=
  (outside st.ctx = false → ∀ cap, st.capUsed = some cap →
    cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen) ∧
  ∀ c base size label kind purpose d ly ex shp b n,
    st = .alloc c base size label kind purpose d ly ex shp → dur = some (b, n) →
    base < b + n → b < base + size → base = b ∧ size = n

/-- A live cell of an invariant state at an address at or after the allocation line
    lies in `sinceStart`, given the same for the handle in register `1`; before that
    line every cell is freed. -/
theorem mem_sinceStart_aux {base : Nat} {u : CSys} (hu : MemInv base u)
    (hP : ∀ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ → ∀ cell, u.ref.cells b = some cell →
      cell.state = .live → b ∈ u.ref.sinceStart)
    {b : Nat} {cell : Cell} (hc : u.ref.cells b = some cell)
    (hstate : cell.state = .live) : b ∈ u.ref.sinceStart := by
  obtain ⟨href, hpcInv, -, -, -, -, -, -, -, -, -, hfreed, hcellInv⟩ := hu
  by_cases hle : base + 2 ≤ (u.ctl 0).pc
  · have hsucc1 : ∃ b2 g2 cell2, (u.ctl 0).cap 1 = ⟨b2, g2, true⟩ ∧
        u.ref.cells b2 = some cell2 ∧ cell2.state = .live := by
      rcases hcellInv.2 hle with hs | hf
      · obtain ⟨b2, g2, hcap2, ⟨cell2, hcells2, hstate2, -, -⟩, -, -, -, -, -, -, -⟩ := hs
        exact ⟨b2, g2, cell2, hcap2, hcells2, hstate2⟩
      · exfalso
        simp only [hf.2.2.2.2.1 b cell hc, reduceCtorEq] at hstate
    obtain ⟨b2, g2, cell2, hcap2, hcells2, hstate2⟩ := hsucc1
    have hbb : b = b2 := href.2.2.2.2.2.2.1 b b2 cell cell2 hc hstate hcells2 hstate2
    subst hbb
    exact hP b g2 hcap2 cell hc hstate
  · rcases hpcInv with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
    · rw [hfreed (Or.inl hpc) b cell hc] at hstate
      cases hstate
    · rw [hfreed (Or.inr hpc) b cell hc] at hstate
      cases hstate
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

    · exfalso; omega
    · exfalso; omega
/-- At every event of a `p_mem` step, the next state keeps the since-start fact and
    the emitted steps are crash-scoped. -/
theorem mem_crash_event {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} {e : Option CEv} {v : CSys} (hu : MemInv base u)
    (hstep : CStep (M.code txt) (M.decl txt) h u e v)
    (hP : ∀ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ → ∀ cell, u.ref.cells b = some cell →
      cell.state = .live → b ∈ u.ref.sinceStart) :
    (∀ b g, (v.ctl 0).cap 1 = ⟨b, g, true⟩ → ∀ cell, v.ref.cells b = some cell →
      cell.state = .live → b ∈ v.ref.sinceStart) ∧
    AllSteps u.ref (CEv.emit e) (MemCrashPred (M.decl txt).outside (durableOfText txt)) := by
  have hu0 := hu
  obtain ⟨hinv, hev, -⟩ := cstep_mem_class F hf hc hu hstep
  have hstepNone : ∀ {s : State} {st : Step}, st.capUsed = none →
      MemCrashPred (M.decl txt).outside (durableOfText txt) s st := by
    intro s st hcu
    refine ⟨?_, ?_⟩
    · intro _ cap hcap
      rw [hcu] at hcap
      cases hcap
    · intro _ _ _ _ _ _ _ _ _ _ _ _ hst hd _ _
      rw [F.durableF] at hd
      cases hd
  obtain ⟨href, -, -, -, -, -, -, -, -, -, -, hfreed, hcellInv⟩ := hu
  rcases hev with ⟨d, cell, w, rfl, -⟩ | ⟨ba, d, shp, cell, w, rfl, hpc, hb⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨b, g, d, cell, w, rfl, hpc, hcap⟩ | ⟨b, g, d, cell, w, rfl, hpc, hcap⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pcs, ns, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨l, rfl⟩
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl) allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 (some (.alloc 0 ba 512 0 .data 0 d
        (fun _ => some (0, 1)) false shp)) false d cell w false)) =
        [.alloc 0 ba 512 0 .data 0 d (fun _ => some (0, 1)) false shp, .tick 0 d false,
          .touch 0 cell w] := rfl
    have hss : v.ref.sinceStart = ba :: u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      by_cases hb2 : b = ba
      · subst hb2
        exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        have hcv : v.ref.cells b = u.ref.cells b := by
          rw [ref_after_emit hstep, hemit]
          change upd u.ref.cells ba (some _) b = u.ref.cells b
          rw [updAtOther _ _ hb2]
        have hcu : u.ref.cells b = some cell2 := by
          rw [← hcv]
          exact hc2
        rw [hfreed (Or.inr hpc) b cell2 hcu] at hstate2
        cases hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl)
        (allSteps_cons (hstepNone rfl) allSteps_nil))
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl) allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl) allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) true d cell w false)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d,
          .tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hsucc1 : ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧
        (∃ cell, u.ref.cells b = some cell ∧ cell.state = .live ∧ cell.gen = g ∧
          cell.size = 512) ∧
        (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0 ∧ b + 512 ≤ 2 ^ 64 := by
      rcases hcellInv.2 (by omega) with hs | hf
      · obtain ⟨b', g', hcap1', hcellb', hheld', hb512', -, -, -, -, -⟩ := hs
        exact ⟨b', g', hcap1', hcellb', hheld', hb512'⟩
      · exfalso
        rw [hcap] at hf
        cases hf.1
    obtain ⟨b2, g2, hcap2, ⟨cellb, hcellsb, hstateb, hgenb, -⟩, hheld, -⟩ := hsucc1
    have hbb : b = b2 := (congrArg Cap.loc (hcap2.symm.trans hcap)).symm
    have hgg : g = g2 := (congrArg Cap.gen (hcap2.symm.trans hcap)).symm
    subst hbb
    subst hgg
    refine ⟨?_, ?_⟩
    · intro b3 g3 _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b3]; exact hc2) hstate2
    · rw [hemit]
      refine allSteps_cons ⟨?_, ?_⟩ (allSteps_cons (hstepNone rfl)
        (allSteps_cons (hstepNone rfl) allSteps_nil))
      · intro _ cap hcapu
        have hcapEq : cap = ⟨b, g, true⟩ := (Option.some.inj hcapu).symm
        subst hcapEq
        exact ⟨hP b g hcap cellb hcellsb hstateb, cellb, hcellsb, hgenb⟩
      · intro _ _ _ _ _ _ _ _ _ _ _ _ hst hd _ _
        rw [F.durableF] at hd
        cases hd
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d)) true d cell w false)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d,
          .tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hsucc1 : ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧
        (∃ cell, u.ref.cells b = some cell ∧ cell.state = .live ∧ cell.gen = g ∧
          cell.size = 512) ∧
        (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0 ∧ b + 512 ≤ 2 ^ 64 := by
      rcases hcellInv.2 (by omega) with hs | hf
      · obtain ⟨b', g', hcap1', hcellb', hheld', hb512', -, -, -, -, -⟩ := hs
        exact ⟨b', g', hcap1', hcellb', hheld', hb512'⟩
      · exfalso
        rw [hcap] at hf
        cases hf.1
    obtain ⟨b2, g2, hcap2, ⟨cellb, hcellsb, hstateb, hgenb, -⟩, hheld, -⟩ := hsucc1
    have hbb : b = b2 := (congrArg Cap.loc (hcap2.symm.trans hcap)).symm
    have hgg : g = g2 := (congrArg Cap.gen (hcap2.symm.trans hcap)).symm
    subst hbb
    subst hgg
    refine ⟨?_, ?_⟩
    · intro b3 g3 _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b3]; exact hc2) hstate2
    · rw [hemit]
      refine allSteps_cons ⟨?_, ?_⟩ (allSteps_cons (hstepNone rfl)
        (allSteps_cons (hstepNone rfl) allSteps_nil))
      · intro _ cap hcapu
        have hcapEq : cap = ⟨b, g, true⟩ := (Option.some.inj hcapu).symm
        subst hcapEq
        exact ⟨hP b g hcap cellb hcellsb hstateb, cellb, hcellsb, hgenb⟩
      · intro _ _ _ _ _ _ _ _ _ _ _ _ hst hd _ _
        rw [F.durableF] at hd
        cases hd
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl) allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨512, 0, 512⟩ 0 false none))
        true d cell w false)) =
        [.send 0 ⟨512, 0, 512⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl)
        (allSteps_cons (hstepNone rfl) allSteps_nil))
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl) allSteps_nil)
  · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) allSteps_nil
  · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
    have hcv : v.ref.cells = fun l => (u.ref.cells l).map
        (fun c => { c with state := CellState.freed }) := by
      funext l
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hcv] at hc2
      change (u.ref.cells b).map (fun c => { c with state := CellState.freed }) =
        some cell2 at hc2
      cases hcb : u.ref.cells b with
      | none =>
        simp only [hcb, Option.map_none] at hc2
        cases hc2
      | some c0 =>
        simp only [hcb, Option.map_some, Option.some.injEq] at hc2
        subst hc2
        cases hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) allSteps_nil
  · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) allSteps_nil
  · have hemit : CEv.emit (some (.spec 0 pcs ns cell w sc ds)) =
        [.spec 0 pcs ns cell w sc ds] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) allSteps_nil
  · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) allSteps_nil
  · have hemit : CEv.emit (some (.act 0 (some (.allocFail 0 512 0 .data 0 d
        (fun _ => some (0, 1)) false)) false d cell w false)) =
        [.allocFail 0 512 0 .data 0 d (fun _ => some (0, 1)) false, .tick 0 d false,
          .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl)
        (allSteps_cons (hstepNone rfl) allSteps_nil))
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl) allSteps_nil)
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) (allSteps_cons (hstepNone rfl) allSteps_nil)

  · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) allSteps_nil

/-- Crash scoping of a `p_mem` run. -/
  · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
    have hceq : ∀ l, v.ref.cells l = u.ref.cells l := fun l => by
      rw [ref_after_emit hstep, hemit]
      rfl
    have hss : v.ref.sinceStart = u.ref.sinceStart := by
      rw [ref_after_emit hstep, hemit]
      rfl
    refine ⟨?_, ?_⟩
    · intro b g _ cell2 hc2 hstate2
      rw [hss]
      exact mem_sinceStart_aux hu0 hP (by rw [← hceq b]; exact hc2) hstate2
    · rw [hemit]
      exact allSteps_cons (hstepNone rfl) allSteps_nil

theorem mem_crashScoped {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step txt h) (M.init txt) es u) :
    CrashScoped (durableOfText txt) (M.decl txt).outside (M.start txt)
      (emitted CEv.emit es) := by
  have key : ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, MemInv base s →
      (∀ b g, (s.ctl 0).cap 1 = ⟨b, g, true⟩ → ∀ cell, s.ref.cells b = some cell →
        cell.state = .live → b ∈ s.ref.sinceStart) →
      ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
      MemInv base u ∧
      (∀ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ → ∀ cell, u.ref.cells b = some cell →
        cell.state = .live → b ∈ u.ref.sinceStart) ∧
      AllSteps s.ref (emitted CEv.emit es)
        (MemCrashPred (M.decl txt).outside (durableOfText txt)) := by
    intro s es u hs hP hr
    induction hr with
    | refl s =>
      exact ⟨hs, hP, allSteps_nil⟩
    | cons e hstep _ ih =>
      obtain ⟨hPv, hsteps⟩ := mem_crash_event F hf hc hs hstep hP
      have hinv0 := (cstep_mem_class F hf hc hs hstep).1
      obtain ⟨ihinv, ihP, ihall⟩ := ih hinv0 hPv
      refine ⟨ihinv, ihP, ?_⟩
      have hafter := ref_after_emit hstep
      rw [hafter] at ihall
      simp only [emitted, List.flatMap_cons]
      exact allSteps_append hsteps ihall
  exact (key (memInv_init F) (by
    intro b g _ cell hc _
    cases hc) hr).2.2

end Gabbro.Core.Goal.M1.Inout
