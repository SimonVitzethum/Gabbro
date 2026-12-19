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
    h18, h19, h20, h21, h22, h23, h24, h25⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    ?_, ?_, h20, h21, h22, h23, h24, h25⟩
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
    {c c' : Ctx} {shp : Label} (hshp : shp = 0) :
    OutRefInv hw (Step.apply s (.preempt c c' shp)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_,
    by show s.shapeLab ||| shp = 0; simp only [h14, hshp, Nat.or_zero], h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩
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
    h18, h19, h20, h21, h22, h23, h24, h25⟩ := hs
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
    fun c => rfl, rfl⟩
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

/-- The held fact of the reference invariant, read off its thirteenth component. -/
theorem outRefInv_held {hw : Hw} {s : State} (hs : OutRefInv hw s) :
    ∀ c cap, cap ∈ s.held c → cap.write = true ∧ ∃ cell, s.cells cap.loc = some cell ∧
      cap.gen = cell.gen ∧ (cell.state = .live ∨ (cell.state = .quarantined ∧ (cap.loc, cap.gen) ∈ s.revoked)) :=
  hs.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The started fact of the reference invariant. -/
theorem outRefInv_started {hw : Hw} {s : State} (hs : OutRefInv hw s) :
    ∀ c, s.started c = decide (c = 0) :=
  hs.1

/-- Outside-step classification at `p_out` from a free start. -/
theorem out_env_free {hw : Hw} (hconf1 : hw.confined 1 = true)
    (hdma : hw.dmaCoherent = true) (hflush : hw.iommuFlushOnRevoke = true)
    (hf : hw.faults = false)
    {u : CSys} (hu : InvOutFree hw u) {r : Step}
    (hOut : OutsideStep (Decl.ofText p_out) hw hw.confined hw.faults hw.crashes
      u.ref r) :
    InvOutFree hw ⟨r.apply u.ref, afterOutside (elaborateText p_out) r u.ctl, u.uarch,
      u.timeline⟩ ∧ OutEvForm hw u (some (.env r)) := by
  have hu' := hu
  obtain ⟨href, hother, hendedOther, hbook, hpcrange, hreg3f, hreg0f, hreg2f,
    hphase⟩ := hu
  have href0 := href
  have hout1 : (Decl.ofText p_out).outside 1 = true := pOut_decl.1
  have houtne : ∀ c, c ≠ 1 → (Decl.ofText p_out).outside c = false := pOut_decl.2.1
  have hclear1 : (Decl.ofText p_out).clearance 1 = 0 := pOut_decl.2.2
  have hql : ∀ q, (Decl.ofText p_out).qlabel q = 0 := out_decl_qlabel
  cases r with
  | alloc c base size label kind pup dur layout exec shape =>
    simp only [OutsideStep] at hOut
    obtain ⟨houtc, hdur0, hshapeeq, hkind, hsizepos, hexecfalse, hlabelclear, -, hdisj,
      hfreedbase, hlayout, hbasealign, hsizealign, hbound⟩ := hOut
    have hc1 : c = 1 := by
      by_contra hc
      rw [houtne c hc] at houtc
      cases houtc
    subst hc1
    subst hdur0
    have hlab0 : label = 0 := hlabelclear.trans hclear1
    have hshape0 : shape = 0 := hshapeeq.trans hlab0
    subst hlab0
    subst hshape0
    subst hkind
    subst hexecfalse
    subst hlayout
    refine ⟨⟨@outRefInv_allocCell hw u.ref href0 1 base size pup 0 hsizepos hsizealign hbasealign hdisj hfreedbase
        hbound, hother, hendedOther, hbook, hpcrange, hreg3f, hreg0f, hreg2f, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨base, size, pup, rfl, hsizepos, hbasealign, hsizealign, hbound,
          hdisj, hfreedbase⟩))))))))))))⟩
    intro hendedv
    have hph := hphase hendedv
    refine ⟨?_, hph.2.1, ?_, ?_, ?_, hph.2.2.2.2.2.1, ?_⟩
    · intro hpc10
      rcases hph.1 hpc10 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | hfail
      · refine Or.inl ⟨hreg9eq, b, g, hcap1, ?_, hheld0⟩
        obtain ⟨cell, hcells, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp,
          hown, halign2, hbnd⟩ := hprog
        have hne : base ≠ b := by
          intro hb
          subst hb
          have hfr := hfreedbase cell hcells
          rw [hstate] at hfr
          cases hfr
        refine ⟨cell, ?_, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp, hown,
          halign2, hbnd⟩
        change upd u.ref.cells base _ b = some cell
        rw [updAtOther _ _ (Ne.symm hne)]
        exact hcells
      · exact Or.inr hfail
    · intro hpc12
      obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hph.2.2.1 hpc12
      refine ⟨b, g, hcap1, hreg9eq, ?_, hheld0⟩
      obtain ⟨cell, hcells, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp,
        hown, halign2, hbnd⟩ := hprog
      have hne : base ≠ b := by
        intro hb
        subst hb
        have hfr := hfreedbase cell hcells
        rw [hstate] at hfr
        cases hfr
      refine ⟨cell, ?_, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp, hown,
        halign2, hbnd⟩
      change upd u.ref.cells base _ b = some cell
      rw [updAtOther _ _ (Ne.symm hne)]
      exact hcells
    · intro hpc17
      obtain ⟨b, g, hcap1, hprog⟩ := hph.2.2.2.1 hpc17
      refine ⟨b, g, hcap1, ?_⟩
      obtain ⟨cell, hcells, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp,
        hown, halign2, hbnd⟩ := hprog
      have hne : base ≠ b := by
        intro hb
        subst hb
        have hfr := hfreedbase cell hcells
        rw [hstate] at hfr
        cases hfr
      refine ⟨cell, ?_, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp, hown,
        halign2, hbnd⟩
      change upd u.ref.cells base _ b = some cell
      rw [updAtOther _ _ (Ne.symm hne)]
      exact hcells
    · intro hpc19
      rcases hph.2.2.2.2.1 hpc19 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | hfail
      · refine Or.inl ⟨hreg9eq, b, g, hcap1, ?_, hheld0⟩
        obtain ⟨cell, hcells, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp,
          hown, halign2, hbnd⟩ := hprog
        have hne : base ≠ b := by
          intro hb
          subst hb
          have hfr := hfreedbase cell hcells
          rw [hstate] at hfr
          cases hfr
        refine ⟨cell, ?_, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp, hown,
          halign2, hbnd⟩
        change upd u.ref.cells base _ b = some cell
        rw [updAtOther _ _ (Ne.symm hne)]
        exact hcells
      · exact Or.inr hfail
    · intro hpc21
      obtain ⟨b, g, hcap1, hprog, hheld0⟩ := hph.2.2.2.2.2.2 hpc21
      refine ⟨b, g, hcap1, ?_, hheld0⟩
      obtain ⟨cell, hcells, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp,
        hown, halign2, hbnd⟩ := hprog
      have hne : base ≠ b := by
        intro hb
        subst hb
        have hfr := hfreedbase cell hcells
        rw [hstate] at hfr
        cases hfr
      refine ⟨cell, ?_, hstate, hgen, hsize, hkind2, hlab2, hlay, hexec2, hpurp, hown,
        halign2, hbnd⟩
      change upd u.ref.cells base _ b = some cell
      rw [updAtOther _ _ (Ne.symm hne)]
      exact hcells
  | free => cases hOut
  | access c cap ev a dur =>
    simp only [OutsideStep] at hOut
    obtain ⟨houtc, hcoh, hconfpath, hevctx, hkind, horder, hrf, hlab, ha, hdur, hval,
      hreadval⟩ := hOut
    have hc1 : c = 1 := by
      by_contra hc
      rw [houtne c hc] at houtc
      cases houtc
    subst hc1
    subst ha
    subst hdur
    obtain ⟨hheldmem, -, hpathdisj⟩ := hconfpath hconf1
    have hwr : cap.write = true := (outRefInv_held href0 1 cap hheldmem).1
    refine ⟨⟨@outRefInv_access_label0 hw u.ref href0 1 cap ev none 0 hlab, hother, hendedOther, hbook, hpcrange,
      hreg3f, hreg0f, hreg2f, fun h => hphase h⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨cap, ev, rfl, hevctx, hlab, hval, hkind, horder, hrf, hwr⟩))))))))⟩
  | send => cases hOut
  | recv c m =>
    simp only [OutsideStep] at hOut
    obtain ⟨hst, hl, hp⟩ := hOut
    have hc0 : c = 0 := by
      have hdec : decide (c = 0) = true := by
        rw [← href0.1 c]
        exact hst
      simp only [decide_eq_true_eq] at hdec
      exact hdec
    subst hc0
    rw [hql m.qid] at hl
    exact ⟨⟨outRefInv_recv href0 hl hp, hother, hendedOther, hbook, hpcrange, hreg3f,
      hreg0f, hreg2f, fun h => hphase h⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl,
        hp⟩)))))))))⟩
  | grant c dd cap a shp =>
    simp only [OutsideStep] at hOut
    obtain ⟨houtc, houtdd, husable, ha, hshp, hdev⟩ := hOut
    have hc1 : c = 1 := by
      by_contra hc
      rw [houtne c hc] at houtc
      cases houtc
    subst hc1
    subst ha
    have hshp0 : shp = 0 := hshp.trans hclear1
    subst hshp0
    have hddne : dd ≠ 1 := by
      intro hh
      subst hh
      rw [hout1] at houtdd
      cases houtdd
    have hwr : cap.write = true := (outRefInv_held href0 1 cap husable.1).1
    obtain ⟨cell, hcells, hstate, hgen⟩ := husable.2
    refine ⟨⟨@outRefInv_grant hw u.ref href0 1 dd cap none hwr ⟨cell, hcells, hgen, hstate⟩, hother, hendedOther,
      hbook, hpcrange, hreg3f, hreg0f, hreg2f, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨dd, cap, rfl, hddne, hwr, husable⟩)))))))))))))⟩
    intro hendedv
    have hph := hphase hendedv
    have hheld0T : ∀ b g : Nat, (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0 →
        (⟨b, g, true⟩ : Cap) ∈ (Step.apply u.ref (.grant 1 dd cap none 0)).held 0 := by
      intro b g hmem
      by_cases hdd0 : dd = 0
      · subst hdd0
        change (⟨b, g, true⟩ : Cap) ∈ upd (upd u.ref.held 1
          ((u.ref.held 1).filter fun x => decide (x ≠ cap))) 0 (cap :: u.ref.held 0) 0
        rw [updAtSelf]
        exact List.mem_cons_of_mem _ hmem
      · change (⟨b, g, true⟩ : Cap) ∈ upd (upd u.ref.held 1
          ((u.ref.held 1).filter fun x => decide (x ≠ cap))) dd (cap :: u.ref.held dd) 0
        rw [updAtOther _ _ (Ne.symm hdd0), updAtOther _ _ (by omega : (0 : Nat) ≠ 1)]
        exact hmem
    refine ⟨?_, hph.2.1, ?_, ?_, ?_, hph.2.2.2.2.2.1, ?_⟩
    · intro hpc10
      rcases hph.1 hpc10 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | hfail
      · exact Or.inl ⟨hreg9eq, b, g, hcap1, hprog, hheld0T b g hheld0⟩
      · exact Or.inr hfail
    · intro hpc12
      obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hph.2.2.1 hpc12
      exact ⟨b, g, hcap1, hreg9eq, hprog, hheld0T b g hheld0⟩
    · intro hpc17
      obtain ⟨b, g, hcap1, hprog⟩ := hph.2.2.2.1 hpc17
      exact ⟨b, g, hcap1, hprog⟩
    · intro hpc19
      rcases hph.2.2.2.2.1 hpc19 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | hfail
      · exact Or.inl ⟨hreg9eq, b, g, hcap1, hprog, hheld0T b g hheld0⟩
      · exact Or.inr hfail
    · intro hpc21
      obtain ⟨b, g, hcap1, hprog, hheld0⟩ := hph.2.2.2.2.2.2 hpc21
      exact ⟨b, g, hcap1, hprog, hheld0T b g hheld0⟩
  | quarantine => cases hOut
  | endCtx => cases hOut
  | spawn => cases hOut
  | join => cases hOut
  | switchDomain => cases hOut
  | clockRead => cases hOut
  | crypto => cases hOut
  | wrap => cases hOut
  | lockAcquire => cases hOut
  | lockRelease => cases hOut
  | ask => cases hOut
  | ctEq => cases hOut
  | protect => cases hOut
  | fence => cases hOut
  | revoke => cases hOut
  | erase => cases hOut
  | mark => cases hOut
  | require => cases hOut
  | persist => cases hOut
  | crash =>
    simp only [OutsideStep] at hOut
    have hpcv : ((⟨Step.crash.apply u.ref, afterOutside (elaborateText p_out) Step.crash
        u.ctl, u.uarch, u.timeline⟩ : CSys).ctl 0).pc = 9 := out_entry_elab 0
    refine ⟨⟨outRefInv_crash href0, fun c _ => ⟨?_, ctlBook_init _ c⟩, fun c _ => rfl,
      ctlBook_init _ 0, Or.inl (out_entry_elab 0), fun h => by
        rw [hpcv] at h
        exact absurd rfl h, fun h => by
        rcases h with h | h <;> rw [hpcv] at h <;> omega, fun h => by
        rw [hpcv] at h; omega, fun _ => ⟨fun h => by rw [hpcv] at h; omega, fun h => by
        rw [hpcv] at h; omega, fun h => by
        rcases h with h | h | h | h | h <;> rw [hpcv] at h <;> omega,
        fun h => by rcases h with h | h <;> rw [hpcv] at h <;> omega,
        fun h => by rw [hpcv] at h; omega, fun h => by
        rw [hpcv] at h; omega, fun h => by
        rcases h with h | h | h <;> rw [hpcv] at h <;> omega⟩⟩, ?_⟩
    · show (Ctl.init (elaborateText p_out) _).pc = 9
      exact out_entry_elab _
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
  | clause => cases hOut
  | share c dd cap shp =>
    simp only [OutsideStep] at hOut
    obtain ⟨houtc, houtdd, husable, hshp, hdev⟩ := hOut
    have hc1 : c = 1 := by
      by_contra hc
      rw [houtne c hc] at houtc
      cases houtc
    subst hc1
    have hshp0 : shp = 0 := hshp.trans hclear1
    subst hshp0
    have hddne : dd ≠ 1 := by
      intro hh
      subst hh
      rw [hout1] at houtdd
      cases houtdd
    have hwr : cap.write = true := (outRefInv_held href0 1 cap husable.1).1
    obtain ⟨cell, hcells, hstate, hgen⟩ := husable.2
    refine ⟨⟨@outRefInv_share hw u.ref href0 1 dd cap hwr ⟨cell, hcells, hgen, hstate⟩, hother, hendedOther,
      hbook, hpcrange, hreg3f, hreg0f, hreg2f, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, cap, rfl, hddne, hwr, husable⟩))))))))))))))⟩
    intro hendedv
    have hph := hphase hendedv
    have hheld0T : ∀ b g : Nat, (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0 →
        (⟨b, g, true⟩ : Cap) ∈ (Step.apply u.ref (.share 1 dd cap 0)).held 0 := by
      intro b g hmem
      by_cases hdd0 : dd = 0
      · subst hdd0
        change (⟨b, g, true⟩ : Cap) ∈ upd u.ref.held 0 (cap :: u.ref.held 0) 0
        rw [updAtSelf]
        exact List.mem_cons_of_mem _ hmem
      · change (⟨b, g, true⟩ : Cap) ∈ upd u.ref.held dd (cap :: u.ref.held dd) 0
        rw [updAtOther _ _ (Ne.symm hdd0)]
        exact hmem
    refine ⟨?_, hph.2.1, ?_, ?_, ?_, hph.2.2.2.2.2.1, (fun hpc21 => by obtain ⟨b, g, hcap1, hprog, hheld0⟩ := hph.2.2.2.2.2.2 hpc21; exact ⟨b, g, hcap1, hprog, hheld0T b g hheld0⟩)⟩
    · intro hpc10
      rcases hph.1 hpc10 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | hfail
      · exact Or.inl ⟨hreg9eq, b, g, hcap1, hprog, hheld0T b g hheld0⟩
      · exact Or.inr hfail
    · intro hpc12
      obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hph.2.2.1 hpc12
      exact ⟨b, g, hcap1, hreg9eq, hprog, hheld0T b g hheld0⟩
    · intro hpc17
      obtain ⟨b, g, hcap1, hprog⟩ := hph.2.2.2.1 hpc17
      exact ⟨b, g, hcap1, hprog⟩
    · intro hpc19
      rcases hph.2.2.2.2.1 hpc19 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | hfail
      · exact Or.inl ⟨hreg9eq, b, g, hcap1, hprog, hheld0T b g hheld0⟩
      · exact Or.inr hfail
  | fault =>
    simp only [OutsideStep, hf, Bool.false_eq_true, false_and] at hOut
  | lockWait => cases hOut
  | tick => cases hOut
  | touch => cases hOut
  | spec => cases hOut
  | noise => cases hOut
  | writeBack l =>
    refine ⟨⟨href0, hother, hendedOther, hbook, hpcrange, hreg3f, hreg0f, hreg2f,
      fun h => hphase h⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))))))))))))⟩
  | glitch => cases hOut
  | preempt c c' shp =>
    simp only [OutsideStep] at hOut
    obtain ⟨houtc, houtc', hst', hend', hnoSig, _hshpEq⟩ := hOut
    have hc1 : c = 1 := by
      by_contra hc
      rw [houtne c hc] at houtc
      cases houtc
    subst hc1
    have hc'0 : c' = 0 := by
      have hdec : decide (c' = 0) = true := by
        rw [← href0.1 c']
        exact hst'
      simp only [decide_eq_true_eq] at hdec
      exact hdec
    subst hc'0
    have hshp0 : shp = 0 := by
      have hzero : ∀ h ∈ u.ref.held 0, cellLabel u.ref h = 0 := by
        intro h hh
        obtain ⟨_, cell, hcells, hgen, hst⟩ :=
          href0.2.2.2.2.2.2.2.2.2.2.2.2.1 0 h hh
        have hlab : cell.label = 0 :=
          (href0.2.2.2.2.2.2.2.2.2.1 h.loc cell hcells).2.2.2.2.2.2.1
        have hne : cell.state ≠ .freed := by
          rcases hst with h1 | ⟨h1, -⟩ <;> rw [h1] <;> intro hh2 <;> cases hh2
        unfold cellLabel
        rw [hcells]
        dsimp only
        rw [if_pos ⟨hgen.symm, hne⟩]
        exact hlab
      have hfold : ∀ (l : List Cap) (a : Nat), a = 0 →
          (∀ h ∈ l, cellLabel u.ref h = 0) →
          l.foldl (fun acc h => joinLabel acc (cellLabel u.ref h)) a = 0 := by
        intro l
        induction l with
        | nil => intro a ha _; exact ha
        | cons h t ih =>
          intro a ha hl
          simp only [List.foldl_cons, joinLabel, ha,
            hl h List.mem_cons_self, Nat.zero_or]
          exact ih 0 rfl (fun x hx => hl x (List.mem_cons_of_mem h hx))
      rw [_hshpEq, hclear1]
      simp only [joinLabel, Nat.or_zero]
      exact hfold _ 0 rfl hzero
    refine ⟨⟨outRefInv_preempt href0 hshp0, hother, ?_, hbook, hpcrange, hreg3f, hreg0f, hreg2f,
      ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨⟨shp, rfl, hshp0⟩, hnoSig⟩)))))))))))⟩
    · intro x hx
      change upd u.ref.ended 0 true x = false
      rw [updAtOther _ _ hx]
      exact hendedOther x hx
    · intro h
      have ht : (Step.apply u.ref (.preempt 1 0 shp)).ended 0 = true := by
        change upd u.ref.ended 0 true 0 = true
        rw [updAtSelf]
      rw [ht] at h
      cases h
  | allocFail => cases hOut
  | devWrite c via ev =>
    simp only [OutsideStep] at hOut
    obtain ⟨-, hdmaF, -⟩ := hOut
    rw [hdma] at hdmaF
    cases hdmaF
  | drainDev l =>
    simp only [OutsideStep] at hOut
    obtain ⟨hdmaF, -⟩ := hOut
    rw [hdma] at hdmaF
    cases hdmaF
  | flushDev c loc gen =>
    simp only [OutsideStep] at hOut
    have hc1 : c = 1 := by
      by_contra hc
      rw [houtne c hc] at hOut
      cases hOut
    subst hc1
    exact ⟨⟨href0, hother, hendedOther, hbook, hpcrange, hreg3f, hreg0f, hreg2f,
      fun h => hphase h⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl
        ⟨loc, gen, rfl⟩)))))))))))⟩
end Gabbro.Core.Goal.M1.Ac
