module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutActD
public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutRefInvA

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
  | preempt c c' =>
    simp only [OutsideStep] at hOut
    obtain ⟨houtc, houtc', hst', hend', hnoSig⟩ := hOut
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
    refine ⟨⟨outRefInv_preempt href0, hother, ?_, hbook, hpcrange, hreg3f, hreg0f, hreg2f,
      ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨rfl, hnoSig⟩)))))))))))⟩
    · intro x hx
      change upd u.ref.ended 0 true x = false
      rw [updAtOther _ _ hx]
      exact hendedOther x hx
    · intro h
      have ht : (Step.apply u.ref (.preempt 1 0)).ended 0 = true := by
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
    exact ⟨⟨outRefInv_flushDev href0, hother, hendedOther, hbook, hpcrange, hreg3f, hreg0f, hreg2f,
      fun h => hphase h⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl
        ⟨loc, gen, rfl⟩)))))))))))⟩
end Gabbro.Core.Goal.M1.Ac
