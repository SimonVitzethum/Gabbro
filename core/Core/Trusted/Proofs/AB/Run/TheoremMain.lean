module

public import Core.Trusted.Proofs.AB.Run.Theorem

/- Every run of A that keeps A's guarantees, read as events, is an execution of B: the main
   reading theorem, split out of `Theorem` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

theorem readX_executionOf {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys} (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u)
    (hg : RunGuarantees decl (State.empty dom dR) (emitted CEv.emit es) hw)
    (hconf : Gabbro.Core.Axiomatic.Confined (readX dom dR (emitted CEv.emit es)))
    (hsh : SharesConfined (readX dom dR (emitted CEv.emit es))) :
    ExecutionOf code hw decl.outside decl.device decl.clearance dom
      (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR) := by
  have horig := (reaches_origin hreach (fun _ h => absurd h List.not_mem_nil)).2
  have hR : RunOk decl hw dom dR (emitted CEv.emit es) := ⟨horig, hg⟩
  have hdom := hR.wf.domain
  refine ⟨rfl, rfl, hR.wf, rfl, reading_runtime horig hg, reading_faults horig, reading_crashes horig,
    fun _ => reading_mca decl.outside (reading_hb_forward horig hg), reading_noise horig, reading_writeBack horig,
    reading_drainDev horig, reading_devWrite horig,
    fun c => ⟨evsFrom (readX dom dR (emitted CEv.emit es)) c 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, rfl⟩
  · exact fun i e he hc => (mem_evsFrom hdom _ 0 rfl (i, e)).mpr ⟨Nat.zero_le _, he, mine_iff.mpr hc⟩
  · exact fun p hp => have h := (mem_evsFrom hdom _ 0 rfl p).mp hp; ⟨h.2.1, mine_iff.mp h.2.2⟩
  · refine (evsFrom_sorted _ c _ 0 rfl).1.imp_of_mem (fun {a b} ha hb hab => ?_)
    obtain ⟨_, ha2, ha3⟩ := (mem_evsFrom hdom _ 0 rfl a).mp ha
    obtain ⟨_, hb2, hb3⟩ := (mem_evsFrom hdom _ 0 rfl b).mp hb
    exact hb_of_mine hR hab ha2 ha3 hb2 hb3
  · intro hc
    refine ⟨sim_run hR c hc _ es u hreach 0 (Nat.zero_le _) rfl rfl (simInv_init code hw dom _ c)
      (timeInv_init code dom _), ?_, reading_preempted hR hc, reading_between hreach hR hc⟩
    intro hc0 p hp hpnc
    obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
    have hpc : p.2.ctx = c := by
      rcases mine_iff.mp hpm with h | h
      · exact h.1
      · exact absurd h hpnc
    obtain ⟨hpl, hep⟩ := reading_at hpe
    have hctx : (emitted CEv.emit es)[p.1].ctx = c := by rw [reading_step_ctx hR hpl hep]; exact hpc
    have hnc : (emitted CEv.emit es)[p.1] ≠ .crash := by
      intro hcr
      rw [hcr] at hep
      exact hpnc hep
    have ho := origin_ctx (allSteps_at horig hpl) hnc (fun h => hc0 (by rw [← hctx]; exact h))
    rw [hctx, hc] at ho
    have hstarted : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).started c = true := by
      rcases ho with h | h
      · exact h
      · cases h
    obtain ⟨k, c0, d, hkp, hrk, hnk⟩ := started_origin dom _ c hc0 p.1 (Nat.le_of_lt hpl) hstarted
    have hek := reading_at_step (s₀ := State.empty dom dR) hrk
    have hof : p.2.ofHw = false := by
      rcases mine_iff.mp hpm with ⟨_, hof⟩ | hcr
      · exact hof
      · exact (hpnc hcr).elim
    refine ⟨k, c0, d, hek, Hb.sw (Or.inr (Or.inr (Or.inl ⟨c0, c, d, p.2, hkp, hek, hpe, hpc, hof⟩))), ?_⟩
    rintro ⟨m, hm, h1, h2⟩
    have hkm := hR.hb _ _ h1
    have hmp := hR.hb _ _ h2
    have hml : m < (emitted CEv.emit es).length := by omega
    obtain ⟨_, hme⟩ := reading_at hm
    exact hnk m hkm hmp (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])
  · intro hc p hp
    obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
    rcases mine_iff.mp hpm with hpc | hpcr
    rotate_left
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpcr)))
    obtain ⟨hpl, hep⟩ := reading_at hpe
    have hctx : (emitted CEv.emit es)[p.1].ctx = c := by rw [reading_step_ctx hR hpl hep]; exact hpc.1
    have ho := allSteps_at horig hpl
    rcases ho with ⟨c', _, _, hout, hc', _⟩ | ho | ⟨hTk, hTb⟩
    · rw [hctx] at hc'
      rw [← hc', hc] at hout
      cases hout
    · cases hr : (emitted CEv.emit es)[p.1] with
      | recv c'' m =>
        left
        rw [hr] at hctx hep
        have hcc : c'' = c := hctx
        subst hcc
        exact ⟨toMessage m, hep⟩
      | access o cap ev a dur =>
        right
        left
        rw [hr] at ho hctx hep
        obtain ⟨_, hcoh, hconf, _, hkind, horder, hrf, hlab, ha, hdur, _, _⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        subst ha
        subst hdur
        refine ⟨_, _, hep, hkind, horder, hlab, fun hwk => hcoh hwk, fun hconfc => ?_⟩
        obtain ⟨hheld, hwr, hrev⟩ := hconf hconfc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) o cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        refine ⟨holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
          hg' hgive hnone, hwr, ?_, ?_⟩
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
          · left
            intro r c' h' _shp hrp hev hbg
            obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
            obtain ⟨cap0, _shp, hr0, hh⟩ := readStep_revoke_inv hs.symm
            have hev2 : (emitted CEv.emit es)[r]? = some (.revoke c' cap0 _shp) := by
              rw [List.getElem?_eq_getElem (by omega), hr0]
            have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) r c' cap0 _shp hrp
              hev2
            obtain ⟨hb, hg⟩ := hbg
            rw [hh] at hb hg
            have hl : cap0.loc = cap.loc := hb
            have hgg : cap0.gen = cap.gen := hg
            rw [hl, hgg] at hin
            exact hnotrev hin
          · rcases hflush with hio | hnotrev
            · right
              obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, hfree, hnocr⟩ :=
                devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o cap.loc cap.gen sz hcache
              refine Or.inl ⟨r, hrlt, ?_, ?_, ?_, ?_⟩
              · rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp, hfreestep⟩ | ⟨_, hquarstep⟩
                · exact Or.inr (Or.inr ⟨c', toHandle via', _, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hrevstep)), hloc', hgen'⟩)
                · exact Or.inl ⟨c', toHandle via', d, shp, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hfreestep)), hloc', hgen'⟩
                · exact Or.inr (Or.inl ⟨c', toHandle via', _, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hquarstep)), hloc', hgen'⟩)
              · intro f hf1 hf2 hcon
                obtain ⟨_, hfstep⟩ := reading_at (hcon : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[f]? = _)
                cases hrf : (emitted CEv.emit es)[f] with
                | flushDev cf l g =>
                  simp only [hrf, readStep] at hfstep
                  cases hfstep
                  exact hfree f hf1 hf2 (by omega) hrf
                | _ =>
                  simp only [hrf, readStep] at hfstep
                  cases hfstep
              · intro k hk1 hk2 hkcon
                obtain ⟨_, hkstep⟩ := reading_at (hkcon : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[k]? = _)
                cases hrk : (emitted CEv.emit es)[k] with
                | crash => exact hnocr k hk1 hk2 (by omega) hrk
                | _ =>
                  simp only [hrk, readStep] at hkstep
                  cases hkstep
              · intro hrevk
                rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp, hfreestep⟩ | ⟨_, hquarstep⟩
                · exact hio
                · have hev : (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).event r =
                    some (.revoke hrevk.choose hrevk.choose_spec.choose hrevk.choose_spec.choose_spec.choose) := hrevk.choose_spec.choose_spec.choose_spec
                  obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                  obtain ⟨cap0, _, hr0, hh⟩ := readStep_revoke_inv hs.symm
                  have h1 : (emitted CEv.emit es)[r] = .revoke hrevk.choose cap0 _ :=
                    hr0
                  rw [h1] at hfreestep
                  cases hfreestep
                · have hev : (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).event r =
                    some (.revoke hrevk.choose hrevk.choose_spec.choose hrevk.choose_spec.choose_spec.choose) := hrevk.choose_spec.choose_spec.choose_spec
                  obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                  obtain ⟨cap0, _, hr0, hh⟩ := readStep_revoke_inv hs.symm
                  have h1 : (emitted CEv.emit es)[r] = .revoke hrevk.choose cap0 _ :=
                    hr0
                  rw [h1] at hquarstep
                  cases hquarstep
            · left
              intro r c' h' shp hrp hev hbg
              obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
              obtain ⟨cap0, _, hr0, hh⟩ := readStep_revoke_inv hs.symm
              have hev2 : (emitted CEv.emit es)[r]? = some (.revoke c' cap0 shp) := by
                rw [List.getElem?_eq_getElem (by omega), hr0]
                have hs2 := hs
                rw [hr0] at hs2
                simp only [readStep, Option.some.injEq] at hs2
                injection hs2 with _ _ hshp
                rw [hshp]
              have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) r c' cap0 shp hrp
                hev2
              obtain ⟨hb, hg⟩ := hbg
              rw [hh] at hb hg
              have hl : cap0.loc = cap.loc := hb
              have hgg : cap0.gen = cap.gen := hg
              rw [hl, hgg] at hin
              exact hnotrev hin
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
          · obtain ⟨a, c', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) cap.loc cellU hcellU
            refine ⟨a, c', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, ⟨hpg.1, fun _ => hpg.2⟩⟩
            show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
              some (.alloc c' cap.loc cellU.size cap.gen cellU.owner cellU.label
                (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
            rw [hgenU]
            exact he
          · obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, -, -⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o cap.loc cap.gen sz hcache
            obtain ⟨a, c'', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) r (by omega) cap.loc cellU hcellU
            refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
            · show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                some (.alloc c'' cap.loc cellU.size cap.gen cellU.owner cellU.label
                  (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
              rw [← hgenU]
              exact he
            · rw [hszU]
              exact ⟨hpg, fun hno _ _ => absurd ⟨r, hrlt, by
                rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp2, hfreestep⟩ | ⟨_, hquarstep⟩
                · exact Or.inr (Or.inr ⟨c', toHandle via', _, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hrevstep)), hloc', hgen'⟩)
                · exact Or.inl ⟨c', toHandle via', d, shp2, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hfreestep)), hloc', hgen'⟩
                · exact Or.inr (Or.inl ⟨c', toHandle via', _, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hquarstep)), hloc', hgen'⟩)⟩ hno⟩
      | devWrite o via ev =>
        right
        right
        left
        rw [hr] at ho hctx hep
        obtain ⟨_, hdma, hkind, hconf, _, horder, _, hlab, _⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        refine ⟨toHandle via, ev, hep, hkind, hdma, horder, hlab, fun hconfc => ?_⟩
        obtain ⟨hheld, hwr, hrev⟩ := hconf hconfc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) o via hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        refine ⟨holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc)
          (fun l _ h1 h2 _ => absurd h2 (by omega)) hg' hgive hnone, hwr, ?_, ?_⟩
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
          · left
            intro r c' h' _shp hrp hev hbg
            obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
            obtain ⟨cap0, _shp, hr0, hh⟩ := readStep_revoke_inv hs.symm
            have hev2 : (emitted CEv.emit es)[r]? = some (.revoke c' cap0 _shp) := by
              rw [List.getElem?_eq_getElem (by omega), hr0]
            have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) r c' cap0 _shp hrp
              hev2
            obtain ⟨hb, hg⟩ := hbg
            rw [hh] at hb hg
            have hl : cap0.loc = via.loc := hb
            have hgg : cap0.gen = via.gen := hg
            rw [hl, hgg] at hin
            exact hnotrev hin
          · rcases hflush with hio | hnotrev
            · right
              obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, hfree, hnocr⟩ :=
                devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o via.loc via.gen sz hcache
              refine Or.inl ⟨r, hrlt, ?_, ?_, ?_, ?_⟩
              · rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp, hfreestep⟩ | ⟨_, hquarstep⟩
                · exact Or.inr (Or.inr ⟨c', toHandle via', _, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hrevstep)), hloc', hgen'⟩)
                · exact Or.inl ⟨c', toHandle via', d, shp, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hfreestep)), hloc', hgen'⟩
                · exact Or.inr (Or.inl ⟨c', toHandle via', _, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hquarstep)), hloc', hgen'⟩)
              · intro f hf1 hf2 hcon
                obtain ⟨_, hfstep⟩ := reading_at (hcon : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[f]? = _)
                cases hrf : (emitted CEv.emit es)[f] with
                | flushDev cf l g =>
                  simp only [hrf, readStep] at hfstep
                  cases hfstep
                  exact hfree f hf1 hf2 (by omega) hrf
                | _ =>
                  simp only [hrf, readStep] at hfstep
                  cases hfstep
              · intro k hk1 hk2 hkcon
                obtain ⟨_, hkstep⟩ := reading_at (hkcon : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[k]? = _)
                cases hrk : (emitted CEv.emit es)[k] with
                | crash => exact hnocr k hk1 hk2 (by omega) hrk
                | _ =>
                  simp only [hrk, readStep] at hkstep
                  cases hkstep
              · intro hrevk
                rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp, hfreestep⟩ | ⟨_, hquarstep⟩
                · exact hio
                · have hev : (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).event r =
                    some (.revoke hrevk.choose hrevk.choose_spec.choose hrevk.choose_spec.choose_spec.choose) := hrevk.choose_spec.choose_spec.choose_spec
                  obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                  obtain ⟨cap0, _, hr0, hh⟩ := readStep_revoke_inv hs.symm
                  have h1 : (emitted CEv.emit es)[r] = .revoke hrevk.choose cap0 _ :=
                    hr0
                  rw [h1] at hfreestep
                  simp only [Option.some.injEq, ↓reduceCtorEq] at hfreestep
                · have hev : (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).event r =
                    some (.revoke hrevk.choose hrevk.choose_spec.choose hrevk.choose_spec.choose_spec.choose) := hrevk.choose_spec.choose_spec.choose_spec
                  obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                  obtain ⟨cap0, _, hr0, hh⟩ := readStep_revoke_inv hs.symm
                  have h1 : (emitted CEv.emit es)[r] = .revoke hrevk.choose cap0 _ :=
                    hr0
                  rw [h1] at hquarstep
                  simp only [Option.some.injEq, ↓reduceCtorEq] at hquarstep
            · left
              intro r c' h' shp hrp hev hbg
              obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
              obtain ⟨cap0, _, hr0, hh⟩ := readStep_revoke_inv hs.symm
              have hev2 : (emitted CEv.emit es)[r]? = some (.revoke c' cap0 shp) := by
                rw [List.getElem?_eq_getElem (by omega), hr0]
                have hs2 := hs
                rw [hr0] at hs2
                simp only [readStep, Option.some.injEq] at hs2
                injection hs2 with _ _ hshp
                rw [hshp]
              have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) r c' cap0 shp hrp
                hev2
              obtain ⟨hb, hg⟩ := hbg
              rw [hh] at hb hg
              have hl : cap0.loc = via.loc := hb
              have hgg : cap0.gen = via.gen := hg
              rw [hl, hgg] at hin
              exact hnotrev hin
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
          · obtain ⟨a, c', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) via.loc cellU hcellU
            refine ⟨a, c', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, ⟨hpg.1, fun _ => hpg.2⟩⟩
            show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
              some (.alloc c' via.loc cellU.size via.gen cellU.owner cellU.label
                (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
            rw [hgenU]
            exact he
          · obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, -, -⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o via.loc via.gen sz hcache
            obtain ⟨a, c'', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) r (by omega) via.loc cellU hcellU
            refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
            · show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                some (.alloc c'' via.loc cellU.size via.gen cellU.owner cellU.label
                  (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
              rw [← hgenU]
              exact he
            · rw [hszU]
              exact ⟨hpg, fun hno _ _ => absurd ⟨r, hrlt, by
                rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp2, hfreestep⟩ | ⟨_, hquarstep⟩
                · exact Or.inr (Or.inr ⟨c', toHandle via', _, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hrevstep)), hloc', hgen'⟩)
                · exact Or.inl ⟨c', toHandle via', d, shp2, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hfreestep)), hloc', hgen'⟩
                · exact Or.inr (Or.inl ⟨c', toHandle via', _, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hquarstep)), hloc', hgen'⟩)⟩ hno⟩
      | crash =>
        rw [hr] at hep
        exact Or.inr (Or.inr (Or.inr (Or.inl hep)))
      | fault l v =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | alloc c' base size label kind purpose dur layout exec shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hdur, hshape, hkind, hpos, hexec, hlab, hdr, _, _, hly, hpb, hps, hbnd⟩ := ho
        subst hdur hshape hkind hexec hly
        have hcc : c' = c := hctx
        subst hcc
        have hgen : (((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base).elim 0
              (fun cell => cell.gen + 1) =
            (((Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).cellsAt p.1
              base).elim 0 fun c => c.2.1 + 1) := by
          rw [cellsAt_after dom dom _ p.1 (Nat.le_of_lt hpl) base]
          cases hc : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base <;> rfl
        have hdomc : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).dom c' = dom c' := by
          rcases domCase dom (emitted CEv.emit es) c' p.1 (Nat.le_of_lt hpl) with ⟨-, hdom⟩ |
            ⟨s, hs, hcase, -⟩
          · exact hdom
          · rcases hcase with ⟨c0, hs0⟩ | ⟨shp, hs0⟩ | ⟨hs0, hcrashdom⟩
            · have hconf := allSteps_at hg.outsideCleared (show s < (emitted CEv.emit es).length by omega)
              have hseq : (emitted CEv.emit es)[s] =
                  .spawn c0 c' (((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).dom c') :=
                Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hs0)
              rw [hseq] at hconf
              have hconf' : decl.outside c' = false := hconf
              rw [hconf'] at hc
              cases hc
            · have horigs := allSteps_at horig (show s < (emitted CEv.emit es).length by omega)
              have hseq : (emitted CEv.emit es)[s] =
                  .switchDomain c' (((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).dom c') shp :=
                Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hs0)
              rw [hseq] at horigs
              rcases horigs with ⟨c1, -, -, hout1, hctx1, -, -⟩ | ho | ⟨hT, -, -⟩
              · have hcc1 : c' = c1 := hctx1
                subst hcc1
                rw [hout1] at hc
                cases hc
              · exact (ho : False).elim
              · cases hT
            · rw [hcrashdom]
              rcases startCase dom (emitted CEv.emit es) c' p.1 (Nat.le_of_lt hpl) with ⟨-, hstart⟩ |
                ⟨s2, _, hs2, hs0, -⟩
              · exact hstart
              · have hconf := allSteps_at hg.outsideCleared (show s2 < (emitted CEv.emit es).length by omega)
                have hseq : (emitted CEv.emit es)[s2] =
                    .spawn _ c' (((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).startDom c') :=
                  Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hs0)
                rw [hseq] at hconf
                have hconf' : decl.outside c' = false := hconf
                rw [hconf'] at hc
                cases hc
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hep, ?_, hpos, hpb, hps, hbnd,
          ⟨hgen, hlab, hdomc⟩⟩))))
        exact fun b n hd => hdr b n ((empty_after_durRegion _ _ _).trans hd)
      | grant c' d cap a shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hd, ⟨hheld, _⟩, ha, hshp, hdev⟩ := ho
        subst ha
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep, hshp, hd, hdev,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hconf _ _ _ _ _ _ (hep ▸ hpe)).2⟩)))))
      | share c' d cap shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hd, ⟨hheld, _⟩, hshp, hdev⟩ := ho
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep, hshp, hd, hdev,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hsh _ _ _ _ _ (hep ▸ hpe)).2⟩))))))
      | writeBack l =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | preempt o c' =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hout', _, _, hnoSig, hshpA⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        have hfold : ∀ (l : List Cap) (acc : Nat),
            l.foldl (fun a h => joinLabel a (cellLabel ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)) h)) acc =
              (l.map toHandle).foldl (fun a h => joinLabel a ((Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).createdLabelAt h p.1)) acc := by
          intro l acc
          induction l generalizing acc with
          | nil => rfl
          | cons cap rest ih =>
            simp only [List.foldl_cons, List.map_cons]
            rw [ih, createdLabelAt_after_take p.1 (Nat.le_of_lt hpl) cap]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c' , _, _, hep, hout', hnoSig,
          (heldList_read dom dom _ c' (Nat.le_of_lt hpl)).symm,
          (by rw [hshpA, heldList_read dom dom _ c' (Nat.le_of_lt hpl)]; congr 1; exact hfold _ _)⟩)))))))
      | flushDev o loc gen =>
        rw [hr] at hep hctx
        have hoc : o = c := hctx
        subst hoc
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨loc, gen, hep⟩)))))))
      | drainDev l =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | _ =>
        rw [hr] at ho
        exact (ho : False).elim
    · cases hr : (emitted CEv.emit es)[p.1] with
      | noise cl w =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | tick c'' d =>
        rw [hr] at hctx hTb
        have hcc : c'' = c := hctx
        have hout'' := (hTb.1 c'' rfl).2
        rw [hcc, hc] at hout''
        cases hout''
      | touch c'' _ _ =>
        rw [hr] at hctx hTb
        have hcc : c'' = c := hctx
        have hout'' := (hTb.1 c'' rfl).2
        rw [hcc, hc] at hout''
        cases hout''
      | spec c'' _ _ _ _ =>
        rw [hr] at hctx hTb
        have hcc : c'' = c := hctx
        have hout'' := (hTb.1 c'' rfl).2
        rw [hcc, hc] at hout''
        cases hout''
      | _ =>
        rw [hr] at hTk
        cases hTk

end Gabbro.Core.AB
