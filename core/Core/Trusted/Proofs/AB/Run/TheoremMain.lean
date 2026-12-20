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
    ExecutionOf code hw decl.outside decl.device dom
      (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR) := by
  have horig := (reaches_origin hreach (fun _ h => absurd h List.not_mem_nil) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)).2
  have hR : RunOk decl hw dom dR (emitted CEv.emit es) := ⟨horig, hg⟩
  have hdom := hR.wf.domain
  refine ⟨rfl, rfl, hR.wf, rfl, reading_runtime horig hg, reading_faults horig,
    reading_undRead hreach (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    reading_undWrite hreach, reading_undSet hreach,
    reading_copyOut hreach (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    reading_physObs hreach (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    reading_restore hreach, reading_crashes horig,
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
    refine ⟨sim_run hR c hc _ es u hreach (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) 0 (Nat.zero_le _) rfl rfl (simInv_init code hw dom _ c)
      (timeInv_init code dom _), ?_, reading_preempted hR hc, fun j c₀ hs hj p hp hpj hlast => by
        rcases reading_between hreach hR hc j c₀ hs hj p hp hpj hlast with h | h | h | h | h | ⟨pc, r, v, hh, npc, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exfalso
          obtain ⟨_, hpe, _⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
          obtain ⟨hpl, hep⟩ := reading_at hpe
          have hms := allSteps_at hg.memorySafe hpl
          cases hr : (emitted CEv.emit es)[p.1] with
          | undReg c' pc' r' v' cap' npc' =>
            rw [hr] at hms
            exact False.elim hms
          | _ =>
            rw [hr] at hep
            simp only [readStep] at hep
            rw [h] at hep
            cases hep⟩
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
    obtain ⟨k, c0, d, hkp, hrk, hnk⟩ := started_origin dom _ c hc0 (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) hstarted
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
        rcases hconf hconfc with ⟨hheld, hwr, hrev⟩ | ⟨hwr, hflush, sz, hcache, hpg, hlay⟩
        · obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) o cap hheld
            (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
          refine ⟨Or.inl (holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone), hwr, ?_, ?_⟩
          · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
            · left
              intro r c' h' hrp hev hbg
              obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
              obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
              have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) r c' cap0 hrp
                (by rw [List.getElem?_eq_getElem (by omega), hr0])
              obtain ⟨hb, hg⟩ := hbg
              rw [hh] at hb hg
              have hl : cap0.loc = cap.loc := hb
              have hgg : cap0.gen = cap.gen := hg
              rw [hl, hgg] at hin
              exact hnotrev hin
            · rcases hflush with hio | hnotrev
              · right
                obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, hfree, hnocr⟩ :=
                  devCache_mem_revoke (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o cap.loc cap.gen sz hcache
                refine Or.inl ⟨r, hrlt, ?_, ?_, ?_, ?_⟩
                · rcases hstep with hrevstep | ⟨d, shp, hfreestep⟩ | hquarstep | ⟨d, a, shp, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
                  · exact Or.inl (Or.inr (Or.inr ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hrevstep)), hloc', hgen'⟩))
                  · exact Or.inl (Or.inl ⟨c', toHandle via', d, shp, reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hfreestep)), hloc', hgen'⟩)
                  · exact Or.inl (Or.inr (Or.inl ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hquarstep)), hloc', hgen'⟩))
                  · exact Or.inr (Or.inl ⟨d, _, shp, _, reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hgrantstep)), hloc', hgen'⟩)
                  · exact Or.inr (Or.inr (Or.inl (reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hendstep)))))
                  · exact Or.inr (Or.inr (Or.inr ⟨d, reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hswitchstep))⟩))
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
                  rcases hstep with hrevstep | ⟨d, shp, hfreestep⟩ | hquarstep | ⟨d, a, shp, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
                  · exact hio
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hfreestep
                    cases hfreestep
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hquarstep
                    cases hquarstep
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hgrantstep
                    cases hgrantstep
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hendstep
                    cases hendstep
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hswitchstep
                    cases hswitchstep
              · left
                intro r c' h' hrp hev hbg
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) r c' cap0 hrp
                  (by rw [List.getElem?_eq_getElem (by omega), hr0])
                obtain ⟨hb, hg⟩ := hbg
                rw [hh] at hb hg
                have hl : cap0.loc = cap.loc := hb
                have hgg : cap0.gen = cap.gen := hg
                rw [hl, hgg] at hin
                exact hnotrev hin
          · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
            · obtain ⟨a, c', du, shp, _, he⟩ :=
                cells_created_kind dom (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) cap.loc cellU hcellU
              refine ⟨a, c', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
                cellU.purpose, du, cellU.layout, shp, ?_, ⟨hpg.1, fun _ => hpg.2⟩⟩
              show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                some (.alloc c' cap.loc cellU.size cap.gen cellU.owner cellU.label
                  (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
              rw [hgenU]
              exact he
            · obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, -, -⟩ :=
                devCache_mem_revoke (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o cap.loc cap.gen sz hcache
              obtain ⟨a, c'', du, shp, _, he⟩ :=
                cells_created_kind dom (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) r (by omega) cap.loc cellU hcellU
              refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
                cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
              · show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.alloc c'' cap.loc cellU.size cap.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
                rw [← hgenU]
                exact he
              · rw [hszU]
                refine ⟨hpg, ?_⟩
                intro hno hb1 hb2
                have hlayoutLoss : cellU.layout (ev.loc - cap.loc) = none ∨
                      cellU.layout (ev.loc - cap.loc) = some (ev.ty, ev.width) := by
                    have hms := allSteps_at hg.memorySafe hpl
                    rw [hr] at hms
                    obtain ⟨⟨_, cellNow, hcellNow, _, hgenNow⟩, _, cellNow2, hcellNow2, _, _, _,
                      hlayoutEq, _, _⟩ := hms
                    rw [hcellNow] at hcellNow2
                    cases hcellNow2
                    obtain ⟨a2, c2, du2, shp3, _, he2⟩ := cells_created_kind dom (emitted CEv.emit es)
                      (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) cap.loc
                      cellNow hcellNow
                    have haa : a2 = a := by
                      by_contra hne
                      rw [hgenU] at he
                      rw [← hgenNow] at he2
                      exact (reading_runtime horig hg).freshGen a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h : a = a2 => hne h.symm) he he2
                    subst haa
                    have hly : cellU.layout = cellNow.layout := by
                      have h := he.symm.trans he2
                      simp only [Option.some.injEq, Ev.alloc.injEq] at h
                      obtain ⟨_, _, _, _, _, _, _, _, _, hly, _⟩ := h
                      exact hly
                    exact Or.inr (by rw [hly]; exact hlayoutEq)
                rcases hstep with hrevstep | ⟨d, shp2, hfreestep⟩ | hquarstep | ⟨d, a3, shp2, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
                · exact absurd ⟨r, hrlt, Or.inr (Or.inr ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hrevstep)), hloc', hgen'⟩)⟩ hno
                · exact absurd ⟨r, hrlt, Or.inl ⟨c', toHandle via', d, shp2, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hfreestep)), hloc', hgen'⟩⟩ hno
                · exact absurd ⟨r, hrlt, Or.inr (Or.inl ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hquarstep)), hloc', hgen'⟩)⟩ hno
                · exact hlayoutLoss
                · exact hlayoutLoss
                · exact hlayoutLoss
        · have hstale : (readX dom dR (emitted CEv.emit es)).StaleBefore hw o (toHandle cap) p.1 := by
            obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, hfree, hnocr⟩ :=
              devCache_mem_revoke (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o cap.loc cap.gen sz hcache
            refine ⟨r, hrlt, ?_, ?_, ?_, ?_⟩
            · rcases hstep with hrevstep | ⟨d, shp, hfreestep⟩ | hquarstep | ⟨d, a, shp, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
              · exact Or.inl (Or.inr (Or.inr ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hrevstep)), hloc', hgen'⟩))
              · exact Or.inl (Or.inl ⟨c', toHandle via', d, shp, reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hfreestep)), hloc', hgen'⟩)
              · exact Or.inl (Or.inr (Or.inl ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hquarstep)), hloc', hgen'⟩))
              · exact Or.inr (Or.inl ⟨d, _, shp, _, reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hgrantstep)), hloc', hgen'⟩)
              · exact Or.inr (Or.inr (Or.inl (reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hendstep)))))
              · exact Or.inr (Or.inr (Or.inr ⟨d, reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hswitchstep))⟩))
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
              rcases hstep with hrevstep | ⟨d, shp, hfreestep⟩ | hquarstep | ⟨d, a, shp, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
              · rcases hflush with hio | hnotrev
                · exact hio
                · have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) r c' via' hrlt
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans (congrArg some hrevstep))
                  rw [hloc', hgen'] at hin
                  exact absurd hin hnotrev
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hfreestep
                cases hfreestep
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hquarstep
                cases hquarstep
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hgrantstep
                cases hgrantstep
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hendstep
                cases hendstep
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hswitchstep
                cases hswitchstep
          have halloc : ∃ n c' size oo lb k pu du ly shp, (readX dom dR (emitted CEv.emit es)).event n =
                some (.alloc c' cap.loc size cap.gen oo lb k pu du ly shp) ∧ OnPages hw cap.loc size ev.loc ∧
                (¬ (readX dom dR (emitted CEv.emit es)).EndedBefore cap.loc cap.gen p.1 →
                  cap.loc ≤ ev.loc → ev.loc < cap.loc + size →
                    ly (ev.loc - cap.loc) = none ∨ ly (ev.loc - cap.loc) = some (ev.ty, ev.width)) := by
            obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, -, -⟩ :=
              devCache_mem_revoke (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o cap.loc cap.gen sz hcache
            obtain ⟨a, c'', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) r (by omega) cap.loc cellU hcellU
            refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
            · show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                some (.alloc c'' cap.loc cellU.size cap.gen cellU.owner cellU.label
                  (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
              rw [← hgenU]
              exact he
            · rw [hszU]
              refine ⟨hpg, ?_⟩
              intro hno hb1 hb2
              have hlayoutLoss : cellU.layout (ev.loc - cap.loc) = none ∨
                    cellU.layout (ev.loc - cap.loc) = some (ev.ty, ev.width) := by
                  have hms := allSteps_at hg.memorySafe hpl
                  rw [hr] at hms
                  obtain ⟨⟨_, cellNow, hcellNow, _, hgenNow⟩, _, cellNow2, hcellNow2, _, _, _,
                    hlayoutEq, _, _⟩ := hms
                  rw [hcellNow] at hcellNow2
                  cases hcellNow2
                  obtain ⟨a2, c2, du2, shp3, _, he2⟩ := cells_created_kind dom (emitted CEv.emit es)
                    (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) cap.loc
                    cellNow hcellNow
                  have haa : a2 = a := by
                    by_contra hne
                    rw [hgenU] at he
                    rw [← hgenNow] at he2
                    exact (reading_runtime horig hg).freshGen a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h : a = a2 => hne h.symm) he he2
                  subst haa
                  have hly : cellU.layout = cellNow.layout := by
                    have h := he.symm.trans he2
                    simp only [Option.some.injEq, Ev.alloc.injEq] at h
                    obtain ⟨_, _, _, _, _, _, _, _, _, hly, _⟩ := h
                    exact hly
                  exact Or.inr (by rw [hly]; exact hlayoutEq)
              rcases hstep with hrevstep | ⟨d, shp2, hfreestep⟩ | hquarstep | ⟨d, a3, shp2, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
              · exact absurd ⟨r, hrlt, Or.inr (Or.inr ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hrevstep)), hloc', hgen'⟩)⟩ hno
              · exact absurd ⟨r, hrlt, Or.inl ⟨c', toHandle via', d, shp2, reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hfreestep)), hloc', hgen'⟩⟩ hno
              · exact absurd ⟨r, hrlt, Or.inr (Or.inl ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hquarstep)), hloc', hgen'⟩)⟩ hno
              · exact hlayoutLoss
              · exact hlayoutLoss
              · exact hlayoutLoss
          exact ⟨Or.inr hstale, hwr, Or.inr (Or.inl hstale), halloc⟩
      | devWrite o via ev =>
        right
        right
        left
        rw [hr] at ho hctx hep
        obtain ⟨_, hdma, hkind, hconf, _, horder, _, hlab, _⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        refine ⟨toHandle via, ev, hep, hkind, hdma, horder, hlab, fun hconfc => ?_⟩
        rcases hconf hconfc with ⟨hheld, hwr, hrev⟩ | ⟨hwr, hflush, sz, hcache, hpg, hlay⟩
        · obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) o via hheld
            (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
          refine ⟨Or.inl (holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc)
            (fun l _ h1 h2 _ => absurd h2 (by omega)) hg' hgive hnone), hwr, ?_, ?_⟩
          · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
            · left
              intro r c' h' hrp hev hbg
              obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
              obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
              have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) r c' cap0 hrp
                (by rw [List.getElem?_eq_getElem (by omega), hr0])
              obtain ⟨hb, hg⟩ := hbg
              rw [hh] at hb hg
              have hl : cap0.loc = via.loc := hb
              have hgg : cap0.gen = via.gen := hg
              rw [hl, hgg] at hin
              exact hnotrev hin
            · rcases hflush with hio | hnotrev
              · right
                obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, hfree, hnocr⟩ :=
                  devCache_mem_revoke (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o via.loc via.gen sz hcache
                refine Or.inl ⟨r, hrlt, ?_, ?_, ?_, ?_⟩
                · rcases hstep with hrevstep | ⟨d, shp, hfreestep⟩ | hquarstep | ⟨d, a, shp, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
                  · exact Or.inl (Or.inr (Or.inr ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hrevstep)), hloc', hgen'⟩))
                  · exact Or.inl (Or.inl ⟨c', toHandle via', d, shp, reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hfreestep)), hloc', hgen'⟩)
                  · exact Or.inl (Or.inr (Or.inl ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hquarstep)), hloc', hgen'⟩))
                  · exact Or.inr (Or.inl ⟨d, _, shp, _, reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hgrantstep)), hloc', hgen'⟩)
                  · exact Or.inr (Or.inr (Or.inl (reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hendstep)))))
                  · exact Or.inr (Or.inr (Or.inr ⟨d, reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hswitchstep))⟩))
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
                  rcases hstep with hrevstep | ⟨d, shp, hfreestep⟩ | hquarstep | ⟨d, a, shp, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
                  · exact hio
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hfreestep
                    cases hfreestep
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hquarstep
                    cases hquarstep
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hgrantstep
                    cases hgrantstep
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hendstep
                    cases hendstep
                  · obtain ⟨c'', h'', hev⟩ := hrevk
                    obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                    obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                    have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                      hr0
                    rw [h1] at hswitchstep
                    cases hswitchstep
              · left
                intro r c' h' hrp hev hbg
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) r c' cap0 hrp
                  (by rw [List.getElem?_eq_getElem (by omega), hr0])
                obtain ⟨hb, hg⟩ := hbg
                rw [hh] at hb hg
                have hl : cap0.loc = via.loc := hb
                have hgg : cap0.gen = via.gen := hg
                rw [hl, hgg] at hin
                exact hnotrev hin
          · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
            · obtain ⟨a, c', du, shp, _, he⟩ :=
                cells_created_kind dom (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) via.loc cellU hcellU
              refine ⟨a, c', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
                cellU.purpose, du, cellU.layout, shp, ?_, ⟨hpg.1, fun _ => hpg.2⟩⟩
              show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                some (.alloc c' via.loc cellU.size via.gen cellU.owner cellU.label
                  (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
              rw [hgenU]
              exact he
            · obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, -, -⟩ :=
                devCache_mem_revoke (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o via.loc via.gen sz hcache
              obtain ⟨a, c'', du, shp, _, he⟩ :=
                cells_created_kind dom (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) r (by omega) via.loc cellU hcellU
              refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
                cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
              · show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.alloc c'' via.loc cellU.size via.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
                rw [← hgenU]
                exact he
              · rw [hszU]
                refine ⟨hpg, ?_⟩
                intro hno hb1 hb2
                have hlayoutLoss : cellU.layout (ev.loc - via.loc) = none ∨
                      cellU.layout (ev.loc - via.loc) = some (ev.ty, ev.width) := by
                    have hms := allSteps_at hg.memorySafe hpl
                    rw [hr] at hms
                    obtain ⟨_, ⟨_, cellNow, hcellNow, _, hgenNow⟩, _, cellNow2, hcellNow2, _, _, _,
                      hlayoutEq, _, _⟩ := hms
                    rw [hcellNow] at hcellNow2
                    cases hcellNow2
                    obtain ⟨a2, c2, du2, shp3, _, he2⟩ := cells_created_kind dom (emitted CEv.emit es)
                      (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) via.loc
                      cellNow hcellNow
                    have haa : a2 = a := by
                      by_contra hne
                      rw [hgenU] at he
                      rw [← hgenNow] at he2
                      exact (reading_runtime horig hg).freshGen a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h : a = a2 => hne h.symm) he he2
                    subst haa
                    have hly : cellU.layout = cellNow.layout := by
                      have h := he.symm.trans he2
                      simp only [Option.some.injEq, Ev.alloc.injEq] at h
                      obtain ⟨_, _, _, _, _, _, _, _, _, hly, _⟩ := h
                      exact hly
                    exact Or.inr (by rw [hly]; exact hlayoutEq)
                rcases hstep with hrevstep | ⟨d, shp2, hfreestep⟩ | hquarstep | ⟨d, a3, shp2, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
                · exact absurd ⟨r, hrlt, Or.inr (Or.inr ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hrevstep)), hloc', hgen'⟩)⟩ hno
                · exact absurd ⟨r, hrlt, Or.inl ⟨c', toHandle via', d, shp2, reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hfreestep)), hloc', hgen'⟩⟩ hno
                · exact absurd ⟨r, hrlt, Or.inr (Or.inl ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hquarstep)), hloc', hgen'⟩)⟩ hno
                · exact hlayoutLoss
                · exact hlayoutLoss
                · exact hlayoutLoss
        · have hstale : (readX dom dR (emitted CEv.emit es)).StaleBefore hw o (toHandle via) p.1 := by
            obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, hfree, hnocr⟩ :=
              devCache_mem_revoke (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o via.loc via.gen sz hcache
            refine ⟨r, hrlt, ?_, ?_, ?_, ?_⟩
            · rcases hstep with hrevstep | ⟨d, shp, hfreestep⟩ | hquarstep | ⟨d, a, shp, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
              · exact Or.inl (Or.inr (Or.inr ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hrevstep)), hloc', hgen'⟩))
              · exact Or.inl (Or.inl ⟨c', toHandle via', d, shp, reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hfreestep)), hloc', hgen'⟩)
              · exact Or.inl (Or.inr (Or.inl ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hquarstep)), hloc', hgen'⟩))
              · exact Or.inr (Or.inl ⟨d, _, shp, _, reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hgrantstep)), hloc', hgen'⟩)
              · exact Or.inr (Or.inr (Or.inl (reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hendstep)))))
              · exact Or.inr (Or.inr (Or.inr ⟨d, reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hswitchstep))⟩))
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
              rcases hstep with hrevstep | ⟨d, shp, hfreestep⟩ | hquarstep | ⟨d, a, shp, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
              · rcases hflush with hio | hnotrev
                · exact hio
                · have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) r c' via' hrlt
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans (congrArg some hrevstep))
                  rw [hloc', hgen'] at hin
                  exact absurd hin hnotrev
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hfreestep
                cases hfreestep
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hquarstep
                cases hquarstep
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hgrantstep
                cases hgrantstep
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hendstep
                cases hendstep
              · obtain ⟨c'', h'', hev⟩ := hrevk
                obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
                obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
                have h1 : (emitted CEv.emit es)[r] = .revoke c'' cap0 :=
                  hr0
                rw [h1] at hswitchstep
                cases hswitchstep
          have halloc : ∃ n c' size oo lb k pu du ly shp, (readX dom dR (emitted CEv.emit es)).event n =
                some (.alloc c' via.loc size via.gen oo lb k pu du ly shp) ∧ OnPages hw via.loc size ev.loc ∧
                (¬ (readX dom dR (emitted CEv.emit es)).EndedBefore via.loc via.gen p.1 →
                  via.loc ≤ ev.loc → ev.loc < via.loc + size →
                    ly (ev.loc - via.loc) = none ∨ ly (ev.loc - via.loc) = some (ev.ty, ev.width)) := by
            obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, -, -⟩ :=
              devCache_mem_revoke (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) o via.loc via.gen sz hcache
            obtain ⟨a, c'', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) r (by omega) via.loc cellU hcellU
            refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
            · show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                some (.alloc c'' via.loc cellU.size via.gen cellU.owner cellU.label
                  (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
              rw [← hgenU]
              exact he
            · rw [hszU]
              refine ⟨hpg, ?_⟩
              intro hno hb1 hb2
              have hlayoutLoss : cellU.layout (ev.loc - via.loc) = none ∨
                    cellU.layout (ev.loc - via.loc) = some (ev.ty, ev.width) := by
                  have hms := allSteps_at hg.memorySafe hpl
                  rw [hr] at hms
                  obtain ⟨_, ⟨_, cellNow, hcellNow, _, hgenNow⟩, _, cellNow2, hcellNow2, _, _, _,
                    hlayoutEq, _, _⟩ := hms
                  rw [hcellNow] at hcellNow2
                  cases hcellNow2
                  obtain ⟨a2, c2, du2, shp3, _, he2⟩ := cells_created_kind dom (emitted CEv.emit es)
                    (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) via.loc
                    cellNow hcellNow
                  have haa : a2 = a := by
                    by_contra hne
                    rw [hgenU] at he
                    rw [← hgenNow] at he2
                    exact (reading_runtime horig hg).freshGen a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h : a = a2 => hne h.symm) he he2
                  subst haa
                  have hly : cellU.layout = cellNow.layout := by
                    have h := he.symm.trans he2
                    simp only [Option.some.injEq, Ev.alloc.injEq] at h
                    obtain ⟨_, _, _, _, _, _, _, _, _, hly, _⟩ := h
                    exact hly
                  exact Or.inr (by rw [hly]; exact hlayoutEq)
              rcases hstep with hrevstep | ⟨d, shp2, hfreestep⟩ | hquarstep | ⟨d, a3, shp2, hgrantstep⟩ | hendstep | ⟨d, hswitchstep⟩
              · exact absurd ⟨r, hrlt, Or.inr (Or.inr ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hrevstep)), hloc', hgen'⟩)⟩ hno
              · exact absurd ⟨r, hrlt, Or.inl ⟨c', toHandle via', d, shp2, reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hfreestep)), hloc', hgen'⟩⟩ hno
              · exact absurd ⟨r, hrlt, Or.inr (Or.inl ⟨c', toHandle via', reading_at_step (s₀ := State.empty dom dR)
                  ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                    (congrArg some hquarstep)), hloc', hgen'⟩)⟩ hno
              · exact hlayoutLoss
              · exact hlayoutLoss
              · exact hlayoutLoss
          exact ⟨Or.inr hstale, hwr, Or.inr (Or.inl hstale), halloc⟩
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
        obtain ⟨_, hdur, hshape, hkind, hpos, hexec, _, hdr, _, _, hly, hpb, hps, hbnd⟩ := ho
        subst hdur hshape hkind hexec hly
        have hcc : c' = c := hctx
        subst hcc
        have hgen : (((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base).elim 0
              (fun cell => cell.gen + 1) =
            (((Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).cellsAt p.1
              base).elim 0 fun c => c.2.1 + 1) := by
          rw [cellsAt_after dom dom (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) base]
          cases hc : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base <;> rfl
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hep, ?_, hpos, hpb, hps, hbnd,
          hgen⟩))))
        exact fun b n hd => hdr b n ((empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hg.cryptoHygienic snap (List.mem_of_mem_take hmem))).trans hd)
      | grant c' d cap a shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, ⟨hheld, _⟩, ha, hshp⟩ := ho
        subst ha
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hconf _ _ _ _ _ _ (hep ▸ hpe)).2⟩)))))
      | share c' d cap shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, ⟨hheld, _⟩, hshp⟩ := ho
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hsh _ _ _ _ _ (hep ▸ hpe)).2⟩))))))
      | writeBack l =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | preempt o c' =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hout', _, _, hnoSig⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c' , _, hep, hout', hnoSig⟩)))))))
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
      | undRead l =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | undWrite l v =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | undReg c' pc' r' v' cap' npc' =>
        rw [hr] at ho
        exact (ho : False).elim
      | copyOut l =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | physObs l =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | restore snap =>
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
