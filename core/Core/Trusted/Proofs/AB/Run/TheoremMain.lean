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
  have horig := (reaches_origin hreach (fun _ h => absurd h List.not_mem_nil)).2
  have hR : RunOk decl hw dom dR (emitted CEv.emit es) := ⟨horig, hg⟩
  have hdom := hR.wf.domain
  refine ⟨hR.wf, rfl, reading_runtime horig hg, reading_faults horig, reading_crashes horig,
    fun _ => reading_mca decl.outside (reading_hb_forward horig hg), reading_noise horig,
    (fun i c d hi => reading_clockJump hR _ es u hreach 0 (Nat.zero_le _) rfl rfl (timeInv_init code dom _) i (Nat.zero_le i) c d hi),
    (fun i d hi => reading_resetDev hR _ es u hreach 0 (Nat.zero_le _) rfl i (Nat.zero_le i) d hi), reading_writeBack horig,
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
        obtain ⟨_, _, hconf, _, hkind, horder, hrf, hlab, ha, hdur, _, _⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        subst ha
        subst hdur
        refine ⟨_, _, hep, hkind, horder, hlab, fun hconfc => ?_⟩
        obtain ⟨hheld, hwr, hrev⟩ := hconf hconfc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) o cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        refine ⟨holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
          hg' hgive hnone, hwr, ?_, ?_⟩
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg⟩
          · left
            intro r c' h' hrp hev hbg
            obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
            obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
            have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) r c' cap0 hrp
              (by rw [List.getElem?_eq_getElem (by omega), hr0])
            obtain ⟨hb, hg⟩ := hbg
            rw [hh] at hb hg
            have hl : cap0.loc = cap.loc := hb
            have hgg : cap0.gen = cap.gen := hg
            rw [hl, hgg] at hin
            exact hnotrev hin
          · right
            obtain ⟨r, _, c', via', cellU, hrlt, hrevstep, hloc', hgen', hcellU, hgenU, hszU, hfree⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) cap.loc cap.gen sz hcache
            refine ⟨hflush, r, c', toHandle via', hrlt, ?_, ?_, ?_, ?_⟩
            · exact reading_at_step (s₀ := State.empty dom dR)
                ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                  (congrArg some hrevstep))
            · exact hloc'
            · exact hgen'
            · intro f hf1 hf2 hcon
              obtain ⟨_, hfstep⟩ := reading_at (hcon : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[f]? = _)
              cases hrf : (emitted CEv.emit es)[f] with
              | flushDev cf l g =>
                simp only [hrf, readStep] at hfstep
                cases hfstep
                exact hfree f o hf1 hf2 (by omega) hrf
              | _ =>
                simp only [hrf, readStep] at hfstep
                cases hfstep
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg⟩
          · obtain ⟨a, c', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) cap.loc cellU hcellU
            have hCreated : (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).Created a (toHandle cap).base cellU.size (toHandle cap).gen cellU.owner cellU.label
                (toCellKind cellU.kind cellU.exec) cellU.purpose := by
              rcases he with he | ⟨cv, he⟩
              · refine Or.inl ⟨c', du, cellU.layout, shp, ?_⟩
                show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.alloc c' cap.loc cellU.size cap.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
                rw [hgenU]
                exact he
              · refine Or.inr ⟨c', du, cellU.layout, shp, cv, ?_⟩
                show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.allocFresh c' cap.loc cellU.size cap.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp cv)
                rw [hgenU]
                exact he
            exact 
              (Exists.intro a 
              (Exists.intro c' 
              (Exists.intro cellU.size 
              (Exists.intro cellU.owner 
              (Exists.intro cellU.label 
              (Exists.intro (toCellKind cellU.kind cellU.exec) 
              (Exists.intro cellU.purpose 
              (Exists.intro du 
              (Exists.intro cellU.layout 
              (Exists.intro shp (And.intro (by
                rcases he with he | ⟨cv, he⟩
                · rcases hCreated with ⟨c₀, du₀, ly₀, shp₀, h⟩ | ⟨c₀, du₀, ly₀, shp₀, cv₀, h⟩
                  · have h2 := h.symm.trans he
                    simp only [Option.some.injEq, Ev.alloc.injEq] at h2
                    obtain ⟨rfl, -, -, -, -, -, -, -, rfl, rfl, rfl⟩ := h2
                    exact Or.inl h
                  · have h2 := h.symm.trans he
                    simp only [Option.some.injEq, reduceCtorEq] at h2
                · rcases hCreated with ⟨c₀, du₀, ly₀, shp₀, h⟩ | ⟨c₀, du₀, ly₀, shp₀, cv₀, h⟩
                  · have h2 := h.symm.trans he
                    simp only [Option.some.injEq, reduceCtorEq] at h2
                  · have h2 := h.symm.trans he
                    simp only [Option.some.injEq, Ev.allocFresh.injEq] at h2
                    obtain ⟨rfl, -, -, -, -, -, -, -, rfl, rfl, rfl, rfl⟩ := h2
                    exact Or.inr ⟨cv₀, h⟩) ⟨hpg.1, fun _ => hpg.2⟩)))))))))))
          · obtain ⟨r, _, c', via', cellU, hrlt, hrevstep, hloc', hgen', hcellU, hgenU, hszU, hfree⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) cap.loc cap.gen sz hcache
            obtain ⟨a, c'', du, shp, hnlt, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) r (by omega) cap.loc cellU hcellU
            have hCreated : (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).Created a (toHandle cap).base cellU.size (toHandle cap).gen cellU.owner cellU.label
                (toCellKind cellU.kind cellU.exec) cellU.purpose := by
              rcases he with he | ⟨cv, he⟩
              · refine Or.inl ⟨c'', du, cellU.layout, shp, ?_⟩
                show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.alloc c'' cap.loc cellU.size cap.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
                rw [← hgenU]
                exact he
              · refine Or.inr ⟨c'', du, cellU.layout, shp, cv, ?_⟩
                show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.allocFresh c'' cap.loc cellU.size cap.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp cv)
                rw [← hgenU]
                exact he
            exact 
              (Exists.intro a 
              (Exists.intro c'' 
              (Exists.intro cellU.size 
              (Exists.intro cellU.owner 
              (Exists.intro cellU.label 
              (Exists.intro (toCellKind cellU.kind cellU.exec) 
              (Exists.intro cellU.purpose 
              (Exists.intro du 
              (Exists.intro cellU.layout 
              (Exists.intro shp (And.intro (by
                rcases he with he | ⟨cv, he⟩
                · rcases hCreated with ⟨c₀, du₀, ly₀, shp₀, h⟩ | ⟨c₀, du₀, ly₀, shp₀, cv₀, h⟩
                  · have h2 := h.symm.trans he
                    simp only [Option.some.injEq, Ev.alloc.injEq] at h2
                    obtain ⟨rfl, -, -, -, -, -, -, -, rfl, rfl, rfl⟩ := h2
                    exact Or.inl h
                  · have h2 := h.symm.trans he
                    simp only [Option.some.injEq, reduceCtorEq] at h2
                · rcases hCreated with ⟨c₀, du₀, ly₀, shp₀, h⟩ | ⟨c₀, du₀, ly₀, shp₀, cv₀, h⟩
                  · have h2 := h.symm.trans he
                    simp only [Option.some.injEq, reduceCtorEq] at h2
                  · have h2 := h.symm.trans he
                    simp only [Option.some.injEq, Ev.allocFresh.injEq] at h2
                    obtain ⟨rfl, -, -, -, -, -, -, -, rfl, rfl, rfl, rfl⟩ := h2
                    exact Or.inr ⟨cv₀, h⟩) (And.intro hnlt (And.intro hlo (And.intro hly (And.intro (hposw _ _ _ hly) (And.intro hfit ?_)
            · intro hw2 hk
              rw [hszU]
              exact ⟨hpg, fun hno _ _ =>
                (hno r c' (toHandle via') hrlt
                  (reading_at_step (s₀ := State.empty dom dR)
                    ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                      (congrArg some hrevstep))) ⟨hloc', hgen'⟩).elim⟩))))))))))))))))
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
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg⟩
          · left
            intro r c' h' hrp hev hbg
            obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
            obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
            have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) r c' cap0 hrp
              (by rw [List.getElem?_eq_getElem (by omega), hr0])
            obtain ⟨hb, hg⟩ := hbg
            rw [hh] at hb hg
            have hl : cap0.loc = via.loc := hb
            have hgg : cap0.gen = via.gen := hg
            rw [hl, hgg] at hin
            exact hnotrev hin
          · right
            obtain ⟨r, _, c', via', cellU, hrlt, hrevstep, hloc', hgen', hcellU, hgenU, hszU, hfree⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) via.loc via.gen sz hcache
            refine ⟨hflush, r, c', toHandle via', hrlt, ?_, ?_, ?_, ?_⟩
            · exact reading_at_step (s₀ := State.empty dom dR)
                ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                  (congrArg some hrevstep))
            · exact hloc'
            · exact hgen'
            · intro f hf1 hf2 hcon
              obtain ⟨_, hfstep⟩ := reading_at (hcon : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[f]? = _)
              cases hrf : (emitted CEv.emit es)[f] with
              | flushDev cf l g =>
                simp only [hrf, readStep] at hfstep
                cases hfstep
                exact hfree f o hf1 hf2 (by omega) hrf
              | _ =>
                simp only [hrf, readStep] at hfstep
                cases hfstep
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg⟩
          · obtain ⟨a, c', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) via.loc cellU hcellU
            have hCreated : (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).Created a (toHandle via).base cellU.size (toHandle via).gen cellU.owner cellU.label
                (toCellKind cellU.kind cellU.exec) cellU.purpose := by
              rcases he with he | ⟨cv, he⟩
              · refine Or.inl ⟨c', du, cellU.layout, shp, ?_⟩
                show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.alloc c' via.loc cellU.size via.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
                rw [hgenU]
                exact he
              · refine Or.inr ⟨c', du, cellU.layout, shp, cv, ?_⟩
                show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.allocFresh c' via.loc cellU.size via.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp cv)
                rw [hgenU]
                exact he
            exact Exists.intro a (Exists.intro c' (Exists.intro cellU.size (Exists.intro cellU.owner (Exists.intro cellU.label
              (Exists.intro (toCellKind cellU.kind cellU.exec) (Exists.intro cellU.purpose (Exists.intro du (Exists.intro cellU.layout
              (Exists.intro shp (And.intro hCreated ⟨hpg.1, fun _ => hpg.2⟩))))))))))
          · obtain ⟨r, _, c', via', cellU, hrlt, hrevstep, hloc', hgen', hcellU, hgenU, hszU, hfree⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) via.loc via.gen sz hcache
            obtain ⟨a, c'', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) r (by omega) via.loc cellU hcellU
            have hCreated : (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).Created a (toHandle via).base cellU.size (toHandle via).gen cellU.owner cellU.label
                (toCellKind cellU.kind cellU.exec) cellU.purpose := by
              rcases he with he | ⟨cv, he⟩
              · refine Or.inl ⟨c'', du, cellU.layout, shp, ?_⟩
                show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.alloc c'' via.loc cellU.size via.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
                rw [← hgenU]
                exact he
              · refine Or.inr ⟨c'', du, cellU.layout, shp, cv, ?_⟩
                show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                  some (.allocFresh c'' via.loc cellU.size via.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp cv)
                rw [← hgenU]
                exact he
            exact Exists.intro a (Exists.intro c'' (Exists.intro cellU.size (Exists.intro cellU.owner (Exists.intro cellU.label
              (Exists.intro (toCellKind cellU.kind cellU.exec) (Exists.intro cellU.purpose (Exists.intro du (Exists.intro cellU.layout
              (Exists.intro shp (And.intro hCreated (fun hw2 hk => by
                rw [hszU]
                exact ⟨hpg, fun hno _ _ =>
                  (hno r c' (toHandle via') hrlt
                    (reading_at_step (s₀ := State.empty dom dR)
                      ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                        (congrArg some hrevstep))) ⟨hloc', hgen'⟩).elim⟩))))))))))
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
          rw [cellsAt_after dom dom _ p.1 (Nat.le_of_lt hpl) base]
          cases hc : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base <;> rfl
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hep, ?_, hpos, hpb, hps, hbnd,
          hgen⟩))))
        exact fun b n hd => hdr b n ((empty_after_durRegion _ _ _).trans hd)
      | allocFresh c' base size label kind purpose dur layout exec shp content =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hdur, hshape, hz, _, hkind, hpos, hexec, _, hdr, _, _, hly, hpb, hps, hbnd⟩ := ho
        subst hdur hshape hkind hexec hly
        have hcc : c' = c := hctx
        subst hcc
        have hgen : (((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base).elim 0
              (fun cell => cell.gen + 1) =
            (((Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).cellsAt p.1
              base).elim 0 fun c => c.2.1 + 1) := by
          rw [cellsAt_after dom dom _ p.1 (Nat.le_of_lt hpl) base]
          cases hc : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base <;> rfl
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, hep, hz, ?_, hpos, hpb, hps, hbnd,
          hgen⟩)))))
        exact fun b n hd => hdr b n ((empty_after_durRegion _ _ _).trans hd)
      | grant c' d cap a shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hd, ⟨hheld, _⟩, ha, hshp, hdev⟩ := ho
        subst ha
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep, hd, hdev,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hconf _ _ _ _ _ _ (hep ▸ hpe)).2⟩)))))))
      | share c' d cap shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hd, ⟨hheld, _⟩, hshp, hdev⟩ := ho
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep, hd, hdev,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hsh _ _ _ _ _ (hep ▸ hpe)).2⟩)))))))
      | writeBack l =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | preempt o c' =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hout', _, _, hnoSig⟩ := h
        have hoc : o = c := hctx
        subst hoc
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c' , _, hep, hout', hnoSig⟩)))))))))
      | flushDev o loc gen =>
        rw [hr] at hep hctx
        have hoc : o = c := hctx
        subst hoc
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨loc, gen, hep⟩)))))))))
      | resetDev d =>
        rw [hr] at hep
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hep⟩))))))))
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
      | clockJump c' d =>
        rw [hr] at hep
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c', d, hep⟩)))))
      | _ =>
        rw [hr] at hTk
        cases hTk

end Gabbro.Core.AB
