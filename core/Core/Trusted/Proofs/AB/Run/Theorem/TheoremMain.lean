module

public import Core.Trusted.Proofs.AB.Run.Theorem
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremStale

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
  have horig := (reaches_origin hreach (fun _ h => absurd h List.not_mem_nil) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)).2
  have hR : RunOk decl hw dom dR (emitted CEv.emit es) := ⟨horig, hg⟩
  have hdom := hR.wf.domain
  refine ⟨rfl, rfl, hR.wf, rfl, reading_runtime horig hg, reading_faults horig,
    reading_undRead hreach (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    reading_undWrite hreach, reading_undSet hreach, reading_undRegRead hreach,
    reading_aliasPage hreach,
    reading_copyOut hreach (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    reading_physObs hreach (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    reading_physObsCF hreach,
    reading_restore hreach, reading_fork hreach, reading_hwFlip hreach,
    reading_crashes horig, reading_crashWarm horig,
    fun _ => reading_mca decl.outside (reading_hb_forward horig hg), reading_noise horig,
    reading_writeBack horig,
    (fun i c d hi => reading_clockJump hR _ es u hreach 0 (Nat.zero_le _) rfl rfl (timeInv_init code dom _) i (Nat.zero_le i) c d hi),
    (fun i d hi => reading_resetDev hR _ es u hreach 0 (Nat.zero_le _) rfl i (Nat.zero_le i) d hi),
    reading_drainDev hR, reading_devWrite horig,
    fun c => ⟨evsFrom (readX dom dR (emitted CEv.emit es)) c 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, rfl⟩
  · exact fun i e he hc => (mem_evsFrom hdom _ 0 rfl (i, e)).mpr ⟨Nat.zero_le _, he, mine_iff.mpr hc⟩
  · exact fun p hp => have h := (mem_evsFrom hdom _ 0 rfl p).mp hp; ⟨h.2.1, mine_iff.mp h.2.2⟩
  · refine (evsFrom_sorted _ c _ 0 rfl).1.imp_of_mem (fun {a b} ha hb hab => ?_)
    obtain ⟨_, ha2, ha3⟩ := (mem_evsFrom hdom _ 0 rfl a).mp ha
    obtain ⟨_, hb2, hb3⟩ := (mem_evsFrom hdom _ 0 rfl b).mp hb
    exact hb_of_mine hR hab ha2 ha3 hb2 hb3
  · intro hc
    refine ⟨sim_run hR c hc _ es u hreach (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) 0 (Nat.zero_le _) rfl rfl (fun c' _ => simInv_init code hw dom _ c')
      (fun c' _ => ⟨TCtl.init code c', [], CtrlFold.nil, rfl, rfl, fun p hp => absurd hp List.not_mem_nil, fun j e _ _ hj => by omega⟩) (timeInv_init code dom _), ?_, reading_preempted hR hc, fun j c₀ hs shp hj p hp hpj hlast => by
        rcases reading_between hreach hR hc j c₀ hs shp hj p hp hpj hlast with
          h | h | h | h | h | h | h | h | ⟨pc, r, v, hh, npc, h⟩ | ⟨pc, r, v, hh, npc, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
        · exfalso
          obtain ⟨_, hpe, _⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
          obtain ⟨hpl, hep⟩ := reading_at hpe
          have hms := allSteps_at hg.memorySafe hpl
          rw [h] at hep
          generalize (emitted CEv.emit es)[p.1] = r at hep hms
          cases r with
          | undReg c' pc' r' v' cap' npc' => exact False.elim hms
          | _ =>
            simp only [readStep] at hep
            cases hep
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, r, v, hh, npc, h⟩))))))⟩
    intro hc0 p hp hpnc
    obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
    have hpc : p.2.ctx = c := by
      rcases mine_iff.mp hpm with h | h
      · exact h.1
      · rcases h with h | h
        · exact (hpnc.1 h).elim
        · exact (hpnc.2 h).elim
    obtain ⟨hpl, hep⟩ := reading_at hpe
    have hctx : (emitted CEv.emit es)[p.1].ctx = c := by rw [reading_step_ctx hR hpl hep]; exact hpc
    have hnc : (emitted CEv.emit es)[p.1] ≠ .crash := by
      intro hcr
      rw [hcr] at hep
      exact hpnc.1 hep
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
      · rcases hcr with hcr | hcr
        · exact (hpnc.1 hcr).elim
        · exact (hpnc.2 hcr).elim
    refine ⟨k, c0, d, hek, Hb.sw (Or.inr (Or.inr (Or.inl ⟨c0, c, d, p.2, hkp, hek, hpe, hpc, hof⟩))), ?_⟩
    rintro ⟨m, hm, h1, h2⟩
    have hkm := hR.hb _ _ h1
    have hmp := hR.hb _ _ h2
    have hml : m < (emitted CEv.emit es).length := by omega
    rcases hm with hm | hm
    · obtain ⟨_, hme⟩ := reading_at hm
      exact (hnk m hkm hmp).1 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])
    · obtain ⟨_, hme⟩ := reading_at hm
      exact (hnk m hkm hmp).2 (by rw [List.getElem?_eq_getElem hml, readStep_crashWarm_inv hme.symm])
  · intro hc p hp
    obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
    rcases mine_iff.mp hpm with hpc | hpcr
    rotate_left
    · rcases hpcr with hpcr | hpcr
      · exact Or.inr (Or.inr (Or.inr (Or.inl hpcr)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpcr))))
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
        obtain ⟨hout, hcoh, hconf, _, hkind, horder, hrf, hlab, ha, hdur, _, _⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        subst ha
        subst hdur
        refine ⟨_, _, hep, hkind, horder, hlab, fun hk => ?_, fun hwk => hcoh hwk, fun hconfc => ?_⟩
        · have hAread : ev.kind = .read := hk
          have hfaith := allSteps_at hg.faithful hpl
          rw [hr] at hfaith
          have hval : ev.value =
              ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).word ev.loc :=
            hfaith.2.2 hrf hAread
          have hvis : VisInv ((State.empty dom dR).after ((emitted CEv.emit es).take p.1))
              (readRun (State.empty dom dR) [] ((emitted CEv.emit es).take p.1)) :=
            (vis_run dom (emitted CEv.emit es) hg.memorySafe
              (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)
              (not_mem_undWrite_of_memorySafe hg.memorySafe) p.1 (Nat.le_of_lt hpl)).1
          have hpre : ∀ k, k < p.1 → (readRun (State.empty dom dR) [] ((emitted CEv.emit es).take p.1))[k]? =
              (readRun (State.empty dom dR) [] (emitted CEv.emit es))[k]? := by
            intro k hk
            obtain ⟨l, hl⟩ := reading_prefix (State.empty dom dR) (emitted CEv.emit es) p.1
            rw [hl]
            exact (List.getElem?_append_left (by
              rw [readRun_take_length _ _ (Nat.le_of_lt hpl)]; exact hk)).symm
          have hlen : (readRun (State.empty dom dR) [] ((emitted CEv.emit es).take p.1)).length = p.1 :=
            readRun_take_length _ _ (Nat.le_of_lt hpl)
          have huw : ∀ (l v i : Nat), (readRun (State.empty dom dR) [] ((emitted CEv.emit es).take p.1))[i]?
              ≠ some (Ev.undWrite l v) := by
            intro l v i hi
            obtain ⟨hk2, hread⟩ := reading_at hi
            have hmem : ((emitted CEv.emit es).take p.1)[i]'hk2 ∈ emitted CEv.emit es :=
              List.mem_of_mem_take (List.getElem_mem hk2)
            cases hst : ((emitted CEv.emit es).take p.1)[i]'hk2 with
            | undWrite l'' v'' =>
              rw [hst] at hread hmem
              dsimp only [readStep] at hread
              injection hread with h1 h2
              subst h1
              subst h2
              exact not_mem_undWrite_of_memorySafe hg.memorySafe l v hmem
            | _ =>
              rw [hst] at hread
              dsimp only [readStep] at hread
              cases hread
          have hrv := readValue_vis (domB := dom) (dR := dR) hvis hpre hlen huw ev.loc
          rw [empty_after_durRegion _ _ _ (fun snap hmem =>
            not_mem_restore_of_cryptoHygienic hg.cryptoHygienic snap (List.mem_of_mem_take hmem))] at hrv
          rw [← hval] at hrv
          refine ⟨?_, ?_⟩
          · show (if ev.kind = .write then none else
                visibleUpdate ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).durRegion
                  (readRun (State.empty dom dR) [] ((emitted CEv.emit es).take p.1)) ev.loc) =
              visibleUpdate (readX dom dR (emitted CEv.emit es)).durRegion
                ((readX dom dR (emitted CEv.emit es)).upTo p.1) ev.loc
            rw [if_neg (fun h => by rw [hAread] at h; cases h), upTo_readX dom _ (Nat.le_of_lt hpl),
              empty_after_durRegion _ _ _ (fun snap hmem =>
                not_mem_restore_of_cryptoHygienic hg.cryptoHygienic snap (List.mem_of_mem_take hmem)),
              show (readX dom dR (emitted CEv.emit es)).durRegion = dR from rfl]
          · show ReadValue (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR)
              ev.loc (if ev.kind = .write then none else
                visibleUpdate ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).durRegion
                  (readRun (State.empty dom dR) [] ((emitted CEv.emit es).take p.1)) ev.loc) ev.value
            rw [if_neg (fun h => by rw [hAread] at h; cases h),
              empty_after_durRegion _ _ _ (fun snap hmem =>
                not_mem_restore_of_cryptoHygienic hg.cryptoHygienic snap (List.mem_of_mem_take hmem))]
            exact hrv
        · have hms := allSteps_at hg.memorySafe hpl
          rw [hr] at hms
          obtain ⟨⟨_, cellNow, hcellNow, _, hgenNow⟩, _, cellNow2, hcellNow2, _, _, _,
            hlayoutEq, _, _⟩ := hms
          rw [hcellNow] at hcellNow2
          cases hcellNow2
          exact confined_transport hg hR hpl hpe (Or.inl hpc) hout
            ⟨cellNow, hcellNow, hgenNow, hlayoutEq⟩ (hconf hconfc)
      | devWrite o via ev =>
        right
        right
        left
        rw [hr] at ho hctx hep
        obtain ⟨hout, hdma, hkind, hconf, _, horder, _, hlab, _⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        refine ⟨toHandle via, ev, hep, hkind, hdma, horder, hlab, fun hconfc => ?_⟩
        have hconfA : ConfinedA hw ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)) o via ev := by
          rcases hconf hconfc with ⟨hheld, hwr, hrev⟩ | ⟨hwr, hflush, sz, hcache, hpg, hlay⟩
          · exact Or.inl ⟨hheld, fun _ => hwr, hrev⟩
          · exact Or.inr ⟨fun _ => hwr, hflush, sz, hcache, hpg, hlay⟩
        have hms := allSteps_at hg.memorySafe hpl
        rw [hr] at hms
        obtain ⟨_, ⟨_, cellNow, hcellNow, _, hgenNow⟩, _, cellNow2, hcellNow2, _, _, _,
          hlayoutEq, _, _⟩ := hms
        rw [hcellNow] at hcellNow2
        cases hcellNow2
        obtain ⟨ht1, ht2, ht3, ht4⟩ := confined_transport hg hR hpl hpe (Or.inl hpc) hout
          ⟨cellNow, hcellNow, hgenNow, hlayoutEq⟩ hconfA
        exact ⟨ht1, ht2 hkind, ht3, ht4⟩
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
          rw [cellsAt_after dom dom (emitted CEv.emit es) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) base]
          cases hc : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base <;> rfl
        have hdomc := outside_dom_eq_dom horig hg hc (Nat.le_of_lt hpl)
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hep, ?_, hpos, hpb, hps, hbnd,
          ⟨hgen, hlab, hdomc⟩⟩)))))
        exact fun b n hd => hdr b n ((empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hg.cryptoHygienic snap (List.mem_of_mem_take hmem))).trans hd)
      | allocFresh c' base size label kind purpose dur layout exec shp content =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hdur, hshape, hz, _, hkind, hpos, hexec, _, hdr, _, _, hly, hpb, hps, hbnd, hcontent⟩ := ho
        subst hdur hshape hkind hexec hly
        have hcc : c' = c := hctx
        subst hcc
        have hgen : (((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base).elim 0
              (fun cell => cell.gen + 1) =
            (((Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).cellsAt p.1
              base).elim 0 fun c => c.2.1 + 1) := by
          rw [cellsAt_after dom dom _ (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) base]
          cases hc : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base <;> rfl
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, hep, hz, ?_, hpos, hpb, hps, hbnd,
          hgen⟩))))))
        exact fun b n hd => hdr b n ((empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hg.cryptoHygienic snap (List.mem_of_mem_take hmem))).trans hd)
      | grant c' d cap a shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hnodev, ⟨hheld, _⟩, ha, hshp⟩ := ho
        subst ha
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep, hnodev, hshp,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hconf _ _ _ _ _ _ (hep ▸ hpe)).2⟩)))))))
      | share c' d cap shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hnodev, ⟨hheld, _⟩, hshp⟩ := ho
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep, hnodev, hshp,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hsh _ _ _ _ _ (hep ▸ hpe)).2⟩))))))))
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
            rw [ih, createdLabelAt_after_take (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) p.1 (Nat.le_of_lt hpl) cap]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c' , _, _, hep, hout', hnoSig,
          (heldList_read dom dom _ c' (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (Nat.le_of_lt hpl)).symm,
          (by rw [hshpA, heldList_read dom dom _ c' (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic) (Nat.le_of_lt hpl)]; congr 1; exact hfold _ _)⟩)))))))))
      | flushDev o loc gen =>
        rw [hr] at hep hctx
        have hoc : o = c := hctx
        subst hoc
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨loc, gen, hep⟩))))))))))
      | resetDev d =>
        rw [hr] at hep
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨d, hep⟩)))))))))))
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
      | undRegRead o r' v =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | aliasPage virt phys size =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | physObsCF o pc nxt =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | restore snap =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | hwFlip k v =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | fork snap =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | crashWarm =>
        rw [hr] at hep
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hep))))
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
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | _ =>
        rw [hr] at hTk
        cases hTk

end Gabbro.Core.AB
