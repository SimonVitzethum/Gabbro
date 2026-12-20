module

public import Core.Trusted.Proofs.K3.M1.Inout.RunsA
public import Core.Trusted.Proofs.K3.M1.Inout2.StepsActA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification for the ask-once family over machine A (assignment K3-W2): from an
  invariant state, a step is the ask, take, payload read, send or jump of context `0` at
  its address, an environment receive, crash or write-back, a transient run at a body
  address, or noise; the invariant is preserved, with the address moving one body line
  on, the taken answer the newest received answer to question `0`, and register `2`
  holding its payload at the send. The acting case is in `Inout2/StepsActA.lean`.
-/
theorem cstep_inout_class {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {u : CSys} (hu : InoutInv base u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code txt) (M.decl txt) h u e v) :
    InoutInv base v ∧ @InoutEvForm base u e ∧ (∀ st ∈ CEv.emit e, AllowedStepInout st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  obtain ⟨hregInv, hreg2Inv, hlabInv, hrelInv, hcapInv, hcapLabInv, hmsgLabInv, hctlInv0,
    hmsgInv, hmsg1Inv, htakenInv⟩ := hctlInv
  have hctlInvFull : InoutCtlInv (u.ctl 0) := ⟨hregInv, hreg2Inv, hlabInv, hrelInv,
    hcapInv, hcapLabInv, hmsgLabInv, hctlInv0, hmsgInv, hmsg1Inv, htakenInv⟩
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := inout_ctx_eq_zero hu0 hstarted
    subst hc0
    exact cstep_inout_act F hf hc hu0 hout hstarted hended hinstr hexec
  | env houtStep =>
    rcases outsideStep_inout_class F hf hstable href houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨d, rfl⟩)
    · subst hc0
      have href2 : InoutRefInv (Step.apply u.ref (.recv 0 m)) :=
        inoutRefInv_recv href hl hp
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, ?_, ?_, ?_, ?_, hsendCorr⟩, ?_,
        allowed_emit_inout (base := base) (u := u) ?_⟩
      · intro hbase
        have hb := hbaseCorr hbase
        exact ⟨by
          show (Step.apply u.ref (.recv 0 m)).askedBy = []
          exact hb.1, by
          show (Step.apply u.ref (.recv 0 m)).asked = []
          exact hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
      · intro hle
        exact haftInv hle
      · have hlen : (Step.apply u.ref (.recv 0 m)).received.length =
            u.ref.received.length + 1 := by
          simp only [Step.apply, List.length_append, List.length_cons, List.length_nil]
        show (u.ctl 0).taken 1 ≤ (Step.apply u.ref (.recv 0 m)).received.length
        omega
      · intro m' hm'
        exact List.mem_append_left _ (hmsgMem m' hm')
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))))
    · have href2 : InoutRefInv (Step.apply u.ref .crash) := inoutRefInv_crash href
      have hctlInit : ∀ c, CtlZeroInv (Ctl.init (M.code txt) c) :=
        fun c => ctlZeroInv_init
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        allowed_emit_inout (base := base) (u := u) ?_⟩
      · refine Or.inl ?_
        show (Ctl.init (M.code txt) 0).pc = base
        simp only [Ctl.init, F.entryEq 0]
      · intro c _
        refine ⟨?_, hctlInit c⟩
        show (Ctl.init (M.code txt) c).pc = base
        simp only [Ctl.init, F.entryEq c]
      · refine ⟨fun r _ => rfl, pow_pos (show (0 : Nat) < 2 by omega) 64, fun _ => rfl,
          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun r _ => rfl,
          ?_, fun r _ => rfl⟩
        intro m hm
        change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
        simp only [Ctl.init] at hm
        cases hm
      · intro _
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · intro hle
        change base + 1 ≤ (Ctl.init (M.code txt) 0).pc at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · exact Nat.zero_le _
      · intro m hm
        change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
        simp only [Ctl.init] at hm
        cases hm
      · intro hbad
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        rcases hbad with hbad | hbad
        · change (Ctl.init (M.code txt) 0).pc = base + 3 at hbad
          omega
        · change (Ctl.init (M.code txt) 0).pc = base + 4 at hbad
          omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · have href2 : InoutRefInv (Step.apply u.ref (.writeBack l)) :=
        inoutRefInv_writeBack href l
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, ?_, ?_, hsendCorr⟩,
        ?_, allowed_emit_inout (base := base) (u := u) ?_⟩
      · exact htakenLe
      · exact hmsgMem
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
    · have href2 : InoutRefInv (Step.apply u.ref (.drainDev l)) :=
        inoutRefInv_drainDev href l
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, ?_, ?_, hsendCorr⟩,
        ?_, allowed_emit_inout (base := base) (u := u) ?_⟩
      · exact htakenLe
      · exact hmsgMem
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨l, rfl⟩))))))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨l, rfl⟩))))))))))
    · have hfm : (declLines txt).filterMap (fun x => match x with
          | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none) = [] := by
        by_contra hne
        have key : ∀ (ys : List (Gabbro.Core.LibAB.Device × Ctx ×
              Gabbro.Core.LibAB.DeviceParams))
            (acc : List (Gabbro.Core.LibAB.Device × Ctx × Gabbro.Core.LibAB.DeviceParams)),
            acc ≠ [] → ys.foldl (fun acc x => if acc.any (fun y => y.2.1 == x.2.1)
              then acc else acc ++ [x]) acc ≠ [] := by
          intro ys
          induction ys with
          | nil => intro acc hacc; exact hacc
          | cons y ys ih =>
            intro acc hacc
            simp only [List.foldl_cons]
            apply ih
            split
            · exact hacc
            · intro hcon
              rw [List.append_eq_nil_iff] at hcon
              exact hacc hcon.1
        have hne2 : devicesOfText txt ≠ [] := by
          have h2 : ∀ xs : List (Gabbro.Core.LibAB.Device × Ctx ×
                Gabbro.Core.LibAB.DeviceParams),
              xs ≠ [] → xs.foldl (fun acc x => if acc.any (fun y => y.2.1 == x.2.1)
                then acc else acc ++ [x]) [] ≠ [] := by
            intro xs hxs
            obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hxs
            simp only [List.foldl_cons]
            exact key xs' _ (List.cons_ne_nil _ _)
          exact h2 _ hne
        exact hne2 F.devicesF
      have hdev : (M.decl txt).device d = false := by
        show (declLines txt).any (fun l => match l with | .device _ c' _ => c' == d | _ => false) = false
        by_cases htrue : (declLines txt).any
            (fun l => match l with | .device _ c' _ => c' == d | _ => false) = true
        · obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp htrue
          cases l with
          | device dv c' ps =>
            have hmem : (dv, c', (paramsOf ps).normalize) ∈ (declLines txt).filterMap
                (fun x => match x with
                  | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none) :=
              List.mem_filterMap.mpr ⟨.device dv c' ps, hl, rfl⟩
            rw [hfm] at hmem
            cases hmem
          | _ => cases hm
        · cases h2 : (declLines txt).any
              (fun l => match l with | .device _ c' _ => c' == d | _ => false) with
          | false => exact h2
          | true => exact absurd h2 htrue
      have h1 : (M.decl txt).device d = true := houtStep.1
      rw [hdev] at h1
      cases h1
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := inout_ctx_eq_zero hu0 hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, htakenLe, hmsgMem,
      hsendCorr⟩, ?_, allowed_emit_inout (base := base) (u := u) ?_⟩
    · exact inoutRefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, ?_⟩))))))))
      rw [hpcEq]
      exact hpcInv
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, ?_⟩))))))))
      rw [hpcEq]
      exact hpcInv
  | noise htouches =>
    refine ⟨hu0, ?_, allowed_emit_inout (base := base) (u := u) ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, rfl⟩)))))))))
  | glitch hfin hcpu hout hstarted hended =>
    rcases hcpu with h | h
    · rw [hc] at h; cases h
    · rw [hstable] at h; cases h
  | clockJump _ =>
    refine ⟨hu0, ?_, allowed_emit_inout (base := base) (u := u) ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, rfl⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, rfl⟩))))))))))))

end Gabbro.Core.Goal.M1.Inout
