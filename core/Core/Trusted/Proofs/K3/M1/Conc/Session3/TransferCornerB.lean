module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.DoneMainB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.AssemblyB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-- A bounded predicate with a witness has a maximal witness. -/
/-- A bounded predicate with a witness has a maximal witness. -/
theorem exists_maximal_le {P : Nat → Prop} :
    ∀ {B : Nat}, (∃ j, P j ∧ j ≤ B) → (∀ j, P j → j ≤ B) →
      ∃ m, P m ∧ ∀ j, P j → j ≤ m := by
  intro B
  induction B with
  | zero =>
    intro h0 hB
    obtain ⟨j, hj, hjB⟩ := h0
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨0, hj, fun j' hj' => by have hle := hB j' hj'; omega⟩
  | succ B ih =>
    intro h0 hB
    by_cases hPB : P (B + 1)
    · exact ⟨B + 1, hPB, fun j' hj' => hB j' hj'⟩
    · have hB' : ∀ j, P j → j ≤ B := by
        intro j hj
        have hle := hB j hj
        by_cases hjB : j = B + 1
        · subst hjB
          exact absurd hj hPB
        · omega
      obtain ⟨j, hj, hjB⟩ := h0
      exact ih ⟨j, hj, by
        by_cases hjB2 : j = B + 1
        · subst hjB2
          exact absurd hj hPB
        · omega⟩ hB'

/-- The corner of the thread transfer at a take with no events after it:
    redo the continuation from a latest crash-free answer, or take empty
    when there is none. -/
theorem sess_thread_transfer_take_corner {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (hc : h.cpuFaults = false) {y : Execution}
    (hyE : M.execsB txt h y) {P : List Ev → Prop}
    (hdone : ∀ {t : TCtl}, SessBInv t → ∃ tu tail, CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
        (idxList (evList y).length tail) ∧
      (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail)
    {t : TCtl} {evs : List (Nat × Ev)} (ht : SessBInv t) (hpc1 : t.pc = 2)
    (hown : t.owed = none) (hEvEmpty : evs = []) :
    ∃ tu tail, CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
        (evs ++ idxList (evList y).length tail) ∧
      (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail := by
  subst hEvEmpty
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := ht
  have hWF : y.WellFormed := hyE.1.1
  have hLforms : ∀ e ∈ evList y, SessBEventForm e := sessBform_evList F hc hyE
  have hdomZ : ∀ (tail : List Ev), (∀ e ∈ tail, SessYEvForm e) → ∀ i,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).DomainAt 0 i 0 :=
    fun tail ht i => sess_domainAt_append (F.domainsF 0) hLforms ht i
  have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
    hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
  have hnowY : ∀ (c : Ctx) (j : Nat) (m : Message), y.event j = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro c j m hj
    obtain ⟨h1, h2⟩ := hyE.2.2.1 j c m hj
    rw [labelOfText_eq_qlabel, F.qlabelF] at h1
    exact ⟨h1, h2⟩
  have hlen : (evList y).length = y.size := length_evList hWF
  · -- Corner: the take is the last step of the thread.
    subst hEvEmpty
    by_cases hEx : ∃ (j : Nat) (msg : Message), (evList y)[j]? = some (.recv 0 msg) ∧
        msg.qid = 0 ∧ ∀ k, j < k → (evList y)[k]? ≠ some .crash
    · -- Redo the continuation from a latest crash-free answer.
      obtain ⟨j0, msg0, hj0, hqid0, hnc0⟩ := hEx
      obtain ⟨j', msg', hj', hqid', hnc', hmax'⟩ :
          ∃ (j' : Nat) (msg' : Message), (evList y)[j']? = some (.recv 0 msg') ∧
            msg'.qid = 0 ∧
            (∀ k, j' < k → (evList y)[k]? ≠ some .crash) ∧
            ∀ (j'' : Nat) (msg'' : Message), (evList y)[j'']? = some (.recv 0 msg'') →
              msg''.qid = 0 → (∀ k, j'' < k → (evList y)[k]? ≠ some .crash) → j'' ≤ j' := by
        have hP0 : ∃ j, (∃ msg, (evList y)[j]? = some (.recv 0 msg) ∧ msg.qid = 0 ∧
              ∀ k, j < k → (evList y)[k]? ≠ some .crash) ∧ j ≤ (evList y).length :=
          ⟨j0, ⟨msg0, hj0, hqid0, hnc0⟩,
            Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj0).choose⟩
        have hPb : ∀ j, (∃ msg, (evList y)[j]? = some (.recv 0 msg) ∧ msg.qid = 0 ∧
              ∀ k, j < k → (evList y)[k]? ≠ some .crash) → j ≤ (evList y).length :=
          fun j hj => by
            obtain ⟨msg, hjEv, -, -⟩ := hj
            exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hjEv).choose
        obtain ⟨jm, hjm, hjmax⟩ := exists_maximal_le hP0 hPb
        obtain ⟨msgm, hjm, hqidm, hncm⟩ := hjm
        exact ⟨jm, msgm, hjm, hqidm, hncm, fun j'' msg'' hj'' hqid'' hnc'' =>
          hjmax j'' ⟨msg'', hj'', hqid'', hnc''⟩⟩
      have hj'lt : j' < y.size := by
        rw [← length_evList hWF]
        exact (List.getElem?_eq_some_iff.mp hj').choose
      have hevy' : y.event j' = some (.recv 0 msg') := by
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj'lt
        rw [he, Option.some.inj (hi'.symm.trans hj')]
      obtain ⟨hlabm, hpaym⟩ := hnowY 0 j' msg' hevy'
      set t'z : TCtl := { t.atJoin (M.code txt).joinAt with
        msg := (fun r => if r = 1 then some (j', msg') else
          (t.atJoin (M.code txt).joinAt).msg r),
        msgLab := (fun r => if r = 1 then
          joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
            ((t.atJoin (M.code txt).joinAt).ctlLab)
          else (t.atJoin (M.code txt).joinAt).msgLab r),
        pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with htzdef
      have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
        simp only [TCtl.atJoin, hctl, List.filter_nil]
      have hctlLab := sessBInv_ctlLab (C := M.code txt) (t := t) hctl
      have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
      have hu1z : SessBInv { t'z with owed := some ⟨Instr.take 1 0,
          t.view (Instr.take 1 0), t.touchOf t'z (Instr.take 1 0), h.timingCell 0,
          cellFold (h.timingCell 0) (evList y), false⟩ } := by
        refine ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, ?_⟩)))⟩
        · intro r
          by_cases hr1 : r = 1
          · subst hr1
            show joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
              ((t.atJoin (M.code txt).joinAt).ctlLab) = 0
            rw [hlab0', hctlLab]
            exact joinLabel_zero_zero
          · simp only [htzdef, hr1, ↓reduceIte]
            exact hmsgLab r
        · intro r hr
          simp only [htzdef, hr, ↓reduceIte]
          exact hmsg r hr
        · intro pp mm hh
          have h2 : some (j', msg') = some (pp, mm) := hh
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨hqid', hlabm, hpaym⟩
        · show t.pc + 1 = 3
          rw [hpc1]
      obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := hdone hu1z
      obtain ⟨e0, tail0, rfl⟩ := List.exists_cons_of_ne_nil htailne
      have hevZ : (evList y ++ e0 :: tail0)[j']? = some (.recv 0 msg') := by
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj'lt)]
        exact hj'
      have hevN : (evList y ++ e0 :: tail0)[(evList y).length]? = some e0 := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
      have he0ctx : e0.ctx = 0 ∧ e0.ofHw = false ∧ e0 ≠ .crash := by
        have hf := hY' e0 List.mem_cons_self
        have hne : e0 ≠ .crash := by
          intro hcr
          subst hcr
          rcases hf with hh | ⟨v, hh, -⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ |
            ⟨m, hh, -, -⟩ <;>
            simp only [reduceCtorEq] at hh
        exact ⟨(sessY_ctx0_ne hf hne).1, (sessY_ctx0_ne hf hne).2, hne⟩
      have hsZ : Silent (Execution.ofList (evList y ++ e0 :: tail0) (M.initDom txt) none)
          h.hash 0 (evList y).length (t.atJoin (M.code txt).joinAt) (Instr.take 1 0) t'z :=
        Silent.take 1 0 j' msg' hevZ (by rw [hreg0]; exact hqid')
          (Hb.po ⟨by omega, .recv 0 msg', e0, hevZ, hevN, he0ctx.1.symm, rfl,
            he0ctx.2.1⟩)
          (by
            rintro ⟨k, hkEv, hk1, hk2⟩
            have hkj : j' < k := (ofList_wellFormed_any (evs := evList y ++ e0 :: tail0)
              (dom := M.initDom txt) (dur := none)).hbForward _ _ hk1
            have hklt : k < (evList y).length := by
              have h2 := (ofList_wellFormed_any (evs := evList y ++ e0 :: tail0)
                (dom := M.initDom txt) (dur := none)).hbForward _ _ hk2
              omega
            have hkEvL : (evList y)[k]? = some .crash := by
              have h2 : (evList y ++ e0 :: tail0)[k]? = some .crash := hkEv
              rwa [List.getElem?_append_left hklt] at h2
            exact hnc' k hkj hkEvL)
          (fun j'' msg'' hev'' hqid'' hHb'' hnc'' => by
            have hj''lt : j'' < (evList y).length :=
              (ofList_wellFormed_any (evs := evList y ++ e0 :: tail0)
                (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb''
            have hevL : (evList y)[j'']? = some (.recv 0 msg'') := by
              have h2 : (evList y ++ e0 :: tail0)[j'']? = some (.recv 0 msg'') := hev''
              rwa [List.getElem?_append_left hj''lt] at h2
            have hqid0'' : msg''.qid = 0 := by
              rw [hreg0] at hqid''
              exact hqid''
            have hnc''L : ∀ k, j'' < k → (evList y)[k]? ≠ some .crash := by
              intro k hjk hk
              apply hnc''
              have hklt : k < (evList y).length :=
                (List.getElem?_eq_some_iff.mp hk).choose
              have hevK : (evList y ++ e0 :: tail0)[k]? = some .crash := by
                rw [List.getElem?_append_left hklt]
                exact hk
              have hevLZ : (evList y ++ e0 :: tail0)[j'']? =
                  some (.recv 0 msg'') := by
                rw [List.getElem?_append_left hj''lt]
                exact hevL
              exact ⟨k, hevK,
                hb_crash_right_pg hjk ⟨.recv 0 msg'', hevLZ⟩ hevK,
                hb_crash_left_pg (by omega) hevK ⟨e0, hevN⟩⟩
            have hj''le : j'' ≤ j' := hmax' j'' msg'' hevL hqid0'' hnc''L
            rcases (by omega : j'' = j' ∨ j'' < j') with hjj | hj''lt2
            · exact Or.inl hjj
            · have hevL2 : (evList y ++ e0 :: tail0)[j'']? =
                  some (.recv 0 msg'') := by
                rw [List.getElem?_append_left hj''lt]
                exact hevL
              have hpo : Hb (Execution.ofList (evList y ++ e0 :: tail0)
                  (M.initDom txt) none) j'' j' :=
                Hb.po ⟨hj''lt2, .recv 0 msg'', .recv 0 msg', hevL2, hevZ, rfl, rfl, rfl⟩
              exact Or.inr hpo)
      have hinstr : (M.code txt).instr t.pc = some (Instr.take 1 0) := by
        rw [hpc1]
        exact F.instrTake
      rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
        hcellEq, htuEq, -⟩
      · exact ⟨t, e0 :: tail0, Or.inl rfl,
          Thread.silent 0 (cellFold (h.timingCell 0) (evList y)) hown hinstr hsZ
            (hdomZ _ hY' _) hth', hY', List.cons_ne_nil _ _, hP'⟩
      · have hp1 : p1 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
            t.touchOf t'z (Instr.take 1 0), h.timingCell 0,
            cellFold (h.timingCell 0) (evList y), false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
            t.touchOf t'z (Instr.take 1 0), h.timingCell 0, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
            exact htkEq.symm
        rw [htuEq, hp2] at hth'
        exact ⟨t, e0 :: tail0, Or.inl rfl,
          Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY',
          List.cons_ne_nil _ _, hP'⟩
    · -- No crash-free answer: the empty take, rebuilt over the prefix.
      set t'none : TCtl := { t.atJoin (M.code txt).joinAt with
        msg := (fun r => if r = 1 then none else (t.atJoin (M.code txt).joinAt).msg r),
        msgLab := (fun r => if r = 1 then
          joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
            ((t.atJoin (M.code txt).joinAt).ctlLab)
          else (t.atJoin (M.code txt).joinAt).msgLab r),
        pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with htnonedef
      have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
        simp only [TCtl.atJoin, hctl, List.filter_nil]
      have hctlLab := sessBInv_ctlLab (C := M.code txt) (t := t) hctl
      have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
      have hu1none : SessBInv { t'none with owed := some ⟨Instr.take 1 0,
          t.view (Instr.take 1 0), t.touchOf t'none (Instr.take 1 0), h.timingCell 0,
          w, false⟩ } := by
        refine ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, ?_⟩)))⟩
        · intro r
          by_cases hr1 : r = 1
          · subst hr1
            show joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
              ((t.atJoin (M.code txt).joinAt).ctlLab) = 0
            rw [hlab0', hctlLab]
            exact joinLabel_zero_zero
          · simp only [htnonedef, hr1, ↓reduceIte]
            exact hmsgLab r
        · intro r hr
          simp only [htnonedef, hr, ↓reduceIte]
          exact hmsg r hr
        · intro pp mm hh
          have h2 : (none : Option (Nat × Message)) = some (pp, mm) := hh
          cases h2
        · show t.pc + 1 = 3
          rw [hpc1]
      obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := hdone hu1none
      obtain ⟨e0, tail0, rfl⟩ := List.exists_cons_of_ne_nil htailne
      have hevN : (evList y ++ e0 :: tail0)[(evList y).length]? = some e0 := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
      have he0ctx : e0.ctx = 0 ∧ e0.ofHw = false ∧ e0 ≠ .crash := by
        have hf := hY' e0 List.mem_cons_self
        have hne : e0 ≠ .crash := by
          intro hcr
          subst hcr
          rcases hf with hh | ⟨v, hh, -⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ |
            ⟨m, hh, -, -⟩ <;>
            simp only [reduceCtorEq] at hh
        exact ⟨(sessY_ctx0_ne hf hne).1, (sessY_ctx0_ne hf hne).2, hne⟩
      have hsZ : Silent (Execution.ofList (evList y ++ e0 :: tail0) (M.initDom txt) none)
          h.hash 0 (evList y).length (t.atJoin (M.code txt).joinAt) (Instr.take 1 0)
          t'none :=
        Silent.takeNone 1 0 (fun j'' msg'' hev'' hqid'' hHb'' => by
          have hj''lt : j'' < (evList y).length :=
            (ofList_wellFormed_any (evs := evList y ++ e0 :: tail0)
              (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb''
          have hevL : (evList y)[j'']? = some (.recv 0 msg'') := by
            have h2 : (evList y ++ e0 :: tail0)[j'']? = some (.recv 0 msg'') := hev''
            rwa [List.getElem?_append_left hj''lt] at h2
          have hqid0'' : msg''.qid = 0 := by
            rw [hreg0] at hqid''
            exact hqid''
          have hcrashAfter : ∃ k, j'' < k ∧ (evList y)[k]? = some .crash := by
            by_contra hcon
            apply hEx
            exact ⟨j'', msg'', hevL, hqid0'', fun k hjk hk => hcon ⟨k, hjk, hk⟩⟩
          obtain ⟨k, hjk, hk⟩ := hcrashAfter
          have hklt : k < (evList y).length :=
            (List.getElem?_eq_some_iff.mp hk).choose
          have hevK : (evList y ++ e0 :: tail0)[k]? = some .crash := by
            rw [List.getElem?_append_left hklt]
            exact hk
          have hevLZ : (evList y ++ e0 :: tail0)[j'']? =
              some (.recv 0 msg'') := by
            rw [List.getElem?_append_left hj''lt]
            exact hevL
          exact ⟨k, hevK,
            hb_crash_right_pg hjk ⟨.recv 0 msg'', hevLZ⟩ hevK,
            hb_crash_left_pg (by omega) hevK ⟨e0, hevN⟩⟩)
      have hinstr : (M.code txt).instr t.pc = some (Instr.take 1 0) := by
        rw [hpc1]
        exact F.instrTake
      rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
        hcellEq, htuEq, -⟩
      · exact ⟨t, e0 :: tail0, Or.inl rfl,
          Thread.silent 0 (w) hown hinstr hsZ
            (hdomZ _ hY' _) hth', hY', List.cons_ne_nil _ _, hP'⟩
      · have hp1 : p1 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
            t.touchOf t'none (Instr.take 1 0), h.timingCell 0,
            w, false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
            t.touchOf t'none (Instr.take 1 0), h.timingCell 0, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
            exact htkEq.symm
        rw [htuEq, hp2] at hth'
        exact ⟨t, e0 :: tail0, Or.inl rfl,
          Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY',
          List.cons_ne_nil _ _, hP'⟩

end Gabbro.Core.Goal.M1.Session
