module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.DoneMainB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.AssemblyB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.TransientB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Transfer of a thread of the session body from an execution to the execution
  built by appending events to its event list (assignment K3-W5b r2, task 2;
  the `TransferF1B` pattern of W1e): by induction on the thread derivation,
  every constructor is rebuilt in the appended execution, whose events,
  program order, hand-overs, happens-before and timing-cell states agree with
  the original on the prefix. The only freedom is the state named by a
  still-unticked owed instruction at the end (`CtrlRel`). At a take with no
  events after it, the appended execution may instead take a latest
  crash-free answer of the prefix, with the continuation rebuilt from that
  successor by the done provider.
-/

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

/-- The transfer of a thread of the session body under appending. -/
theorem sess_thread_transfer_append {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} (hc : h.cpuFaults = false) {y : Execution} (hyE : M.execsB txt h y)
    {P : List Ev → Prop}
    (hdone : ∀ {t : TCtl}, SessBInv t → ∃ tu tail, CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
        (idxList (evList y).length tail) ∧
      (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread y (M.code txt) h 0 t evs →
      SessBInv t → (∀ p ∈ evs, y.event p.1 = some p.2) →
      ∃ tu tail, CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
          (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail := by
  have hWF : y.WellFormed := hyE.1.1
  have hHoffY : y.handoff = canonicalHandoff y.event := hyE.1.2.2.2.2.2.2.2.2.2
  have hcls : ∀ i e, y.event i = some e → SessBEventForm e := sess_b_class F hc hyE
  have hLforms : ∀ e ∈ evList y, SessBEventForm e := sessBform_evList F hc hyE
  have hdomZ : ∀ (tail : List Ev), (∀ e ∈ tail, SessYEvForm e) → ∀ i,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).DomainAt 0 i 0 :=
    fun tail ht i => sess_domainAt_append (F.domainsF 0) hLforms ht i
  have huarchEq : ∀ (tail : List Ev) (j : Nat), j ≤ y.size → ∀ cell,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).uarchAt j cell =
        y.uarchAt j cell :=
    fun tail j hj cell => uarchAt_eq_of_event_eq
      (fun k hk => sess_ofList_append_event hWF tail hk) j hj cell
  have hlt_of_event : ∀ {i : Nat} {e : Ev}, y.event i = some e → i < y.size :=
    fun {i} {e} hi => (hWF.domain i).mp (by rw [hi]; exact Option.isSome_some)
  have hlen : (evList y).length = y.size := length_evList hWF
  have hnowY : ∀ (c : Ctx) (j : Nat) (m : Message), y.event j = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro c j m hj
    obtain ⟨h1, h2⟩ := hyE.2.2.1 j c m hj
    rw [labelOfText_eq_qlabel, F.qlabelF] at h1
    exact ⟨h1, h2⟩
  have hn : ∀ (tail : List Ev) (evs : List (Nat × Ev)),
      nextIndex (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
          (evs ++ idxList (evList y).length tail) = nextIndex y evs := by
    intro tail evs
    cases evs with
    | nil =>
      cases tail with
      | nil =>
        simp only [nextIndex, idxList, ofList_size, List.append_nil, length_evList hWF]
      | cons e0 tail0 =>
        simp only [nextIndex, idxList, List.nil_append, length_evList hWF]
    | cons p rest => rfl
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _
    obtain ⟨tu, tail, h1, h2, h3, h4, h5⟩ := hdone ht
    exact ⟨tu, tail, h1, h2, h3, h4, h5⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hdm0 : dm = 0 := sess_domainAt_zero F hc hyE _ dm hdm
    subst hdm0
    have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
      hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
      F.instrCases t.pc ins hins
    · rw [rins] at hs
      cases hs
    · -- Take.
      subst rins
      by_cases hEvEmpty : evs = []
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
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'zdef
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
              · simp only [ht'zdef, hr1, ↓reduceIte]
                exact hmsgLab r
            · intro r hr
              simp only [ht'zdef, hr, ↓reduceIte]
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
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'nonedef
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
              · simp only [ht'nonedef, hr1, ↓reduceIte]
                exact hmsgLab r
            · intro r hr
              simp only [ht'nonedef, hr, ↓reduceIte]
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
      · -- Normal: the take step has events after it.
        obtain ⟨p0, evs1, rfl⟩ : ∃ p0 evs1, evs = p0 :: evs1 :=
          List.exists_cons_of_ne_nil hEvEmpty
        have hnp0 : nextIndex y (p0 :: evs1) < y.size := by
          have hmem : p0 ∈ p0 :: evs1 := List.mem_cons_self
          exact hlt_of_event (hev p0 hmem)
        cases hs with
        | take m q j msg hevJ hqidJ hHbJ hncJ hmaxJ =>
          set t'take : TCtl := { t.atJoin (M.code txt).joinAt with
            msg := (fun r => if r = 1 then some (j, msg) else
              (t.atJoin (M.code txt).joinAt).msg r),
            msgLab := (fun r => if r = 1 then
              joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r),
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'takedef
          have hsucc : SessBInv { t'take with owed := some ⟨Instr.take 1 0,
              t.view (Instr.take 1 0), t.touchOf t'take (Instr.take 1 0), h.timingCell 0,
              w, false⟩ } :=
            sessBInv_silent_take ht' hpc1 (fun j msg hj => hnowY 0 j msg hj)
              (Silent.take 1 0 j msg hevJ hqidJ hHbJ hncJ hmaxJ) (dm := 0) (w := w)
              (j := j) (msg := msg)
          obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc hev
          have hj : j < y.size := hlt_of_event hevJ
          have hevZ : (evList y ++ tail')[j]? = some (.recv 0 msg) := by
            rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj)]
            obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj
            have hee : e = Ev.recv 0 msg := Option.some.inj (he.symm.trans hevJ)
            rw [hee] at hi'
            exact hi'
          have hevN : (evList y ++ tail')[(evList y).length]? =
              some (tail'.getD 0 .crash) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self]
            cases tail' with
            | nil => exact absurd rfl htailne
            | cons e0 tail0 =>
              simp only [List.getElem?_cons_zero, List.getD_cons_zero]
          have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              h.hash 0 (nextIndex y (p0 :: evs1)) (t.atJoin (M.code txt).joinAt)
              (Instr.take 1 0) t'take :=
            Silent.take 1 0 j msg hevZ hqidJ
              (by
                rw [← hn tail' (p0 :: evs1)]
                exact sess_hb_append hWF hcls hHoffY hj hnp0 hHbJ)
              (by
                rintro ⟨k, hkEv, hk1, hk2⟩
                have hklt : k < y.size := Nat.lt_trans
                  ((ofList_wellFormed_any (evs := evList y ++ tail')
                    (dom := M.initDom txt) (dur := none)).hbForward _ _ hk2) hnp0
                have hkj : j < k := (ofList_wellFormed_any (evs := evList y ++ tail')
                  (dom := M.initDom txt) (dur := none)).hbForward _ _ hk1
                have hkEvL : y.event k = some .crash := by
                  have h2 : (evList y ++ tail')[k]? = some .crash := hkEv
                  rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hklt)] at h2
                  obtain ⟨e, he, hi'⟩ := getElem_evList hWF hklt
                  rw [he, Option.some.inj (hi'.symm.trans h2)]
                exact hncJ ⟨k, hkEvL,
                  sess_hb_append_rev hWF hcls hHoffY hj hklt hk1,
                  sess_hb_append_rev hWF hcls hHoffY hklt hnp0 hk2⟩)
              (fun j'' msg'' hev'' hqid'' hHb'' hnc'' => by
                have hj''lt : j'' < y.size := Nat.lt_trans
                  ((ofList_wellFormed_any (evs := evList y ++ tail')
                    (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb'') hnp0
                have hevL : y.event j'' = some (.recv 0 msg'') := by
                  have h2 : (evList y ++ tail')[j'']? = some (.recv 0 msg'') := hev''
                  rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj''lt)] at h2
                  obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj''lt
                  rw [he, Option.some.inj (hi'.symm.trans h2)]
                have hHbY : Hb y j'' (nextIndex y (p0 :: evs1)) :=
                  sess_hb_append_rev hWF hcls hHoffY hj''lt hnp0 hHb''
                have hncY : ¬ y.CrashBetween j'' (nextIndex y (p0 :: evs1)) := by
                  rintro ⟨k, hkEv, hk1, hk2⟩
                  have hklt : k < y.size := Nat.lt_trans (hWF.hbForward _ _ hk2) hnp0
                  have hevK : (evList y ++ tail')[k]? = some .crash := by
                    rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hklt)]
                    obtain ⟨e, he, hi'⟩ := getElem_evList hWF hklt
                    rw [Option.some.inj (he.symm.trans hkEv)] at hi'
                    exact hi'
                  exact hnc'' ⟨k, hevK,
                    sess_hb_append hWF hcls hHoffY hj''lt hklt hk1,
                    sess_hb_append hWF hcls hHoffY hklt hnp0 hk2⟩
                rcases hmaxJ j'' msg'' hevL hqid'' hHbY hncY with rfl | hHbJJ
                · exact Or.inl rfl
                · exact Or.inr (sess_hb_append hWF hcls hHoffY hj''lt hj hHbJJ))
          have hinstr : (M.code txt).instr t.pc = some (Instr.take 1 0) := by
            rw [hpc1]
            exact F.instrTake
          rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
            hcellEq, htuEq, -⟩
          · exact ⟨t, tail', Or.inl rfl,
              Thread.silent 0 w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
          · have hp1 : p1 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
                t.touchOf t'take (Instr.take 1 0), h.timingCell 0, w, false⟩ :=
              (Option.some.inj hs1).symm
            subst hp1
            have hp2 : p2 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
                t.touchOf t'take (Instr.take 1 0), h.timingCell 0, p2.w, false⟩ := by
              cases p2 with
              | mk pi pv pt pcell pw ptk =>
                simp only [Pending.mk.injEq]
                refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
                exact htkEq.symm
            rw [htuEq, hp2] at hth'
            exact ⟨t, tail', Or.inl rfl,
              Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
        | takeNone m q hcond =>
          set t'none2 : TCtl := { t.atJoin (M.code txt).joinAt with
            msg := (fun r => if r = 1 then none else
              (t.atJoin (M.code txt).joinAt).msg r),
            msgLab := (fun r => if r = 1 then
              joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r),
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'none2def
          have hsucc : SessBInv { t'none2 with owed := some ⟨Instr.take 1 0,
              t.view (Instr.take 1 0), t.touchOf t'none2 (Instr.take 1 0), h.timingCell 0,
              w, false⟩ } :=
            sessBInv_silent_take ht' hpc1 (fun j msg hj => hnowY 0 j msg hj)
              (Silent.takeNone 1 0 hcond) (dm := 0) (w := w) (j := 0) (msg := ⟨0, 0, 0⟩)
          obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc hev
          have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              h.hash 0 (nextIndex y (p0 :: evs1)) (t.atJoin (M.code txt).joinAt)
              (Instr.take 1 0) t'none2 :=
            Silent.takeNone 1 0 (fun j'' msg'' hev'' hqid'' hHb'' => by
              have hj''lt : j'' < y.size := Nat.lt_trans
                ((ofList_wellFormed_any (evs := evList y ++ tail')
                  (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb'') hnp0
              have hevL : y.event j'' = some (.recv 0 msg'') := by
                have h2 : (evList y ++ tail')[j'']? = some (.recv 0 msg'') := hev''
                rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj''lt)] at h2
                obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj''lt
                rw [he, Option.some.inj (hi'.symm.trans h2)]
              have hHbY : Hb y j'' (nextIndex y (p0 :: evs1)) :=
                sess_hb_append_rev hWF hcls hHoffY hj''lt hnp0 hHb''
              obtain ⟨k, hkEv, hk1, hk2⟩ := hcond j'' msg'' hevL hqid'' hHbY
              have hklt : k < y.size := Nat.lt_trans (hWF.hbForward _ _ hk2) hnp0
              have hevK : (evList y ++ tail')[k]? = some .crash := by
                rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hklt)]
                obtain ⟨e, he, hi'⟩ := getElem_evList hWF hklt
                rw [Option.some.inj (he.symm.trans hkEv)] at hi'
                exact hi'
              exact ⟨k, hevK,
                sess_hb_append hWF hcls hHoffY hj''lt hklt hk1,
                sess_hb_append hWF hcls hHoffY hklt hnp0 hk2⟩)
          have hinstr : (M.code txt).instr t.pc = some (Instr.take 1 0) := by
            rw [hpc1]
            exact F.instrTake
          rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
            hcellEq, htuEq, -⟩
          · exact ⟨t, tail', Or.inl rfl,
              Thread.silent 0 w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
          · have hp1 : p1 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
                t.touchOf t'none2 (Instr.take 1 0), h.timingCell 0, w, false⟩ :=
              (Option.some.inj hs1).symm
            subst hp1
            have hp2 : p2 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
                t.touchOf t'none2 (Instr.take 1 0), h.timingCell 0, p2.w, false⟩ := by
              cases p2 with
              | mk pi pv pt pcell pw ptk =>
                simp only [Pending.mk.injEq]
                refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
                exact htkEq.symm
            rw [htuEq, hp2] at hth'
            exact ⟨t, tail', Or.inl rfl,
              Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
    · -- Payload read.
      subst rins
      have hsucc := sessBInv_silent_msgPayload ht' hpc1 hs (dm := 0) (w := w)
      cases hs with
      | msgPayload r m =>
        set t'msg : TCtl := ((t.atJoin (M.code txt).joinAt).put 2
          (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.payload)
          (joinLabel (joinLabel (((t.atJoin (M.code txt).joinAt).msg 1).elim 0
            fun p => p.2.label) ((t.atJoin (M.code txt).joinAt).msgLab 1))
            ((t.atJoin (M.code txt).joinAt).ctlLab))).next with ht'msgdef
        obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc hev
        have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            h.hash 0 (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              (evs ++ idxList (evList y).length tail')) (t.atJoin (M.code txt).joinAt)
            (Instr.msgPayload 2 1) t'msg :=
          Silent.msgPayload 2 1
        have hinstr : (M.code txt).instr t.pc = some (Instr.msgPayload 2 1) := by
          rw [hpc1]
          exact F.instrMsg
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
          hcellEq, htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
        · have hp1 : p1 = ⟨Instr.msgPayload 2 1, t.view (Instr.msgPayload 2 1),
              t.touchOf t'msg (Instr.msgPayload 2 1), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨Instr.msgPayload 2 1, t.view (Instr.msgPayload 2 1),
              t.touchOf t'msg (Instr.msgPayload 2 1), h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
              exact htkEq.symm
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
    · rw [rins] at hs
      cases hs
    · -- Jump.
      subst rins
      have hsucc := sessBInv_silent_jump ht' hs (dm := 0) (w := w)
      cases hs with
      | jump k =>
        set t'jump : TCtl := { t.atJoin (M.code txt).joinAt with pc := 2 } with ht'jumpdef
        obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc hev
        have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            h.hash 0 (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              (evs ++ idxList (evList y).length tail')) (t.atJoin (M.code txt).joinAt)
            (Instr.jump 2) t'jump :=
          Silent.jump 2
        have hinstr : (M.code txt).instr t.pc = some (Instr.jump 2) := by
          rw [hpc1]
          exact F.instrJump
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
          hcellEq, htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
        · have hp1 : p1 = ⟨Instr.jump 2, t.view (Instr.jump 2),
              t.touchOf t'jump (Instr.jump 2), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨Instr.jump 2, t.view (Instr.jump 2),
              t.touchOf t'jump (Instr.jump 2), h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
              exact htkEq.symm
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hdm0 : dm = 0 := sess_domainAt_zero F hc hyE _ dm hdm
    subst hdm0
    have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
      hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
    have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
    have hlab2' : (t.atJoin (M.code txt).joinAt).lab 2 = 0 := hlab 2
    have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    have hctlLab := sessBInv_ctlLab (C := M.code txt) (t := t) hctl
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
      F.instrCases t.pc ins hins
    · -- Ask.
      subst rins
      have hsucc := sessBInv_emit_ask ht' hpc1 hem (dm := 0) (w := w)
      cases hem with
      | ask q =>
        set t'ask : TCtl := (t.atJoin (M.code txt).joinAt).next with ht'askdef
        obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc (fun pp hp =>
          hev pp (List.mem_cons_of_mem _ hp))
        refine ⟨t, tail', Or.inl rfl, ?_, hY', htailne, hP'⟩
        simp only [hreg0]
        have hemZ : ∀ w', Emits (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            h (fun ins' => h.dur ins' w' (t.view ins')) 0 i
            (t.atJoin (M.code txt).joinAt) (Instr.ask 0) (.ask 0 0)
            ((t.atJoin (M.code txt).joinAt).next) := by
          intro w'
          have h1 := Emits.ask (x := Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            (hw := h) (dur := fun ins' => h.dur ins' w' (t.view ins')) (c := 0) (i := i)
            (t := t.atJoin (M.code txt).joinAt) 0
          rwa [hreg0] at h1
        have hinstr : (M.code txt).instr t.pc = some (Instr.ask 0) := by
          rw [hpc1]
          exact F.instrAsk
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
          hcellEq, htuEq, -⟩
        · exact Thread.emit 0 w hown hinstr (hemZ w) (hdomZ _ hY' _) hth'
        · have hp1 : p1 = ⟨Instr.ask 0, t.view (Instr.ask 0),
              t.touchOf t'ask (Instr.ask 0), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨Instr.ask 0, t.view (Instr.ask 0),
              t.touchOf t'ask (Instr.ask 0), h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
              exact htkEq.symm
          rw [htuEq, hp2] at hth'
          exact Thread.emit 0 p2.w hown hinstr (hemZ p2.w) (hdomZ _ hY' _) hth'
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · -- Send.
      subst rins
      have hsucc := sessBInv_emit_send ht' hpc1 hem (dm := 0) (w := w)
      cases hem with
      | send q0 p0 lb ch0 rel auth ai hA =>
        have hai : ai = none := hA
        subst hai
        set t'send : TCtl := (t.atJoin (M.code txt).joinAt).next with ht'senddef
        obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc (fun pp hp =>
          hev pp (List.mem_cons_of_mem _ hp))
        simp only [hreg0, hlab0', hlab2', hctlLab, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, ite_false, joinLabel, Nat.or_zero, Nat.zero_or]
        have hemZ : ∀ w', Emits (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            h (fun ins' => h.dur ins' w' ((t.atJoin (M.code txt).joinAt).view ins')) 0 i
            (t.atJoin (M.code txt).joinAt) (.send 0 2 0 0 false none)
            (.send 0 ⟨0, 0, ((t.atJoin (M.code txt).joinAt).reg 2)⟩ 0 false none)
            ((t.atJoin (M.code txt).joinAt).next) :=
          fun w' => sess_emits_send ht' w' i
        have hinstr : (M.code txt).instr t.pc = some (.send 0 2 0 0 false none) := by
          rw [hpc1]
          exact F.instrSend
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
          hcellEq, htuEq, -⟩
        · refine ⟨t, tail', Or.inl rfl, ?_, hY', htailne, hP'⟩
          exact Thread.emit 0 w hown hinstr (hemZ w) (hdomZ _ hY' _) hth'
        · have hp1 : p1 = ⟨.send 0 2 0 0 false none,
              t.view (.send 0 2 0 0 false none),
              t.touchOf t'send (.send 0 2 0 0 false none), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨.send 0 2 0 0 false none,
              t.view (.send 0 2 0 0 false none),
              t.touchOf t'send (.send 0 2 0 0 false none), h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
              exact htkEq.symm
          rw [htuEq, hp2] at hth'
          refine ⟨t, tail', Or.inl rfl, ?_, hY', htailne, hP'⟩
          exact Thread.emit 0 p2.w hown hinstr (hemZ p2.w) (hdomZ _ hY' _) hth'
    · rw [rins] at hem
      cases hem
  | @tick t pd i evs hown htk hu hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    have hsucc : SessBInv { t with owed := some { pd with ticked := true } } :=
      sessBInv_tick ht' hown htk
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp))
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.tick 0 (h.dur pd.ins pd.w pd.view) pd.ins.readsArrival)
        List.mem_cons_self)
    have huZ : (Execution.ofList (evList y ++ tail') (M.initDom txt) none).uarchAt i pd.cell =
        pd.w := by
      rw [huarchEq tail' i hi.le pd.cell]
      exact hu
    rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
      htuEq, hwEq⟩
    · exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hY', htailne, hP'⟩
    · have hp1 : p1 = { pd with ticked := true } := (Option.some.inj hs1).symm
      subst hp1
      have hp2 : p2 = { pd with ticked := true } := by
        cases p2 with
        | mk pi pv pt pcell pw ptk =>
          simp only [Pending.mk.injEq]
          exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, hwEq rfl, htkEq.symm⟩
      rw [htuEq, hp2] at hth'
      exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hY', htailne, hP'⟩
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    have hsucc : SessBInv { t with owed := none } := sessBInv_touch ht' hown htk
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = { t with owed := none } := ctrlRel_of_owed_none rfl hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.touch 0 pd.cell (h.touch (y.uarchAt i pd.cell) pd.ins pd.touch))
        List.mem_cons_self)
    refine ⟨t, tail', Or.inl rfl, ?_, hY', htailne, hP'⟩
    rw [← huarchEq tail' i hi.le pd.cell]
    exact Thread.touch hown htk hth'
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    have hdm0 : dm = 0 := sess_domainAt_zero F hc hyE _ dm hdom
    subst hdm0
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih ht' (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = t := ctrlRel_of_owed_none hown hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.spec 0 pc n (h.timingCell 0) w sc ds) List.mem_cons_self)
    have htr := sess_transientB_transfer_append F hc hyE hY' hi htrans
      (t2 := { t with pc := pc }) rfl
      (fun r => rfl) (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl rfl
      (fun r => rfl) (fun r => rfl)
    rw [← huarchEq tail' i hi.le (h.timingCell 0)] at htr
    exact ⟨t, tail', Or.inl rfl,
      Thread.spec 0 hown (hdomZ _ hY' _) hpcEq hn htr hth', hY', htailne, hP'⟩
  | @answer t i m evs hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih ht' (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp))
    exact ⟨tu', tail', hrel', Thread.answer hth', hY', htailne, hP'⟩
  | @crash t i evs hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih (sessBInv_init F 0)
      (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = TCtl.init (M.code txt) 0 := ctrlRel_init hrel'
    rw [htu] at hth'
    exact ⟨t, tail', Or.inl rfl, Thread.crash hth', hY', htailne, hP'⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
    intro _ _
    rw [hc] at hg
    cases hg
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases t.pc .stop hins <;> cases heq

end Gabbro.Core.Goal.M1.Session
