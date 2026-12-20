module

public import Core.Trusted.Proofs.K3.M1.Inout4.SuccB
public import Core.Trusted.Proofs.K3.M1.Inout.BridgeB
public import Core.Trusted.Proofs.K3.M1.Inout.RunsBClass
public import Core.Trusted.Proofs.K3.PG.FormsB
public import Core.Trusted.Proofs.K3.M1.F1.FamB4.PortableSimB
public import Core.Trusted.Proofs.K3.PG.PrefixB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB4

/-!
  Event forms for appending at the ask-once family over machine B (assignment K3-W2b
  r4): the built tail events (its ask, its send with the taken payload, its ticks and
  touches), the exclusions the classification gives, domain `0` everywhere, happens-
  before agreement on the prefix of an appended execution, and the label of a received
  answer in an execution of the family.
-/

/-- A built event of an appendage at the ask-once family. -/
def YEvFormInout (e : Ev) : Prop :=
  e = .ask 0 0 ∨ (∃ v, e = .send 0 ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d _rd, e = .tick 0 d _rd) ∨ (∃ cell w, e = .touch 0 cell w)

/-- Every built event has the classified form of the family. -/
theorem yFormInout_to_bform {base : Nat} {e : Ev} (h : YEvFormInout e) :
    BEventFormInout base e := by
  rcases h with rfl | ⟨v, rfl, hv⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨v, rfl, hv⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨d, _rd, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))

/-- A classified event of the family is no access. -/
theorem bformInout_not_access {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {hh : Handle} {ea : Event} {a : Option Nat} {d : Nat}
    (heq : e = .access hh ea a d) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of the family is no spawn. -/
theorem bformInout_not_spawn {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c0 c d : Nat} (heq : e = .spawn c0 c d) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of the family is no end of a context. -/
theorem bformInout_not_endCtx {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c : Nat} (heq : e = .endCtx c) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of the family is no forced exit. -/
theorem bformInout_not_preempt {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c0 c : Nat} {hs : List Handle} (heq : e = .preempt c0 c hs) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A built event is no fault. -/
theorem yFormInout_not_fault {e : Ev} (h : YEvFormInout e)
    {l v : Nat} (heq : e = .fault l v) : False := by
  rcases h with rfl | ⟨vv, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> cases heq

/-- A built event is no domain switch and no spawn. -/
theorem yFormInout_ne {e : Ev} (h : YEvFormInout e) :
    (∀ c d, e ≠ Ev.switchDomain c d) ∧ ∀ c c' d, e ≠ Ev.spawn c c' d := by
  refine ⟨fun c d heq => ?_, fun c c' d heq => ?_⟩ <;>
    rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> cases heq

/-- A classified event is no domain switch and no spawn. -/
theorem bformInout_ne {base : Nat} {e : Ev} (h : BEventFormInout base e) :
    (∀ c d, e ≠ Ev.switchDomain c d) ∧ ∀ c c' d, e ≠ Ev.spawn c c' d := by
  refine ⟨fun c d heq => ?_, fun c c' d heq => ?_⟩ <;>
    rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
      ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
      ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A built event that is no crash is a non-hardware event of context `0`. -/
theorem ctx0_of_yFormInout_ne {e : Ev} (h : YEvFormInout e) (hne : e ≠ .crash) :
    e.ctx = 0 ∧ e.ofHw = false := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- Context `0` is in domain `0` at every index of an execution of the ask-once family. -/
theorem domainAt_zero_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    {y : Execution} (hyE : M.execsB txt h y) :
    ∀ i d, y.DomainAt 0 i d → d = 0 := by
  have hform : ∀ i e, y.event i = some e → BEventFormInout base e :=
    b_class_inout F hrows hyE
  intro i d hd
  rcases hd with ⟨s, -, hs, -⟩ | ⟨-, hstart⟩
  · exact ((bformInout_ne (hform s _ hs)).1 0 d rfl).elim
  · rcases hstart with ⟨s, c0, hs, -⟩ | ⟨-, hdom⟩
    · exact ((bformInout_ne (hform s _ hs)).2 c0 0 d rfl).elim
    · rw [hyE.1.2.1, F.domainsF 0] at hdom
      exact hdom.symm

/-- Context `0` is in domain `0` at every index of an appended execution. -/
theorem domainAt_append_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {y : Execution}
    (hL : ∀ e ∈ evList y, BEventFormInout base e) {tail : List Ev}
    (htail : ∀ e ∈ tail, YEvFormInout e) (i : Nat) :
    (Execution.ofList (evList y ++ tail) (M.initDom txt) none).DomainAt 0 i 0 := by
  apply f1_domainAt_ofList (F.domainsF 0) _ i
  intro j e hj
  have hform : BEventFormInout base e :=
    (List.mem_append.mp (List.mem_of_getElem? hj)).elim (hL e)
      (fun hh => yFormInout_to_bform (htail e hh))
  exact bformInout_ne hform

/-- An answer received in an execution of the ask-once family is at label `0` with a
    word payload, in context `0` or any other. -/
theorem recv_label_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} {y : Execution} (hyE : M.execsB txt h y) :
    ∀ i c m, y.event i = some (.recv c m) → m.label = 0 ∧ m.payload < 2 ^ 64 := by
  intro i c m hi
  obtain ⟨hlab, hpay⟩ := hyE.2.2.1 i c m hi
  refine ⟨?_, hpay⟩
  rw [hlab, labelOfText_eq_qlabel, F.qlabelF]

/-- Happens-before on a prefix is preserved under appending, both ways. -/
theorem hb_append_iff_inout {base : Nat} {y : Execution} (hWF : y.WellFormed)
    (hcls : ∀ i e, y.event i = some e → BEventFormInout base e)
    (hHoffY : y.handoff = canonicalHandoff y.event) (dom : Ctx → Nat) (tail : List Ev)
    {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    Hb (Execution.ofList (evList y ++ tail) dom none) i j ↔ Hb y i j := by
  have hev : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom none).event k = y.event k := by
    intro k hk
    obtain ⟨e, he, hi'⟩ := getElem_evList hWF hk
    rw [he, ofList_event, List.getElem?_append_left (by
      rw [length_evList hWF]; exact hk)]
    exact hi'
  constructor
  · intro hHb
    induction hHb with
    | @po i j hpo =>
      exact Hb.po ((po_append_iff hWF tail hi hj).mp hpo)
    | @sw i j hsw =>
      rcases hsw with ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, -, -, -, -, -, -, -⟩ |
        hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ | ⟨c, c', hEnd, -, -⟩ | ⟨-, hpre⟩ | hrev
      · have hiy : y.event i = some (.access hh1 e1 a1 d1) := by
          rw [← ofList_append_event hWF tail hi]
          exact hiEv
        exact (bformInout_not_access (hcls _ _ hiy) rfl).elim
      · refine Hb.sw (Or.inr (Or.inl ?_))
        rw [hHoffY]
        exact (canonical_append_iff hWF tail hi hj).mp hh
      · have hiy : y.event i = some (.spawn c c' d) := by
          rw [← ofList_append_event hWF tail hi]
          exact hsp
        exact (bformInout_not_spawn (hcls _ _ hiy) rfl).elim
      · have hiy : y.event i = some (.endCtx c') := by
          rw [← ofList_append_event hWF tail hi]
          exact hEnd
        exact (bformInout_not_endCtx (hcls _ _ hiy) rfl).elim
      · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
        · have hjy : y.event j = some (.preempt c c' hs) := by
            rw [← ofList_append_event hWF tail hj]
            exact hpreJ
          exact (bformInout_not_preempt (hcls _ _ hjy) rfl).elim
        · have hiy : y.event i = some (.preempt c c' hs) := by
            rw [← ofList_append_event hWF tail hi]
            exact hpreI
          exact (bformInout_not_preempt (hcls _ _ hiy) rfl).elim
      · rcases hrev with ⟨hh, e, a, d, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, e, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, cg, ddg, ag, shpg, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, csh, ddsh, shpsh, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          hdrain
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, e, a, d, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · rw [← ofList_append_event hWF tail hi]
            exact hiEv
          · rw [← ofList_append_event hWF tail hj]
            exact hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hev k (by omega)).trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hev s (by omega)).trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, e, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · rw [← ofList_append_event hWF tail hi]
            exact hiEv
          · rw [← ofList_append_event hWF tail hj]
            exact hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hev k (by omega)).trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hev s (by omega)).trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, cg, ddg, ag, shpg, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · rw [← ofList_append_event hWF tail hi]
            exact hiEv
          · rw [← ofList_append_event hWF tail hj]
            exact hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hev k (by omega)).trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hev s (by omega)).trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, csh, ddsh, shpsh, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · rw [← ofList_append_event hWF tail hi]
            exact hiEv
          · rw [← ofList_append_event hWF tail hj]
            exact hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hev k (by omega)).trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hev s (by omega)).trans hsp⟩
        · obtain ⟨hh, ee, ll, hnew, hdrainEq⟩ := hdrain
          apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          refine ⟨hh, ee, ll, ?_, ?_⟩
          · exact ⟨by rw [← ofList_append_event hWF tail hi]; exact hnew.1, hnew.2.1,
              hnew.2.2.1, hnew.2.2.2.1,
              fun w' h' e' hw1 hw2 hev hw3 hl =>
                hnew.2.2.2.2.1 w' h' e' hw1 hw2
                  (by rw [← ofList_append_event hWF tail (show w' < y.size by omega)]; exact hev) hw3 hl,
              fun k hk1 hk2 hev =>
                hnew.2.2.2.2.2.1 k hk1 hk2
                  (by rw [← ofList_append_event hWF tail (show k < y.size by omega)]; exact hev),
              fun k hk1 hk2 hev =>
                hnew.2.2.2.2.2.2 k hk1 hk2
                  (by rw [← ofList_append_event hWF tail (show k < y.size by omega)]; exact hev)⟩
          · rw [← ofList_append_event hWF tail hj]
            exact hdrainEq
    | @trans i m j h1 h2 ih1 ih2 =>
      have hzWF := ofList_wellFormed_any (evs := evList y ++ tail) (dom := dom)
        (dur := none)
      have hki : i < m := hzWF.hbForward _ _ h1
      have hkj : m < j := hzWF.hbForward _ _ h2
      exact Hb.trans (ih1 hi (by omega)) (ih2 (by omega) hj)
  · intro hHb
    induction hHb with
    | @po i j hpo =>
      exact Hb.po ((po_append_iff hWF tail hi hj).mpr hpo)
    | @sw i j hsw =>
      rcases hsw with ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, -, -, -, -, -, -, -⟩ |
        hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ | ⟨c, c', hEnd, -, -⟩ | ⟨-, hpre⟩ | hrev
      · exact (bformInout_not_access (hcls _ _ hiEv) rfl).elim
      · rw [hHoffY] at hh
        exact Hb.sw (Or.inr (Or.inl ((canonical_append_iff hWF tail hi hj).mpr hh)))
      · exact (bformInout_not_spawn (hcls _ _ hsp) rfl).elim
      · exact (bformInout_not_endCtx (hcls _ _ hEnd) rfl).elim
      · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
        · exact (bformInout_not_preempt (hcls _ _ hpreJ) rfl).elim
        · exact (bformInout_not_preempt (hcls _ _ hpreI) rfl).elim
      · rcases hrev with ⟨hh, e, a, d, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, e, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, cg, ddg, ag, shpg, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, csh, ddsh, shpsh, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          hdrain
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, e, a, d, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · rw [hev i hi]
            exact hiEv
          · rw [hev j hj]
            exact hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hev k (by omega)).symm.trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj,
              (hev s (by omega)).symm.trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, e, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · rw [hev i hi]
            exact hiEv
          · rw [hev j hj]
            exact hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hev k (by omega)).symm.trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj,
              (hev s (by omega)).symm.trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, cg, ddg, ag, shpg, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · rw [hev i hi]
            exact hiEv
          · rw [hev j hj]
            exact hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hev k (by omega)).symm.trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj,
              (hev s (by omega)).symm.trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, csh, ddsh, shpsh, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · rw [hev i hi]
            exact hiEv
          · rw [hev j hj]
            exact hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hev k (by omega)).symm.trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj,
              (hev s (by omega)).symm.trans hsp⟩
        · obtain ⟨hh, ee, ll, hnew, hdrainEq⟩ := hdrain
          apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          refine ⟨hh, ee, ll, ?_, ?_⟩
          · exact ⟨(hev i hi).trans hnew.1, hnew.2.1, hnew.2.2.1, hnew.2.2.2.1,
              fun w' h' e' hw1 hw2 hev' hw3 hl =>
                hnew.2.2.2.2.1 w' h' e' hw1 hw2 ((hev w' (by omega)).symm.trans hev') hw3 hl,
              fun k hk1 hk2 hev' =>
                hnew.2.2.2.2.2.1 k hk1 hk2 ((hev k (by omega)).symm.trans hev'),
              fun k hk1 hk2 hev' =>
                hnew.2.2.2.2.2.2 k hk1 hk2 ((hev k (by omega)).symm.trans hev')⟩
          · exact (hev j hj).trans hdrainEq
    | @trans i m j h1 h2 ih1 ih2 =>
      have hki : i < m := hWF.hbForward _ _ h1
      have hkj : m < j := hWF.hbForward _ _ h2
      exact Hb.trans (ih1 hi (by omega)) (ih2 (by omega) hj)

/-- A crash lies between two prefix indices of an appended execution exactly when it
    does in the original. -/
theorem crashBetween_append_iff_inout {base : Nat} {y : Execution}
    (hWF : y.WellFormed)
    (hcls : ∀ i e, y.event i = some e → BEventFormInout base e)
    (hHoffY : y.handoff = canonicalHandoff y.event) (dom : Ctx → Nat) (tail : List Ev)
    {a b : Nat} (ha : a < y.size) (hb : b < y.size) :
    (Execution.ofList (evList y ++ tail) dom none).CrashBetween a b ↔
      y.CrashBetween a b := by
  constructor
  · rintro ⟨k, hkcr, hk1, hk2⟩
    have hzWF := ofList_wellFormed_any (evs := evList y ++ tail) (dom := dom)
      (dur := none)
    have hklt : k < b := hzWF.hbForward _ _ hk2
    have hky : y.event k = some .crash := by
      rw [← ofList_append_event hWF tail (by omega)]
      exact hkcr
    exact ⟨k, hky, (hb_append_iff_inout hWF hcls hHoffY dom tail ha (by omega)).mp hk1,
      (hb_append_iff_inout hWF hcls hHoffY dom tail (by omega) hb).mp hk2⟩
  · rintro ⟨k, hkcr, hk1, hk2⟩
    have hklt : k < b := hWF.hbForward _ _ hk2
    have hkcrz : (Execution.ofList (evList y ++ tail) dom none).event k = some .crash := by
      have h := ofList_append_event hWF tail (show k < y.size by omega)
      rw [hkcr] at h
      exact h
    exact ⟨k, hkcrz,
      (hb_append_iff_inout hWF hcls hHoffY dom tail ha (by omega)).mpr hk1,
      (hb_append_iff_inout hWF hcls hHoffY dom tail (by omega) hb).mpr hk2⟩

end Gabbro.Core.Goal.M1.Inout
