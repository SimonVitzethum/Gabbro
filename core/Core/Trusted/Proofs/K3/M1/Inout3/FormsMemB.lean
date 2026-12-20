module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemRunsBClass
public import Core.Trusted.Proofs.K3.M1.Inout4.DoneStepsB
public import Core.Trusted.Proofs.K3.PG.FormsB
public import Core.Trusted.Proofs.K3.M1.F1.FamB4.PortableSimB
public import Core.Trusted.Proofs.K3.PG.PrefixB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB4

/-!
  Event forms and prefix transfers for `p_mem` over machine B (assignment K3-W2b
  r5): the built tail events (its allocation, sequential store and load, its send
  at label `0`, ticks and touches), the exclusions and field readings the
  classification (`b_class_mem`) gives, domain `0` everywhere, happens-before and
  crash-between agreement on a prefix under appending (generalised over the
  exclusion facts, so the access synchronises-with case is transferred rather
  than excluded), the recorded cells on a prefix, and the label of a received
  answer. The `p_inout` originals are `Inout4/FormsB.lean`.
-/

/-- A built event of an appendage at `p_mem`. -/
def YEvFormMem (e : Ev) : Prop :=
  (∃ b gen owner d, e = .alloc 0 b 512 gen owner 0 .data 0 d (fun _ => some (0, 1)) 0 ∧
    b + 512 ≤ 2 ^ 64) ∨
  (∃ b g d, e = .access ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d) ∨
  (∃ b g rf v d, e = .access ⟨b, g, true⟩ ⟨0, .read, b, .sc, v, rf, 1, 0, 0⟩ none d) ∨
  (∃ d _rd, e = .tick 0 d _rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
  e = .send 0 ⟨512, 0, 512⟩ 0 false none

/-- The send event of `p_mem`. -/
def sendEvMem : Ev :=
  .send 0 ⟨512, 0, 512⟩ 0 false none

/-- Every built event has the classified form of `p_mem`. -/
theorem yFormMem_to_bform {base : Nat} {e : Ev} (h : YEvFormMem e) :
    BEventFormMem base e := by
  rcases h with ⟨b, gen, owner, d, rfl, hb⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rf, v, d, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl
  · exact Or.inl ⟨b, gen, owner, d, rfl, hb⟩
  · exact Or.inr (Or.inr (Or.inl ⟨b, g, d, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, rf, v, d, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _rd, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

/-- A classified event of `p_mem` is no spawn. -/
theorem bformMem_not_spawn {base : Nat} {e : Ev} (h : BEventFormMem base e)
    {c0 c d : Nat} (heq : e = .spawn c0 c d) : False := by
  rcases h with ⟨b, gen, owner, dd, rfl, -⟩ | ⟨dd, rfl⟩ | ⟨b, g, dd, rfl⟩ |
    ⟨b, g, rf, v, d, rfl⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of `p_mem` is no domain switch. -/
theorem bformMem_not_switch {base : Nat} {e : Ev} (h : BEventFormMem base e)
    {c d : Nat} (heq : e = .switchDomain c d) : False := by
  rcases h with ⟨b, gen, owner, dd, rfl, -⟩ | ⟨dd, rfl⟩ | ⟨b, g, dd, rfl⟩ |
    ⟨b, g, rf, v, d, rfl⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of `p_mem` is no end of a context. -/
theorem bformMem_not_endCtx {base : Nat} {e : Ev} (h : BEventFormMem base e)
    {c : Nat} (heq : e = .endCtx c) : False := by
  rcases h with ⟨b, gen, owner, dd, rfl, -⟩ | ⟨dd, rfl⟩ | ⟨b, g, dd, rfl⟩ |
    ⟨b, g, rf, v, d, rfl⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of `p_mem` is no forced exit. -/
theorem bformMem_not_preempt {base : Nat} {e : Ev} (h : BEventFormMem base e)
    {c0 c : Nat} {hs : List Handle} (heq : e = .preempt c0 c hs) : False := by
  rcases h with ⟨b, gen, owner, dd, rfl, -⟩ | ⟨dd, rfl⟩ | ⟨b, g, dd, rfl⟩ |
    ⟨b, g, rf, v, d, rfl⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A built event of `p_mem` is no fault. -/
theorem yFormMem_not_fault {e : Ev} (h : YEvFormMem e)
    {l v : Nat} (heq : e = .fault l v) : False := by
  rcases h with ⟨b, gen, owner, d, rfl, -⟩ | ⟨b, g, d, rfl⟩ |
    ⟨b, g, rf, v, d, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> cases heq

/-- A built event of `p_mem` is no domain switch and no spawn. -/
theorem yFormMem_ne {e : Ev} (h : YEvFormMem e) :
    (∀ c d, e ≠ Ev.switchDomain c d) ∧ ∀ c c' d, e ≠ Ev.spawn c c' d := by
  refine ⟨fun c d heq => ?_, fun c c' d heq => ?_⟩ <;>
    rcases h with ⟨b, gen, owner, dd, rfl, -⟩ | ⟨b, g, dd, rfl⟩ | ⟨b, g, rf, v, dd, rfl⟩ |
      ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;>
    cases heq

/-- A classified event of `p_mem` is no domain switch and no spawn. -/
theorem bformMem_ne {base : Nat} {e : Ev} (h : BEventFormMem base e) :
    (∀ c d, e ≠ Ev.switchDomain c d) ∧ ∀ c c' d, e ≠ Ev.spawn c c' d := by
  refine ⟨fun c d heq => ?_, fun c c' d heq => ?_⟩ <;>
    rcases h with ⟨b, gen, owner, dd, rfl, -⟩ | ⟨dd, rfl⟩ | ⟨b, g, dd, rfl⟩ |
      ⟨b, g, rf, v, d, rfl⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl |
      ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
      ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A built event of `p_mem` that is no crash is a non-hardware event of
    context `0`. -/
theorem ctx0_of_yFormMem_ne {e : Ev} (h : YEvFormMem e) (hne : e ≠ .crash) :
    e.ctx = 0 ∧ e.ofHw = false := by
  rcases h with ⟨b, gen, owner, d, rfl, -⟩ | ⟨b, g, d, rfl⟩ |
    ⟨b, g, rf, v, d, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩

/-- The fields of an allocation event of `p_mem` in classified form. -/
theorem bformMem_alloc_fields {base : Nat} {e : Ev} (h : BEventFormMem base e)
    {c b s g o l : Nat} {k : CellKind} {p du shp : Nat} {ly : Nat → Option (Nat × Nat)}
    (heq : e = .alloc c b s g o l k p du ly shp) :
    c = 0 ∧ s = 512 ∧ l = 0 ∧ k = .data ∧ p = 0 ∧ b + s ≤ 2 ^ 64 := by
  rcases h with ⟨b2, gen2, owner2, dd, heq2, hb2⟩ | ⟨dd, heq2⟩ | ⟨b2, g2, dd, heq2⟩ |
    ⟨b2, g2, rf, v, dd, heq2⟩ | ⟨dd, _rd, heq2⟩ | ⟨cell, w, heq2⟩ | heq2 |
    ⟨m, heq2, -, -⟩ | heq2 | ⟨pc, n, cell, w, sc, ds, heq2, -⟩ |
    ⟨cell, w, heq2⟩ | ⟨l2, heq2⟩ | ⟨l', heq2⟩
  · have h3 : (Ev.alloc c b s g o l k p du ly shp : Ev) =
        .alloc 0 b2 512 gen2 owner2 0 .data 0 dd (fun _ => some (0, 1)) 0 :=
      heq.symm.trans heq2
    simp only [Ev.alloc.injEq] at h3
    obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl, -, -, -⟩ := h3
    exact ⟨rfl, rfl, rfl, rfl, rfl, hb2⟩
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq
  · cases heq2.symm.trans heq

  · cases heq2.symm.trans heq
/-- Context `0` is in domain `0` at every index of an execution of `p_mem`. -/
theorem domainAt_zero_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    {y : Execution} (hyE : M.execsB txt h y) :
    ∀ i d, y.DomainAt 0 i d → d = 0 := by
  have hform : ∀ i e, y.event i = some e → BEventFormMem base e :=
    b_class_mem F hrows hyE
  intro i d hd
  rcases hd with ⟨s, -, hs, -⟩ | ⟨-, hstart⟩
  · exact ((bformMem_ne (hform s _ hs)).1 0 d rfl).elim
  · rcases hstart with ⟨s, c0, hs, -⟩ | ⟨-, hdom⟩
    · exact ((bformMem_ne (hform s _ hs)).2 c0 0 d rfl).elim
    · rw [hyE.1.2.1, F.domainsF 0] at hdom
      exact hdom.symm

/-- Context `0` is in domain `0` at every index of an appended execution. -/
theorem domainAt_append_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {y : Execution}
    (hL : ∀ e ∈ evList y, BEventFormMem base e) {tail : List Ev}
    (htail : ∀ e ∈ tail, YEvFormMem e) (i : Nat) :
    (Execution.ofList (evList y ++ tail) (M.initDom txt) none).DomainAt 0 i 0 := by
  apply f1_domainAt_ofList (F.domainsF 0) _ i
  intro j e hj
  have hform : BEventFormMem base e :=
    (List.mem_append.mp (List.mem_of_getElem? hj)).elim (hL e)
      (fun hh => yFormMem_to_bform (htail e hh))
  exact bformMem_ne hform

/-- Context `0` is in domain `0` at every index of an execution built from a
    classified list and built tail events. -/
theorem domainAt_list_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {L tail : List Ev}
    (hL : ∀ e ∈ L, BEventFormMem base e) (htail : ∀ e ∈ tail, YEvFormMem e)
    (i : Nat) :
    (Execution.ofList (L ++ tail) (M.initDom txt) none).DomainAt 0 i 0 := by
  apply f1_domainAt_ofList (F.domainsF 0) _ i
  intro j e hj
  have hform : BEventFormMem base e :=
    (List.mem_append.mp (List.mem_of_getElem? hj)).elim (hL e)
      (fun hh => yFormMem_to_bform (htail e hh))
  exact bformMem_ne hform

/-- An answer received in an execution of `p_mem` is at label `0` with a word
    payload, in context `0` or any other. -/
theorem recv_label_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} {y : Execution} (hyE : M.execsB txt h y) :
    ∀ i c m, y.event i = some (.recv c m) → m.label = 0 ∧ m.payload < 2 ^ 64 := by
  intro i c m hi
  obtain ⟨hlab, hpay⟩ := hyE.2.2.1 i c m hi
  refine ⟨?_, hpay⟩
  rw [hlab, labelOfText_eq_qlabel, F.qlabelF]

/-- Happens-before on a prefix is preserved under appending, both ways, for an
    execution whose classified events exclude spawns, ends and forced exits
    (the access synchronises-with case is transferred by the event equalities
    on the prefix). -/
theorem hb_append_iff_gen {y : Execution} (hWF : y.WellFormed)
    (hnoSpawn : ∀ i e, y.event i = some e → ∀ c0 c d, e ≠ .spawn c0 c d)
    (hnoEnd : ∀ i e, y.event i = some e → ∀ c, e ≠ .endCtx c)
    (hnoPreempt : ∀ i e, y.event i = some e → ∀ c0 c hs, e ≠ .preempt c0 c hs)
    (hHoffY : y.handoff = canonicalHandoff y.event) (dom : Ctx → Nat) (tail : List Ev)
    {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    Hb (Execution.ofList (evList y ++ tail) dom none) i j ↔ Hb y i j := by
  have hevEq : ∀ {k : Nat}, k < y.size →
      (Execution.ofList (evList y ++ tail) dom none).event k = y.event k :=
    fun hk => ofList_append_event hWF tail hk
  constructor
  · intro hHb
    induction hHb with
    | @po i j hpo =>
      exact Hb.po ((po_append_iff hWF tail hi hj).mp hpo)
    | @sw i j hsw =>
      rcases hsw with ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, hjEv, hw1, hr1, ha2,
        hrf2, hloc2, hij⟩ | hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ |
        ⟨c, c', hEnd, -, -⟩ | ⟨-, hpre⟩ |
        ⟨h, e, a, d, c, h2, hiEv, hjEv, hbase, hgen, hij2, hnoc, hctx, hnosp⟩ |
        ⟨h, e, c, h2, hiEv, hjEv, hbase, hgen, hij2, hnoc, hctx, hnosp⟩ |
        ⟨h, cg, ddg, ag, shpg, c, h2, hiEv, hjEv, hbase, hgen, hij2, hnoc, hctx, hnosp⟩ |
        ⟨h, csh, ddsh, shpsh, c, h2, hiEv, hjEv, hbase, hgen, hij2, hnoc, hctx, hnosp⟩ |
        ⟨hh, e, l, hw, hjEv⟩
      · refine Hb.sw (Or.inl ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, ?_, ?_, hw1, hr1,
          ha2, hrf2, hloc2, hij⟩)
        · rw [hevEq hi] at hiEv
          exact hiEv
        · rw [hevEq hj] at hjEv
          exact hjEv
      · refine Hb.sw (Or.inr (Or.inl ?_))
        rw [hHoffY]
        exact (canonical_append_iff hWF tail hi hj).mp hh
      · have hiy : y.event i = some (.spawn c c' d) := by
          rw [← hevEq hi]
          exact hsp
        exact (hnoSpawn i _ hiy c c' d rfl).elim
      · have hiy : y.event i = some (.endCtx c') := by
          rw [← hevEq hi]
          exact hEnd
        exact (hnoEnd i _ hiy c' rfl).elim
      · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
        · have hjy : y.event j = some (.preempt c c' hs) := by
            rw [← hevEq hj]
            exact hpreJ
          exact (hnoPreempt j _ hjy c c' hs rfl).elim
        · have hiy : y.event i = some (.preempt c c' hs) := by
            rw [← hevEq hi]
            exact hpreI
          exact (hnoPreempt i _ hiy c c' hs rfl).elim
      · have hiEv' : y.event i = some (.access h e a d) := by
          rw [← hevEq hi]
          exact hiEv
        have hjEv' : y.event j = some (.revoke c h2) := by
          rw [← hevEq hj]
          exact hjEv
        have hnoc' : ∀ k, i < k → k < j → y.event k ≠ some .crash := by
          intro k hik hkj
          rw [← hevEq (show k < y.size by omega)]
          exact hnoc k hik hkj
        have hnosp' : ¬∃ s c₀ d, s < j ∧ y.event s = some (.spawn c₀ e.ctx d) := by
          rintro ⟨s, c0, d0, hsj, hsp⟩
          rw [← hevEq (show s < y.size by omega)] at hsp
          exact hnosp ⟨s, c0, d0, hsj, hsp⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, e, a, d, c, h2, hiEv', hjEv', hbase, hgen, hij2, hnoc', hctx, hnosp'⟩))))))
      · have hiEv' : y.event i = some (.devWrite h e) := by
          rw [← hevEq hi]
          exact hiEv
        have hjEv' : y.event j = some (.revoke c h2) := by
          rw [← hevEq hj]
          exact hjEv
        have hnoc' : ∀ k, i < k → k < j → y.event k ≠ some .crash := by
          intro k hik hkj
          rw [← hevEq (show k < y.size by omega)]
          exact hnoc k hik hkj
        have hnosp' : ¬∃ s c₀ d, s < j ∧ y.event s = some (.spawn c₀ e.ctx d) := by
          rintro ⟨s, c0, d0, hsj, hsp⟩
          rw [← hevEq (show s < y.size by omega)] at hsp
          exact hnosp ⟨s, c0, d0, hsj, hsp⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, e, c, h2, hiEv', hjEv', hbase, hgen, hij2, hnoc', hctx, hnosp'⟩)))))))
      · have hiEv' : y.event i = some (.grant cg ddg h ag shpg) := by
          rw [← hevEq hi]
          exact hiEv
        have hjEv' : y.event j = some (.revoke c h2) := by
          rw [← hevEq hj]
          exact hjEv
        have hnoc' : ∀ k, i < k → k < j → y.event k ≠ some .crash := by
          intro k hik hkj
          rw [← hevEq (show k < y.size by omega)]
          exact hnoc k hik hkj
        have hnosp' : ¬∃ s c₀ d, s < j ∧ y.event s = some (.spawn c₀ cg d) := by
          rintro ⟨s, c0, d0, hsj, hsp⟩
          rw [← hevEq (show s < y.size by omega)] at hsp
          exact hnosp ⟨s, c0, d0, hsj, hsp⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, cg, ddg, ag, shpg, c, h2, hiEv', hjEv', hbase, hgen, hij2, hnoc', hctx, hnosp'⟩))))))))
      · have hiEv' : y.event i = some (.share csh ddsh h shpsh) := by
          rw [← hevEq hi]
          exact hiEv
        have hjEv' : y.event j = some (.revoke c h2) := by
          rw [← hevEq hj]
          exact hjEv
        have hnoc' : ∀ k, i < k → k < j → y.event k ≠ some .crash := by
          intro k hik hkj
          rw [← hevEq (show k < y.size by omega)]
          exact hnoc k hik hkj
        have hnosp' : ¬∃ s c₀ d, s < j ∧ y.event s = some (.spawn c₀ csh d) := by
          rintro ⟨s, c0, d0, hsj, hsp⟩
          rw [← hevEq (show s < y.size by omega)] at hsp
          exact hnosp ⟨s, c0, d0, hsj, hsp⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, csh, ddsh, shpsh, c, h2, hiEv', hjEv', hbase, hgen, hij2, hnoc', hctx, hnosp'⟩))))))))))
      · have hiEv' : y.event i = some (.devWrite hh e) := by
          rw [← hevEq hi]
          exact hw.1
        have hjEv' : y.event j = some (.drainDev l) := by
          rw [← hevEq hj]
          exact hjEv
        have hw' : newestDevWriteAt y.event l i j hh e :=
          ⟨hiEv', hw.2.1, hw.2.2.1, hw.2.2.2.1,
            fun w' h' e' ha hb hev hc =>
              hw.2.2.2.2.1 w' h' e' ha hb ((hevEq (show w' < y.size by omega)).trans hev) hc,
            fun k ha hb hkcr =>
              hw.2.2.2.2.2.1 k ha hb ((hevEq (show k < y.size by omega)).trans hkcr),
            fun k ha hb hkcr =>
              hw.2.2.2.2.2.2 k ha hb ((hevEq (show k < y.size by omega)).trans hkcr)⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hh, e, l, hw', hjEv'⟩)))))))))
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
      rcases hsw with ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, hjEv, hw1, hr1, ha2,
        hrf2, hloc2, hij⟩ | hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ |
        ⟨c, c', hEnd, -, -⟩ | ⟨-, hpre⟩ |
        ⟨h, e, a, d, c, h2, hiEv, hjEv, hbase, hgen, hij2, hnoc, hctx, hnosp⟩ |
        ⟨h, e, c, h2, hiEv, hjEv, hbase, hgen, hij2, hnoc, hctx, hnosp⟩ |
        ⟨h, cg, ddg, ag, shpg, c, h2, hiEv, hjEv, hbase, hgen, hij2, hnoc, hctx, hnosp⟩ |
        ⟨h, csh, ddsh, shpsh, c, h2, hiEv, hjEv, hbase, hgen, hij2, hnoc, hctx, hnosp⟩ |
        ⟨hh, e, l, hw, hjEv⟩
      · refine Hb.sw (Or.inl ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, ?_, ?_, hw1, hr1,
          ha2, hrf2, hloc2, hij⟩)
        · rw [hevEq hi]
          exact hiEv
        · rw [hevEq hj]
          exact hjEv
      · rw [hHoffY] at hh
        exact Hb.sw (Or.inr (Or.inl ((canonical_append_iff hWF tail hi hj).mpr hh)))
      · exact (hnoSpawn i _ hsp c c' d rfl).elim
      · exact (hnoEnd i _ hEnd c' rfl).elim
      · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
        · exact (hnoPreempt j _ hpreJ c c' hs rfl).elim
        · exact (hnoPreempt i _ hpreI c c' hs rfl).elim
      · have hiEv' : (Execution.ofList (evList y ++ tail) dom none).event i =
            some (.access h e a d) := by
          rw [hevEq hi]
          exact hiEv
        have hjEv' : (Execution.ofList (evList y ++ tail) dom none).event j =
            some (.revoke c h2) := by
          rw [hevEq hj]
          exact hjEv
        have hnoc' : ∀ k, i < k → k < j →
            (Execution.ofList (evList y ++ tail) dom none).event k ≠ some .crash := by
          intro k hik hkj
          rw [hevEq (show k < y.size by omega)]
          exact hnoc k hik hkj
        have hnosp' : ¬∃ s c₀ d, s < j ∧
            (Execution.ofList (evList y ++ tail) dom none).event s =
              some (.spawn c₀ e.ctx d) := by
          rintro ⟨s, c0, d0, hsj, hsp⟩
          rw [hevEq (show s < y.size by omega)] at hsp
          exact hnosp ⟨s, c0, d0, hsj, hsp⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, e, a, d, c, h2, hiEv', hjEv', hbase, hgen, hij2, hnoc', hctx, hnosp'⟩))))))
      · have hiEv' : (Execution.ofList (evList y ++ tail) dom none).event i =
            some (.devWrite h e) := by
          rw [hevEq hi]
          exact hiEv
        have hjEv' : (Execution.ofList (evList y ++ tail) dom none).event j =
            some (.revoke c h2) := by
          rw [hevEq hj]
          exact hjEv
        have hnoc' : ∀ k, i < k → k < j →
            (Execution.ofList (evList y ++ tail) dom none).event k ≠ some .crash := by
          intro k hik hkj
          rw [hevEq (show k < y.size by omega)]
          exact hnoc k hik hkj
        have hnosp' : ¬∃ s c₀ d, s < j ∧
            (Execution.ofList (evList y ++ tail) dom none).event s =
              some (.spawn c₀ e.ctx d) := by
          rintro ⟨s, c0, d0, hsj, hsp⟩
          rw [hevEq (show s < y.size by omega)] at hsp
          exact hnosp ⟨s, c0, d0, hsj, hsp⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, e, c, h2, hiEv', hjEv', hbase, hgen, hij2, hnoc', hctx, hnosp'⟩)))))))
      · have hiEv' : (Execution.ofList (evList y ++ tail) dom none).event i =
            some (.grant cg ddg h ag shpg) := by
          rw [hevEq hi]
          exact hiEv
        have hjEv' : (Execution.ofList (evList y ++ tail) dom none).event j =
            some (.revoke c h2) := by
          rw [hevEq hj]
          exact hjEv
        have hnoc' : ∀ k, i < k → k < j →
            (Execution.ofList (evList y ++ tail) dom none).event k ≠ some .crash := by
          intro k hik hkj
          rw [hevEq (show k < y.size by omega)]
          exact hnoc k hik hkj
        have hnosp' : ¬∃ s c₀ d, s < j ∧
            (Execution.ofList (evList y ++ tail) dom none).event s =
              some (.spawn c₀ cg d) := by
          rintro ⟨s, c0, d0, hsj, hsp⟩
          rw [hevEq (show s < y.size by omega)] at hsp
          exact hnosp ⟨s, c0, d0, hsj, hsp⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, cg, ddg, ag, shpg, c, h2, hiEv', hjEv', hbase, hgen, hij2, hnoc', hctx, hnosp'⟩))))))))
      · have hiEv' : (Execution.ofList (evList y ++ tail) dom none).event i =
            some (.share csh ddsh h shpsh) := by
          rw [hevEq hi]
          exact hiEv
        have hjEv' : (Execution.ofList (evList y ++ tail) dom none).event j =
            some (.revoke c h2) := by
          rw [hevEq hj]
          exact hjEv
        have hnoc' : ∀ k, i < k → k < j →
            (Execution.ofList (evList y ++ tail) dom none).event k ≠ some .crash := by
          intro k hik hkj
          rw [hevEq (show k < y.size by omega)]
          exact hnoc k hik hkj
        have hnosp' : ¬∃ s c₀ d, s < j ∧
            (Execution.ofList (evList y ++ tail) dom none).event s =
              some (.spawn c₀ csh d) := by
          rintro ⟨s, c0, d0, hsj, hsp⟩
          rw [hevEq (show s < y.size by omega)] at hsp
          exact hnosp ⟨s, c0, d0, hsj, hsp⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, csh, ddsh, shpsh, c, h2, hiEv', hjEv', hbase, hgen, hij2, hnoc', hctx, hnosp'⟩))))))))))
      · have hiEv' : (Execution.ofList (evList y ++ tail) dom none).event i =
            some (.devWrite hh e) := by
          rw [hevEq hi]
          exact hw.1
        have hjEv' : (Execution.ofList (evList y ++ tail) dom none).event j =
            some (.drainDev l) := by
          rw [hevEq hj]
          exact hjEv
        have hw' : newestDevWriteAt (Execution.ofList (evList y ++ tail) dom none).event
            l i j hh e :=
          ⟨hiEv', hw.2.1, hw.2.2.1, hw.2.2.2.1,
            fun w' h' e' ha hb hev hc =>
              hw.2.2.2.2.1 w' h' e' ha hb ((hevEq (show w' < y.size by omega)).symm.trans hev) hc,
            fun k ha hb hkcr =>
              hw.2.2.2.2.2.1 k ha hb ((hevEq (show k < y.size by omega)).symm.trans hkcr),
            fun k ha hb hkcr =>
              hw.2.2.2.2.2.2 k ha hb ((hevEq (show k < y.size by omega)).symm.trans hkcr)⟩
        exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hh, e, l, hw', hjEv'⟩)))))))))
    | @trans i m j h1 h2 ih1 ih2 =>
      have hki : i < m := hWF.hbForward _ _ h1
      have hkj : m < j := hWF.hbForward _ _ h2
      exact Hb.trans (ih1 hi (by omega)) (ih2 (by omega) hj)

/-- Happens-before on a prefix of an appended execution of `p_mem`. -/
theorem hb_append_iff_mem {base : Nat} {y : Execution} (hWF : y.WellFormed)
    (hcls : ∀ i e, y.event i = some e → BEventFormMem base e)
    (hHoffY : y.handoff = canonicalHandoff y.event) (dom : Ctx → Nat) (tail : List Ev)
    {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    Hb (Execution.ofList (evList y ++ tail) dom none) i j ↔ Hb y i j :=
  hb_append_iff_gen hWF
    (fun i e hi c0 c d heq => bformMem_not_spawn (hcls i e hi) heq)
    (fun i e hi c heq => bformMem_not_endCtx (hcls i e hi) heq)
    (fun i e hi c0 c hs heq => bformMem_not_preempt (hcls i e hi) heq)
    hHoffY dom tail hi hj

/-- A crash lies between two prefix indices of an appended execution of
    `p_mem` exactly when it does in the original. -/
theorem crashBetween_append_iff_mem {base : Nat} {y : Execution}
    (hWF : y.WellFormed)
    (hcls : ∀ i e, y.event i = some e → BEventFormMem base e)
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
    exact ⟨k, hky,
      (hb_append_iff_mem hWF hcls hHoffY dom tail ha (by omega)).mp hk1,
      (hb_append_iff_mem hWF hcls hHoffY dom tail (by omega) hb).mp hk2⟩
  · rintro ⟨k, hkcr, hk1, hk2⟩
    have hklt : k < b := hWF.hbForward _ _ hk2
    have hkcrz : (Execution.ofList (evList y ++ tail) dom none).event k = some .crash := by
      have h := ofList_append_event hWF tail (show k < y.size by omega)
      rw [hkcr] at h
      exact h
    exact ⟨k, hkcrz,
      (hb_append_iff_mem hWF hcls hHoffY dom tail ha (by omega)).mpr hk1,
      (hb_append_iff_mem hWF hcls hHoffY dom tail (by omega) hb).mpr hk2⟩

end Gabbro.Core.Goal.M1.Inout
