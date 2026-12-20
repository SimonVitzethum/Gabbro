module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBTerm.PrefixTermB
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB

/-!
  Prefix agreement under appending events to an execution (assignment K3-W6 r5):
  happens-before, crashes between two prefix events and domains agree between an
  execution `y` whose hand-overs are canonical and the execution built from its
  event list plus a tail, at prefix indices. Every synchronises-with case is
  rebuilt from the prefix events, which agree, so no classification of `y` is
  needed. The `upTo` folds (held handles, locks, tickets, cells) agree below the
  prefix length, and a timing-cell state at a prefix index agrees.
-/

/-- Happens-before on a prefix agrees between an execution and its event-list append. -/
theorem hb_append_iff_gen {y : Execution} (hWF : y.WellFormed)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev) :
    ∀ {i j : Nat}, i < y.size → j < y.size →
      (Hb y i j ↔ Hb (Execution.ofList (evList y ++ tail) dom0 dur) i j) := by
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom0 dur).event k = y.event k :=
    fun k hk => ofList_append_event_term hWF tail hk
  have hhoZ : ∀ {i j : Nat}, i < y.size → j < y.size →
      ((Execution.ofList (evList y ++ tail) dom0 dur).handoff i j ↔ y.handoff i j) := by
    intro i j hi hj
    show canonicalHandoff (Execution.ofList (evList y ++ tail) dom0 dur).event i j ↔ _
    rw [hHoffY]
    exact canonical_append_iff_term hWF tail hi hj
  intro i j hi hj
  constructor
  · intro hHb
    induction hHb with
    | @po a b hpo =>
      exact Hb.po ((po_append_iff_term hWF tail hi hj).mpr hpo)
    | @sw a b hsw =>
      rcases hsw with ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, hjEv, hw1, hr1, ha1, hrf,
          hloc, hlt⟩ | hh | ⟨c, c', d, e, hlt, hsp, hjEv, hctx, hof⟩ |
        ⟨c, c', hEnd, hJoin, hlt⟩ | ⟨hlt, ⟨c, c', hs, e, hjEv, hiEv, hcase⟩ |
          ⟨c, c', hs, c'', hpreI, hpreJ⟩⟩ |
        ⟨hh1, e1, a1, d1, c, h2, hiEv, hjEv, hbase, hgen, hlt, hncrash, hctxne, hnospawn⟩ |
        ⟨hh1, e1, c, h2, hiEv, hjEv, hbase, hgen, hlt, hncrash, hctxne, hnospawn⟩ |
        ⟨hh1, cg, ddg, ag, shpg, cg', h2, hiEv, hjEv, hbase, hgen, hlt, hncrash, hctxne, hnospawn⟩ |
        ⟨hh1, csh, ddsh, shpsh, csh', h2, hiEv, hjEv, hbase, hgen, hlt, hncrash, hctxne, hnospawn⟩ |
        hdrain
      · refine Hb.sw (Or.inl ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, ?_, ?_, hw1, hr1, ha1, hrf,
          hloc, hlt⟩)
        · rw [hevZ a hi]; exact hiEv
        · rw [hevZ b hj]; exact hjEv
      · exact Hb.sw (Or.inr (Or.inl ((hhoZ hi hj).mpr hh)))
      · refine Hb.sw (Or.inr (Or.inr (Or.inl ⟨c, c', d, e, hlt, ?_, ?_, hctx, hof⟩)))
        · rw [hevZ a hi]; exact hsp
        · rw [hevZ b hj]; exact hjEv
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c', ?_, ?_, hlt⟩))))
        · rw [hevZ a hi]; exact hEnd
        · rw [hevZ b hj]; exact hJoin
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, Or.inl ⟨c, c', hs, e, ?_, ?_,
          hcase⟩⟩)))))
        · rw [hevZ b hj]; exact hjEv
        · rw [hevZ a hi]; exact hiEv
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, Or.inr ⟨c, c', hs, c'', ?_, ?_⟩⟩)))))
        · rw [hevZ a hi]; exact hpreI
        · rw [hevZ b hj]; exact hpreJ
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh1, e1, a1, d1, c, h2, ?_, ?_,
          hbase, hgen, hlt, ?_, ?_, ?_⟩))))))
        · rw [hevZ a hi]; exact hiEv
        · rw [hevZ b hj]; exact hjEv
        · intro k hak hkb hkcr
          exact hncrash k hak hkb (by rw [← hevZ k (by omega)]; exact hkcr)
        · exact hctxne
        · rintro ⟨s, c0, d0, hsb, hsp⟩
          exact hnospawn ⟨s, c0, d0, hsb, by rw [← hevZ s (by omega)]; exact hsp⟩
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh1, e1, c, h2, ?_, ?_,
          hbase, hgen, hlt, ?_, ?_, ?_⟩)))))))
        · rw [hevZ a hi]; exact hiEv
        · rw [hevZ b hj]; exact hjEv
        · intro k hak hkb hkcr
          exact hncrash k hak hkb (by rw [← hevZ k (by omega)]; exact hkcr)
        · exact hctxne
        · rintro ⟨s, c0, d0, hsb, hsp⟩
          exact hnospawn ⟨s, c0, d0, hsb, by rw [← hevZ s (by omega)]; exact hsp⟩
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh1, cg, ddg, ag, shpg, cg', h2, ?_, ?_,
          hbase, hgen, hlt, ?_, ?_, ?_⟩))))))))
        · rw [hevZ a hi]; exact hiEv
        · rw [hevZ b hj]; exact hjEv
        · intro k hak hkb hkcr
          exact hncrash k hak hkb (by rw [← hevZ k (by omega)]; exact hkcr)
        · exact hctxne
        · rintro ⟨s, c0, d0, hsb, hsp⟩
          exact hnospawn ⟨s, c0, d0, hsb, by rw [← hevZ s (by omega)]; exact hsp⟩
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh1, csh, ddsh, shpsh, csh', h2, ?_, ?_,
          hbase, hgen, hlt, ?_, ?_, ?_⟩)))))))))
        · rw [hevZ a hi]; exact hiEv
        · rw [hevZ b hj]; exact hjEv
        · intro k hak hkb hkcr
          exact hncrash k hak hkb (by rw [← hevZ k (by omega)]; exact hkcr)
        · exact hctxne
        · rintro ⟨s, c0, d0, hsb, hsp⟩
          exact hnospawn ⟨s, c0, d0, hsb, by rw [← hevZ s (by omega)]; exact hsp⟩
      · obtain ⟨hh, ee, ll, hnew, hdrainEq⟩ := hdrain
        refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hh, ee, ll, ?_, ?_⟩))))))))))
        · exact ⟨by rw [← hevZ a hi]; exact hnew.1, hnew.2.1, hnew.2.2.1, hnew.2.2.2.1,
            fun w' h' e' hw1 hw2 hev hw3 hl =>
              hnew.2.2.2.2.1 w' h' e' hw1 hw2
                (by rw [← hevZ w' (show w' < y.size by omega)]; exact hev) hw3 hl,
            fun k hk1 hk2 hev =>
              hnew.2.2.2.2.2.1 k hk1 hk2
                (by rw [← hevZ k (show k < y.size by omega)]; exact hev),
            fun k hk1 hk2 hev =>
              hnew.2.2.2.2.2.2 k hk1 hk2
                (by rw [← hevZ k (show k < y.size by omega)]; exact hev)⟩
        · rw [← hevZ b hj]
          exact hdrainEq
    | @trans a b c h1 h2 ih1 ih2 =>
      refine Hb.trans (ih1 hi ?_) (ih2 ?_ hj)
      · have hbc := hWF.hbForward _ _ h2
        omega
      · have hbc := hWF.hbForward _ _ h2
        omega
  · intro hHb
    induction hHb with
    | @po a b hpo =>
      exact Hb.po ((po_append_iff_term hWF tail hi hj).mp hpo)
    | @sw a b hsw =>
      rcases hsw with ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, hjEv, hw1, hr1, ha1, hrf,
          hloc, hlt⟩ | hh | ⟨c, c', d, e, hlt, hsp, hjEv, hctx, hof⟩ |
        ⟨c, c', hEnd, hJoin, hlt⟩ | ⟨hlt, ⟨c, c', hs, e, hjEv, hiEv, hcase⟩ |
          ⟨c, c', hs, c'', hpreI, hpreJ⟩⟩ |
        ⟨hh1, e1, a1, d1, c, h2, hiEv, hjEv, hbase, hgen, hlt, hncrash, hctxne, hnospawn⟩ |
        ⟨hh1, e1, c, h2, hiEv, hjEv, hbase, hgen, hlt, hncrash, hctxne, hnospawn⟩ |
        ⟨hh1, cg, ddg, ag, shpg, cg', h2, hiEv, hjEv, hbase, hgen, hlt, hncrash, hctxne, hnospawn⟩ |
        ⟨hh1, csh, ddsh, shpsh, csh', h2, hiEv, hjEv, hbase, hgen, hlt, hncrash, hctxne, hnospawn⟩ |
        hdrain
      · refine Hb.sw (Or.inl ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, ?_, ?_, hw1, hr1, ha1, hrf,
          hloc, hlt⟩)
        · rw [← hevZ a hi]; exact hiEv
        · rw [← hevZ b hj]; exact hjEv
      · exact Hb.sw (Or.inr (Or.inl ((hhoZ hi hj).mp hh)))
      · refine Hb.sw (Or.inr (Or.inr (Or.inl ⟨c, c', d, e, hlt, ?_, ?_, hctx, hof⟩)))
        · rw [← hevZ a hi]; exact hsp
        · rw [← hevZ b hj]; exact hjEv
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c', ?_, ?_, hlt⟩))))
        · rw [← hevZ a hi]; exact hEnd
        · rw [← hevZ b hj]; exact hJoin
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, Or.inl ⟨c, c', hs, e, ?_, ?_,
          hcase⟩⟩)))))
        · rw [← hevZ b hj]; exact hjEv
        · rw [← hevZ a hi]; exact hiEv
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, Or.inr ⟨c, c', hs, c'', ?_, ?_⟩⟩)))))
        · rw [← hevZ a hi]; exact hpreI
        · rw [← hevZ b hj]; exact hpreJ
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh1, e1, a1, d1, c, h2, ?_, ?_,
          hbase, hgen, hlt, ?_, ?_, ?_⟩))))))
        · rw [← hevZ a hi]; exact hiEv
        · rw [← hevZ b hj]; exact hjEv
        · intro k hak hkb hkcr
          exact hncrash k hak hkb (by rw [hevZ k (by omega)]; exact hkcr)
        · exact hctxne
        · rintro ⟨s, c0, d0, hsb, hsp⟩
          exact hnospawn ⟨s, c0, d0, hsb, by rw [hevZ s (by omega)]; exact hsp⟩
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh1, e1, c, h2, ?_, ?_,
          hbase, hgen, hlt, ?_, ?_, ?_⟩)))))))
        · rw [← hevZ a hi]; exact hiEv
        · rw [← hevZ b hj]; exact hjEv
        · intro k hak hkb hkcr
          exact hncrash k hak hkb (by rw [hevZ k (by omega)]; exact hkcr)
        · exact hctxne
        · rintro ⟨s, c0, d0, hsb, hsp⟩
          exact hnospawn ⟨s, c0, d0, hsb, by rw [hevZ s (by omega)]; exact hsp⟩
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh1, cg, ddg, ag, shpg, cg', h2, ?_, ?_,
          hbase, hgen, hlt, ?_, ?_, ?_⟩))))))))
        · rw [← hevZ a hi]; exact hiEv
        · rw [← hevZ b hj]; exact hjEv
        · intro k hak hkb hkcr
          exact hncrash k hak hkb (by rw [hevZ k (by omega)]; exact hkcr)
        · exact hctxne
        · rintro ⟨s, c0, d0, hsb, hsp⟩
          exact hnospawn ⟨s, c0, d0, hsb, by rw [hevZ s (by omega)]; exact hsp⟩
      · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh1, csh, ddsh, shpsh, csh', h2, ?_, ?_,
          hbase, hgen, hlt, ?_, ?_, ?_⟩)))))))))
        · rw [← hevZ a hi]; exact hiEv
        · rw [← hevZ b hj]; exact hjEv
        · intro k hak hkb hkcr
          exact hncrash k hak hkb (by rw [hevZ k (by omega)]; exact hkcr)
        · exact hctxne
        · rintro ⟨s, c0, d0, hsb, hsp⟩
          exact hnospawn ⟨s, c0, d0, hsb, by rw [hevZ s (by omega)]; exact hsp⟩
      · obtain ⟨hh, ee, ll, hnew, hdrainEq⟩ := hdrain
        refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hh, ee, ll, ?_, ?_⟩))))))))))
        · exact ⟨by rw [hevZ a hi]; exact hnew.1, hnew.2.1, hnew.2.2.1, hnew.2.2.2.1,
            fun w' h' e' hw1 hw2 hev hw3 hl =>
              hnew.2.2.2.2.1 w' h' e' hw1 hw2
                (by rw [hevZ w' (show w' < y.size by omega)]; exact hev) hw3 hl,
            fun k hk1 hk2 hev =>
              hnew.2.2.2.2.2.1 k hk1 hk2
                (by rw [hevZ k (show k < y.size by omega)]; exact hev),
            fun k hk1 hk2 hev =>
              hnew.2.2.2.2.2.2 k hk1 hk2
                (by rw [hevZ k (show k < y.size by omega)]; exact hev)⟩
        · rw [hevZ b hj]
          exact hdrainEq
    | @trans a b c h1 h2 ih1 ih2 =>
      have hbc := (ofList_wellFormed_any (evs := evList y ++ tail) (dom := dom0)
        (dur := dur)).hbForward _ _ h2
      exact Hb.trans (ih1 hi (by omega)) (ih2 (by omega) hj)

/-- A crash between two prefix events agrees under appending. -/
theorem crashBetween_append_iff_gen {y : Execution} (hWF : y.WellFormed)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev)
    {a b : Nat} (ha : a < y.size) (hb : b < y.size) :
    y.CrashBetween a b ↔
      (Execution.ofList (evList y ++ tail) dom0 dur).CrashBetween a b := by
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom0 dur).event k = y.event k :=
    fun k hk => ofList_append_event_term hWF tail hk
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    have hk2 : k < y.size := by
      have hlt := hWF.hbForward a k h1
      have hlt2 := hWF.hbForward k b h2
      omega
    refine ⟨k, ?_, (hb_append_iff_gen hWF hHoffY tail ha hk2).mp h1,
      (hb_append_iff_gen hWF hHoffY tail hk2 hb).mp h2⟩
    rw [hevZ k hk2]
    exact hk
  · rintro ⟨k, hk, h1, h2⟩
    have hWFZ := ofList_wellFormed_any (evs := evList y ++ tail) (dom := dom0) (dur := dur)
    have hk2 : k < y.size := by
      have hlt := hWFZ.hbForward k b h2
      omega
    refine ⟨k, ?_, (hb_append_iff_gen hWF hHoffY tail ha hk2).mpr h1,
      (hb_append_iff_gen hWF hHoffY tail hk2 hb).mpr h2⟩
    rw [← hevZ k hk2]
    exact hk

/-- The domain of a context at a prefix index agrees under appending, when the
    appended execution starts in the same domains. -/
theorem domainAt_append_iff_gen {y : Execution} (hWF : y.WellFormed)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {dom0 : Ctx → Nat} (hdom : y.domain0 = dom0)
    {dur : Option (Nat × Nat)} (tail : List Ev)
    {c i d : Nat} (hi : i < y.size) :
    y.DomainAt c i d ↔ (Execution.ofList (evList y ++ tail) dom0 dur).DomainAt c i d := by
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom0 dur).event k = y.event k :=
    fun k hk => ofList_append_event_term hWF tail hk
  have hWFZ : (Execution.ofList (evList y ++ tail) dom0 dur).WellFormed :=
    ofList_wellFormed_any
  have hpo : ∀ {a b : Nat}, a < y.size → b < y.size →
      (y.po a b ↔ (Execution.ofList (evList y ++ tail) dom0 dur).po a b) :=
    fun ha hb => ((po_append_iff_term hWF tail ha hb).symm)
  have hcb : ∀ {a b : Nat}, a < y.size → b < y.size →
      (y.CrashBetween a b ↔
        (Execution.ofList (evList y ++ tail) dom0 dur).CrashBetween a b) :=
    fun ha hb => crashBetween_append_iff_gen hWF hHoffY tail ha hb
  have hhb : ∀ {a b : Nat}, a < y.size → b < y.size →
      (Hb y a b ↔ Hb (Execution.ofList (evList y ++ tail) dom0 dur) a b) :=
    fun ha hb => hb_append_iff_gen hWF hHoffY tail ha hb
  have hstart : y.StartDomainAt c i d ↔
      (Execution.ofList (evList y ++ tail) dom0 dur).StartDomainAt c i d := by
    constructor
    · intro hst
      rcases hst with ⟨s, c0, hs, h1, hmax⟩ | ⟨hno, hdomc⟩
      · have hs2 : s < y.size := by
          have hlt := hWF.hbForward s i h1
          omega
        refine Or.inl ⟨s, c0, ?_, (hhb hs2 hi).mp h1, ?_⟩
        · rw [hevZ s hs2]; exact hs
        · intro t c1 d' ht h1' h2'
          have ht2 : t < y.size := by
            have hlt2 := hWFZ.hbForward t i h2'
            omega
          have htY : y.event t = some (.spawn c1 c d') := by
            rw [← hevZ t ht2]; exact ht
          exact hmax t c1 d' htY ((hhb hs2 ht2).mpr h1') ((hhb ht2 hi).mpr h2')
      · refine Or.inr ⟨?_, ?_⟩
        · intro s c0 d' hs h1
          have hs2 : s < y.size := by
            have hlt := hWFZ.hbForward s i h1
            omega
          exact hno s c0 d' (by rw [← hevZ s hs2]; exact hs) ((hhb hs2 hi).mpr h1)
        · show dom0 c = d
          rw [← hdom]
          exact hdomc
    · intro hst
      rcases hst with ⟨s, c0, hs, h1, hmax⟩ | ⟨hno, hdomc⟩
      · have hs2 : s < y.size := by
          have hlt := hWFZ.hbForward s i h1
          omega
        refine Or.inl ⟨s, c0, ?_, (hhb hs2 hi).mpr h1, ?_⟩
        · rw [← hevZ s hs2]; exact hs
        · intro t c1 d' ht h1' h2'
          have ht2 : t < y.size := by
            have hlt2 := hWF.hbForward t i h2'
            omega
          have htZ : (Execution.ofList (evList y ++ tail) dom0 dur).event t =
              some (.spawn c1 c d') := by
            rw [hevZ t ht2]; exact ht
          exact hmax t c1 d' htZ ((hhb hs2 ht2).mp h1') ((hhb ht2 hi).mp h2')
      · refine Or.inr ⟨?_, ?_⟩
        · intro s c0 d' hs h1
          have hs2 : s < y.size := by
            have hlt := hWF.hbForward s i h1
            omega
          exact hno s c0 d' (by rw [hevZ s hs2]; exact hs) ((hhb hs2 hi).mp h1)
        · rw [hdom]
          exact hdomc
  constructor
  · intro hd
    rcases hd with ⟨s, hpo1, hsw, hnc, hmax⟩ | ⟨hno, hst⟩
    · have hs2 : s < y.size := by
        have hlt := hWF.hbForward s i (Hb.po hpo1)
        omega
      refine Or.inl ⟨s, (hpo hs2 hi).mp hpo1, ?_, ?_, ?_⟩
      · rw [hevZ s hs2]; exact hsw
      · exact fun hz => hnc ((hcb hs2 hi).mpr hz)
      · intro t d' h1 h2 ht
        have ht2 : t < y.size := by
          have hlt := hWFZ.hbForward t i (Hb.po h2)
          omega
        exact hmax t d' ((hpo hs2 ht2).mpr h1) ((hpo ht2 hi).mpr h2)
          (by rw [← hevZ t ht2]; exact ht)
    · refine Or.inr ⟨?_, hstart.mp hst⟩
      intro s d' h1 hsw
      have hs2 : s < y.size := by
        have hlt := hWFZ.hbForward s i (Hb.po h1)
        omega
      exact (hcb hs2 hi).mp (hno s d' ((hpo hs2 hi).mpr h1) (by rw [← hevZ s hs2]; exact hsw))
  · intro hd
    rcases hd with ⟨s, hpo1, hsw, hnc, hmax⟩ | ⟨hno, hst⟩
    · have hs2 : s < y.size := by
        have hlt := hWFZ.hbForward s i (Hb.po hpo1)
        omega
      refine Or.inl ⟨s, (hpo hs2 hi).mpr hpo1, ?_, ?_, ?_⟩
      · rw [← hevZ s hs2]; exact hsw
      · exact fun hy => hnc ((hcb hs2 hi).mp hy)
      · intro t d' h1 h2 ht
        have ht2 : t < y.size := by
          have hlt := hWF.hbForward t i (Hb.po h2)
          omega
        exact hmax t d' ((hpo hs2 ht2).mp h1) ((hpo ht2 hi).mp h2)
          (by rw [hevZ t ht2]; exact ht)
    · refine Or.inr ⟨?_, hstart.mpr hst⟩
      intro s d' h1 hsw
      have hs2 : s < y.size := by
        have hlt := hWF.hbForward s i (Hb.po h1)
        omega
      exact (hcb hs2 hi).mpr (hno s d' ((hpo hs2 hi).mp h1) (by rw [hevZ s hs2]; exact hsw))

/-- Filtering a list of indices by the events of two executions that agree on the
    listed indices gives the same event list. -/
theorem filterMap_event_eq_of_event_eq {f g : Nat → Option Ev} :
    ∀ (l : List Nat), (∀ k ∈ l, f k = g k) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have ha : f a = g a := h a List.mem_cons_self
    have hl : ∀ k ∈ l, f k = g k := fun k hk => h k (List.mem_cons_of_mem a hk)
    simp only [List.filterMap_cons, ha, ih hl]

/-- The events below a prefix index agree under appending. -/
theorem upTo_append_eq {y : Execution} (hWF : y.WellFormed)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev) {n : Nat}
    (hn : n ≤ y.size) :
    (Execution.ofList (evList y ++ tail) dom0 dur).upTo n = y.upTo n := by
  apply filterMap_event_eq_of_event_eq
  intro k hk
  exact ofList_append_event_term hWF tail (by
    have := List.mem_range.mp hk
    omega)

/-- Every fold read off the events below an index agrees under appending. -/
theorem fold_append_eq {y : Execution} (hWF : y.WellFormed)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev) {n : Nat}
    (hn : n ≤ y.size) (c : Ctx) :
    (Execution.ofList (evList y ++ tail) dom0 dur).heldList c n = y.heldList c n ∧
    (Execution.ofList (evList y ++ tail) dom0 dur).locksAt n = y.locksAt n ∧
    (Execution.ofList (evList y ++ tail) dom0 dur).ticketsAt n = y.ticketsAt n ∧
    (Execution.ofList (evList y ++ tail) dom0 dur).cellsAt n = y.cellsAt n := by
  have hup := upTo_append_eq (dom0 := dom0) (dur := dur) hWF tail hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Execution.heldList, Execution.upTo] at hup ⊢
    rw [hup]
  · simp only [Execution.locksAt, Execution.upTo] at hup ⊢
    rw [hup]
  · simp only [Execution.ticketsAt, Execution.upTo] at hup ⊢
    rw [hup]
  · have hcells : ∀ n, n ≤ y.size →
        (Execution.ofList (evList y ++ tail) dom0 dur).cellsAt n = y.cellsAt n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k ≤ y.size := by omega
        have hevk : (Execution.ofList (evList y ++ tail) dom0 dur).event k = y.event k :=
          ofList_append_event_term hWF tail (by omega)
        show (fun b => Execution.cellsStep
          ((Execution.ofList (evList y ++ tail) dom0 dur).event k)
          ((Execution.ofList (evList y ++ tail) dom0 dur).cellsAt k) b) = _
        rw [hevk, ih hk']
        rfl
    exact hcells n hn

/-- The timing-cell state at a prefix index agrees under appending. -/
theorem uarchAt_append_eq {y : Execution} (hWF : y.WellFormed)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev) {n : Nat}
    (hn : n ≤ y.size) (cell : Nat) :
    (Execution.ofList (evList y ++ tail) dom0 dur).uarchAt n cell = y.uarchAt n cell := by
  refine uarchAt_eq_of_event_eq (fun k hk => ?_) n hn cell
  exact ofList_append_event_term hWF tail hk

/-- Context `c` is in domain `0` at every index of a list execution whose events
    contain no domain switch of `c` and whose spawns of `c` name domain `0`. -/
theorem domainAt_ofList_spawn0 {L : List Ev} {dom0 : Ctx → Nat}
    {dur : Option (Nat × Nat)} {c : Nat} (hdomc0 : dom0 c = 0)
    (hno : ∀ e ∈ L, (∀ d', e ≠ .switchDomain c d') ∧
      (∀ c0 d', e = .spawn c0 c d' → d' = 0)) (i : Nat) :
    (Execution.ofList L dom0 dur).DomainAt c i 0 := by
  have hWFZ : (Execution.ofList L dom0 dur).WellFormed := ofList_wellFormed_any
  have hmem : ∀ {s : Nat} {e : Ev},
      (Execution.ofList L dom0 dur).event s = some e → e ∈ L := by
    intro s e h
    rw [ofList_event] at h
    exact List.mem_of_getElem? h
  refine Or.inr ⟨?_, ?_⟩
  · intro s d' _ hsw
    exact ((hno _ (hmem hsw)).1 d' rfl).elim
  · by_cases hex : ∃ s c0, (Execution.ofList L dom0 dur).event s =
        some (.spawn c0 c 0) ∧ Hb (Execution.ofList L dom0 dur) s i
    · classical
      obtain ⟨s0, c00, hs0, hHb0⟩ := hex
      have hs0le : s0 ≤ i := by
        have hlt := hWFZ.hbForward s0 i hHb0
        omega
      set sstar := Nat.findGreatest (fun s =>
        ∃ c0, (Execution.ofList L dom0 dur).event s = some (.spawn c0 c 0) ∧
        Hb (Execution.ofList L dom0 dur) s i) i with hsdef
      obtain ⟨c0s, hss, hHbs⟩ := Nat.findGreatest_spec (P := fun s =>
        ∃ c0, (Execution.ofList L dom0 dur).event s = some (.spawn c0 c 0) ∧
        Hb (Execution.ofList L dom0 dur) s i) hs0le ⟨c00, hs0, hHb0⟩
      refine Or.inl ⟨sstar, c0s, hss, hHbs, ?_⟩
      intro t c1 d' ht h1 h2'
      have hd' : d' = 0 := (hno _ (hmem ht)).2 c1 d' rfl
      subst hd'
      have ht_le : t ≤ i := by
        have hlt := hWFZ.hbForward t i h2'
        omega
      have hle : t ≤ sstar := Nat.le_findGreatest (P := fun s =>
        ∃ c0, (Execution.ofList L dom0 dur).event s = some (.spawn c0 c 0) ∧
        Hb (Execution.ofList L dom0 dur) s i) ht_le ⟨c1, ht, h2'⟩
      have hlt := hWFZ.hbForward sstar t h1
      omega
    · refine Or.inr ⟨?_, ?_⟩
      · intro s c0 d' hs h1
        have hd' : d' = 0 := (hno _ (hmem hs)).2 c0 d' rfl
        subst hd'
        exact hex ⟨s, c0, hs, h1⟩
      · show dom0 c = 0
        exact hdomc0

/-- An emitting step produces no crash event. -/
theorem emits_ne_crash {x : Execution} {hw : Hw} {durF : Instr → Nat} {c i : Nat}
    {t : TCtl} {ins : Instr} {e : Ev} {t' : TCtl}
    (hs : Emits x hw durF c i t ins e t') : e ≠ .crash := by
  cases hs <;> intro h <;> cases h


end Gabbro.Core.Goal.M1.Spawn5
