module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidMarkLock
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidTraj
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidLock
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidCells
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidLock
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidCells
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The wrap-convergence clauses of `PBigRunOkResid` over reachable runs:
  after a wrap, the destination cell is freed three instructions later
  (the crypto segment frees its three cells in order), unless a crash
  intervenes first; any later step that needs the destination live
  therefore stands after an allocation covering it, which zeroes it
  because there is no durable region.
-/

/-- Wrap convergence over a reachable run: a live destination cell at a
    later step was recreated by an allocation covering it after the wrap
    (which zeroes it, there being no durable region), because the wrap
    segment frees the destination cell three instructions later unless a
    crash intervenes, and a crash frees it too. -/
theorem pBig_wrap_converges {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u) :
    ∀ (i j : Nat) (c0 : Ctx) (key0 : Cap) (dest0 : Loc), i < j →
      (emitted CEv.emit es)[i]? = some (.wrap c0 key0 dest0) →
      (∃ (t2 : Nat) (u2 : CSys) (e2 : Option CEv) (u2m : CSys) (stj : Step),
        ReachesBy (M.step p_big h) u0 (es.take t2) u2 ∧ PBigInvR u2 ∧
        es[t2]? = some e2 ∧ M.step p_big h u2 e2 u2m ∧
        (CEv.emit e2)[0]? = some stj ∧
        ((∃ c1 via1 ev1 a1 d1, stj = .access c1 via1 ev1 a1 d1) ∨
          (∃ c1 a1 b1 d1, stj = .ctEq c1 a1 b1 d1) ∨
          (∃ c1 via1, stj = .persist c1 via1)) ∧
        j = (emitted CEv.emit (es.take t2)).length ∧
        u0.ref.after ((emitted CEv.emit es).take j) = u2.ref ∧
        (∃ cell, u2.ref.cells dest0 = some cell ∧ cell.state = .live)) →
      (∀ (u_b : CSys) (e_b : Option CEv) (u_bm : CSys), PBigInvR u_b →
        M.step p_big h u_b e_b u_bm →
        (∃ st, (CEv.emit e_b)[0]? = some st ∧
          ((∃ c1 via1 ev1 a1 d1, st = .access c1 via1 ev1 a1 d1) ∨
            (∃ c1 a1 b1 d1, st = .ctEq c1 a1 b1 d1) ∨
            (∃ c1 via1, st = .persist c1 via1))) →
        pBigBase + 35 ≤ (u_b.ctl 0).pc) →
      ∃ k r, i < k ∧ k < j ∧ (emitted CEv.emit es)[k]? = some r ∧
        r.writeConverges (u0.ref.after ((emitted CEv.emit es).take k)) dest0 := by
  intro i j c0 key0 dest0 hij hi hj hpcj
  obtain ⟨t2, u2, e2, u2m, stj, hr2, hu2, he2, hstep2, hoff2, hkindj, hj_eq, hstate2,
    cellj, hcellj, hlivej⟩ := hj
  have hilen : i < (emitted CEv.emit es).length :=
    (List.getElem?_eq_some_iff.mp hi).1
  have hdcell : ∃ dcell, (u0.ref.after ((emitted CEv.emit es).take i)).cells dest0 =
      some dcell ∧ dcell.state = .live := by
    have hfX := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr hi
    rcases hfX with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfX
    · cases h1
    · cases h1
    · obtain ⟨-, -, -, ⟨dcell, hcellD, -, -, hliveD, -⟩, -, -⟩ := pBig_wrap_formX hfX
      exact ⟨dcell, hcellD, hliveD⟩
  obtain ⟨dcell, hcellD, hliveD⟩ := hdcell
  obtain ⟨t1, u1, u1m, e1, off1, he1, hr1, hu1, hstep1, hoff1, hlen1, hlen2, hkoff1, htail1⟩ :=
    pBig_step_eventR hM hc hf hpw hu0 hr hi
  have hoff01 : off1 = 0 := by
    have hoff3 : off1 < 3 := by
      have h2 := List.getElem?_eq_some_iff.mp hoff1
      obtain ⟨hlt, -⟩ := h2
      have hb := pBig_emit_length_le_three e1
      omega
    interval_cases off1
    · rfl
    · cases e1 with
      | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff1
      | some ev =>
        cases ev with
        | act c r _ d cell w rd =>
          cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff1
        | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
            reduceCtorEq] at hoff1
        | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
        | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
        | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
    · cases e1 with
      | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff1
      | some ev =>
        cases ev with
        | act c r _ d cell w rd =>
          cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff1
        | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
            reduceCtorEq] at hoff1
        | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
        | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
        | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
  subst hoff01
  have hstate1 : u0.ref.after ((emitted CEv.emit es).take i) = u1.ref := by
    have hsplit : emitted CEv.emit es =
        emitted CEv.emit (es.take t1) ++ emitted CEv.emit (es.drop t1) := by
      nth_rewrite 1 [← List.take_append_drop t1 es]
      simp only [emitted, List.flatMap_append]
    have hi_eq : i = (emitted CEv.emit (es.take t1)).length := by omega
    rw [hsplit, hi_eq, List.take_left]
    exact (pBig_ref_after_emitted hr1).symm
  have hpc15dest : (u1.ctl 0).pc = pBigBase + 15 ∧ ((u1.ctl 0).cap 3).loc = dest0 := by
    cases hstep1 with
    | act hfin hout hstarted hended hinstr hexec =>
      have hc0 := pBig_ctx_eq_zero hu1.inv hstarted
      subst hc0
      cases hexec with
      | wrap key1 dest1 =>
        have hwrap1 : ∀ key dest, Instr.wrap key1 dest1 = .wrap key dest →
            (u1.ctl 0).pc = pBigBase + 15 ∧ key = 1 ∧ dest = 3 := by
          by_cases hpc93 : (u1.ctl 0).pc ≤ pBigBase + 93
          · exact (pBig_class_extra_low hM hinstr
              ⟨hu1.inv.pcRange.1, hu1.inv.pcRange.2.1⟩ hpc93).2.2.2.2.1
          · exact (pBig_class_extra_high hM hinstr
              ⟨hu1.inv.pcRange.1, hu1.inv.pcRange.2.1⟩ (by omega)).2.2.2.2.1
        obtain ⟨hpc15, -, rfl⟩ := hwrap1 key1 dest1 rfl
        refine ⟨hpc15, ?_⟩
        simp only [CEv.emit, Option.toList_some, List.getElem?_cons_zero,
          Option.some.injEq] at hoff1
        injection hoff1 with hdest
        rw [← hdest, congrFun (atJoin_fields).2.2.2.2.1 3]
      | _ =>
        simp only [CEv.emit, Option.toList_some, List.getElem?_cons_zero,
          Option.some.injEq] at hoff1
        cases hoff1
    | env houtStep =>
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff1
      subst hoff1
      simp only [OutsideStep] at houtStep
    | spec hfin hout hstarted hended hpcEq hwin htrans =>
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff1
      cases hoff1
    | noise htouches =>
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff1
      cases hoff1
    | glitch hfin hcpu hout hstarted hended =>
      rw [hc] at hcpu
      cases hcpu
  obtain ⟨hpc15, hdest1⟩ := hpc15dest
  have ht2le : t2 ≤ es.length := (List.getElem?_eq_some_iff.mp he2).1.le
  have ht1t2 : t1 < t2 := by
    by_contra hle
    push_neg at hle
    have hmono := emitted_take_length_mono (es := es) hle
    omega
  have htake2 : es.take t2 = es.take t1 ++ (es.drop t1).take (t2 - t1) := by
    have h1 : ((es.drop t1).take (t2 - t1)) = (es.take t2).drop t1 := by
      rw [List.drop_take]
    rw [h1]
    nth_rewrite 1 [← List.take_append_drop t1 (es.take t2)]
    congr 1
    rw [List.take_take]
    simp only [show min t1 t2 = t1 by omega]
  have htail1' : ReachesBy (M.step p_big h) u1m
      (((es.drop (t1 + 1)).take (t2 - (t1 + 1))) ++
        ((es.drop (t1 + 1)).drop (t2 - (t1 + 1)))) u := by
    rw [List.take_append_drop]
    exact htail1
  obtain ⟨um2, hm2a, hm2b⟩ := reachesBy_append_invR htail1'
  have hsub : ReachesBy (M.step p_big h) u1 (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1))) um2 :=
    ReachesBy.cons e1 hstep1 hm2a
  have hum2Inv : PBigInvR um2 := pBigInvR_reaches hM hc hf hpw hu1 hsub
  have hpcUm2 : pBigBase + 35 ≤ (um2.ctl 0).pc := by
    have hee2 : ((es.drop (t1 + 1)).drop (t2 - (t1 + 1)))[0]? = some e2 := by
      rw [List.getElem?_drop, List.getElem?_drop]
      have hidx : t1 + 1 + (t2 - (t1 + 1) + 0) = t2 := by omega
      rw [hidx]
      exact he2
    obtain ⟨ub, um, e, he, h1, hstep, -⟩ :=
      reachesBy_split hm2b (t := 0) (List.getElem?_eq_some_iff.mp hee2).1
    have hee : e = e2 := by
      rw [hee2] at he
      injection he with he
      exact he.symm
    subst hee
    have hub : ub = um2 := by cases h1; rfl
    rw [hub] at hstep
    exact hpcj um2 e um hum2Inv hstep ⟨stj, hoff2, hkindj⟩
  have hsegState : (u0.ref.after ((emitted CEv.emit es).take (i + 1))).cells dest0 =
      some dcell ∧ dcell.state = .live := by
    have htake : (emitted CEv.emit es).take (i + 1) =
        (emitted CEv.emit es).take i ++ [.wrap c0 key0 dest0] := by
      rw [List.take_succ, hi]
      simp only [Option.toList_some]
    rw [htake, pBig_after_append, hstate1]
    rw [hstate1] at hcellD
    exact ⟨hcellD, hliveD⟩
  obtain ⟨hsegCells, hsegLive⟩ := hsegState
  have hseg : (u0.ref.after ((emitted CEv.emit es).take (i + 1))).after
        (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))) =
      u0.ref.after ((emitted CEv.emit es).take j) := by
    have htake : (emitted CEv.emit es).take (i + 1) ++
        (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))) =
        (emitted CEv.emit es).take j := by
      have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))) =
          ((emitted CEv.emit es).take j).drop (i + 1) := by
        rw [List.drop_take]
      rw [h1]
      have h2 : (emitted CEv.emit es).take (i + 1) =
          ((emitted CEv.emit es).take j).take (i + 1) := by
        rw [List.take_take]
        simp only [show min (i + 1) j = i + 1 by omega]
      rw [h2]
      exact List.take_append_drop (i + 1) ((emitted CEv.emit es).take j)
    rw [← htake, pBig_after_append]
  have hsizeSeg : ∀ t, t < (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))).length →
      ∀ c base size label kind pu d lay ex shp,
        (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
          some (.alloc c base size label kind pu d lay ex shp) → 0 < size := by
    intro t ht c base size label kind pu d lay ex shp ht'
    have htlt : i + 1 + t < j := by
      simp only [List.length_take, List.length_drop] at ht
      omega
    have htfull : (emitted CEv.emit es)[i + 1 + t]? =
        some (.alloc c base size label kind pu d lay ex shp) := by
      have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
          ((emitted CEv.emit es).drop (i + 1))[t]? :=
        getElem?_take_of_ltR (by
          simp only [List.length_take, List.length_drop] at ht ⊢
          omega)
      rw [h1] at ht'
      have h2 : ((emitted CEv.emit es).drop (i + 1))[t]? =
          (emitted CEv.emit es)[i + 1 + t]? := by
        rw [List.getElem?_drop]
      rwa [h2] at ht'
    have hfXt := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr htfull
    rcases hfXt with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfXt
    · cases h1
    · cases h1
    · rcases hfXt.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
        ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
        ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
        ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, hsize', -⟩ |
        ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
        ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
        ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
        ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
        ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest', dcell', dcap', heq, -⟩ |
        ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
        ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m'', ch', heq, -⟩ | ⟨m''', heq, -⟩ |
        ⟨mS3, heq, -⟩ | heq <;>
        cases heq
      exact hsize'.1
  have htrich := cells_history (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))
    (u0.ref.after ((emitted CEv.emit es).take (i + 1))) dest0 cellj hsizeSeg (by
      rw [hseg, hstate2]
      exact hcellj) hlivej
  have htraj := pBig_wrap_trajectory hM hc hf hpw hu1 (Or.inl hpc15) (hcap3 := rfl) hsub
  have htake2' : es.take t2 = es.take t1 ++ (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1))) := by
    have h3 : (es.drop t1).take (t2 - t1) =
        e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1)) := by
      have h4 : t2 - t1 = (t2 - (t1 + 1)) + 1 := by omega
      rw [h4, List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp he1).1,
        List.take_succ_cons, (List.getElem?_eq_some_iff.mp he1).2]
    rw [htake2, h3]
  have hsplitSub : emitted CEv.emit es =
      emitted CEv.emit (es.take t1) ++
        (emitted CEv.emit (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1))) ++
          emitted CEv.emit (es.drop t2)) := by
    have h1 : es = es.take t1 ++ (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1))) ++
        (es.drop t2) := by
      calc es = es.take t2 ++ es.drop t2 := (List.take_append_drop t2 es).symm
        _ = (es.take t1 ++ (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1)))) ++ es.drop t2 := by
            rw [htake2']
    rw [h1]
    simp only [emitted, List.flatMap_append, List.append_assoc]
  have hlenSub : (emitted CEv.emit (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1)))).length =
      j - i := by
    have h2 : (emitted CEv.emit (es.take t2)).length =
        (emitted CEv.emit (es.take t1)).length +
        (emitted CEv.emit (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1)))).length := by
      rw [htake2']
      simp only [emitted, List.flatMap_append, List.length_append]
    omega
  have hsegStep : ∀ (kc : Nat) (st : Step), (emitted CEv.emit es)[kc]? = some st →
      i < kc → kc < j →
      (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[kc - (i + 1)]? = some st := by
    intro kc st hkc hgt hlt
    have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[kc - (i + 1)]? =
        ((emitted CEv.emit es).drop (i + 1))[kc - (i + 1)]? :=
      getElem?_take_of_ltR (by
        have hmono2 : (emitted CEv.emit (es.take t2)).length ≤
            (emitted CEv.emit es).length := by
          have hmono := emitted_take_length_mono (es := es) ht2le
          rwa [List.take_of_length_le (Nat.le_refl _)] at hmono
        simp only [List.length_take, List.length_drop]
        omega)
    rw [h1, List.getElem?_drop]
    have hidx : i + 1 + (kc - (i + 1)) = kc := by omega
    rw [hidx]
    exact hkc
  rcases htrich with ⟨t, htlen, c, base, size, label, kind, pu, d, lay, ex, shp, htstep,
    hcov1, hcov2⟩ | ⟨cell0, hcell0, hgen0, hlive0, hfree0, hquar0, hrev0, hcrash0⟩
  · refine ⟨i + 1 + t, .alloc c base size label kind pu d lay ex shp, by omega, by omega, ?_, ?_⟩
    · have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
          ((emitted CEv.emit es).drop (i + 1))[t]? :=
        getElem?_take_of_ltR (by
          simp only [List.length_take, List.length_drop] at htlen ⊢
          omega)
      rw [h1] at htstep
      have h2 : ((emitted CEv.emit es).drop (i + 1))[t]? =
          (emitted CEv.emit es)[i + 1 + t]? := by
        rw [List.getElem?_drop]
      rwa [h2] at htstep
    · refine ⟨?_, hcov1, hcov2⟩
      have hkstep : (emitted CEv.emit es)[i + 1 + t]? =
          some (.alloc c base size label kind pu d lay ex shp) := by
        have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
            ((emitted CEv.emit es).drop (i + 1))[t]? :=
          getElem?_take_of_ltR (by
            simp only [List.length_take, List.length_drop] at htlen ⊢
            omega)
        rw [h1] at htstep
        have h2 : ((emitted CEv.emit es).drop (i + 1))[t]? =
            (emitted CEv.emit es)[i + 1 + t]? := by
          rw [List.getElem?_drop]
        rwa [h2] at htstep
      obtain ⟨t', u_b, u_m, e', off', he', hr', hu_b, hstep', hoff', hlen1', hlen2', hkoff', -⟩ :=
        pBig_step_eventR hM hc hf hpw hu0 hr hkstep
      have hoff0' : off' = 0 := by
        have hoff3 : off' < 3 := by
          have h2 := List.getElem?_eq_some_iff.mp hoff'
          obtain ⟨hlt, -⟩ := h2
          have hb := pBig_emit_length_le_three e'
          omega
        interval_cases off'
        · rfl
        · cases e' with
          | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff'
          | some ev =>
            cases ev with
            | act c r _ d cell w rd =>
              cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
                List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff'
            | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
                reduceCtorEq] at hoff'
            | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff'
            | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff'
            | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff'
        · cases e' with
          | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff'
          | some ev =>
            cases ev with
            | act c r _ d cell w rd =>
              cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
                List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff'
            | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
                reduceCtorEq] at hoff'
            | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff'
            | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff'
            | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff'
      subst hoff0'
      have hstatek : u0.ref.after ((emitted CEv.emit es).take (i + 1 + t)) = u_b.ref := by
        have hsplit : emitted CEv.emit es =
            emitted CEv.emit (es.take t') ++ emitted CEv.emit (es.drop t') := by
          nth_rewrite 1 [← List.take_append_drop t' es]
          simp only [emitted, List.flatMap_append]
        have hk_eq : i + 1 + t = (emitted CEv.emit (es.take t')).length := by omega
        rw [hsplit, hk_eq, List.take_left]
        exact (pBig_ref_after_emitted hr').symm
      have hdurk : (u0.ref.after ((emitted CEv.emit es).take (i + 1 + t))).durRegion = none := by
        rw [hstatek]
        exact hu_b.inv.durRegion
      show (u0.ref.after ((emitted CEv.emit es).take (i + 1 + t))).keeps c base size label kind ex =
        false
      simp only [State.keeps, hdurk]
  · exfalso
    rcases htraj with ⟨es1, es2, hsubeq⟩ | ⟨es1, es2, cap, d, shp, vis, dd, cell, w, rd,
        hsubeq, hloc, -⟩ | hpc18le
    · set kc := (emitted CEv.emit (es.take t1)).length + (emitted CEv.emit es1).length with hkcdef
      have hkstep : (emitted CEv.emit es)[kc]? = some .crash := by
        rw [hsplitSub]
        have h2 : emitted CEv.emit (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1))) =
            emitted CEv.emit es1 ++ [Step.crash] ++ emitted CEv.emit es2 := by
          rw [hsubeq]
          simp only [emitted, List.flatMap_append, List.flatMap_cons, CEv.emit]
        rw [h2, List.getElem?_append_right (by simp only [hkcdef]; omega)]
        simp only [hkcdef, Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_refl _),
          Nat.add_sub_cancel_left, List.getElem?_cons_zero]
      have hkcgt : i < kc := by
        by_contra hle
        push_neg at hle
        have hkeq : kc = i := by
          have h1 : i = (emitted CEv.emit (es.take t1)).length := by omega
          simp only [hkcdef]
          omega
        subst hkeq
        rw [hi] at hkstep
        cases hkstep
      have hkclt : kc < j := by
        have h1 : (emitted CEv.emit (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1)))).length =
            (emitted CEv.emit es1).length + 1 + (emitted CEv.emit es2).length := by
          rw [hsubeq]
          simp only [emitted, List.flatMap_append, List.flatMap_cons, CEv.emit,
            List.length_append, List.length_cons, List.length_nil]
        omega
      exact hcrash0 (kc - (i + 1)) (by
        simp only [List.length_take, List.length_drop]
        omega) (hsegStep kc .crash hkstep hkcgt hkclt)
    · set kc := (emitted CEv.emit (es.take t1)).length + (emitted CEv.emit es1).length with hkcdef
      have hkstep : (emitted CEv.emit es)[kc]? = some (.free 0 cap d shp) := by
        rw [hsplitSub]
        have h2 : emitted CEv.emit (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1))) =
            emitted CEv.emit es1 ++
              CEv.emit (some (.act 0 (some (.free 0 cap d shp)) vis dd cell w rd)) ++
              emitted CEv.emit es2 := by
          rw [hsubeq]
          simp only [emitted, List.flatMap_append, List.flatMap_cons]
        rw [h2, List.getElem?_append_right (by simp only [hkcdef]; omega)]
        simp only [hkcdef, Nat.add_sub_cancel_left,
          List.getElem?_append_right (Nat.le_refl _), Nat.add_sub_cancel_left, CEv.emit,
          Option.toList_some, List.getElem?_cons_zero]
      have hkcgt : i < kc := by
        by_contra hle
        push_neg at hle
        have hkeq : kc = i := by
          have h1 : i = (emitted CEv.emit (es.take t1)).length := by omega
          simp only [hkcdef]
          omega
        subst hkeq
        rw [hi] at hkstep
        cases hkstep
      have hkclt : kc < j := by
        have h1 : (emitted CEv.emit (e1 :: (es.drop (t1 + 1)).take (t2 - (t1 + 1)))).length =
            (emitted CEv.emit es1).length + 3 + (emitted CEv.emit es2).length := by
          rw [hsubeq]
          simp only [emitted, List.flatMap_append, List.flatMap_cons, CEv.emit,
            Option.toList_some, List.length_append, List.length_cons, List.length_nil]
        omega
      have hloc2 : cap.loc = dest0 := hloc.trans hdest1
      have hsegEq := hsegStep kc (.free 0 cap d shp) hkstep hkcgt hkclt
      rcases hfree0 (kc - (i + 1)) (by
        simp only [List.length_take, List.length_drop]
        omega) 0 cap d shp hsegEq with h | h
      · exact h hsegEq
      · exact h hloc2
    · omega

end Gabbro.Core.Goal.M1
