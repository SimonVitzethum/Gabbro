module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.Resid.ResidWrap
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.PcPersist
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The three wrap-convergence clauses of `PBigRunOkResid` over reachable
  runs: the access, comparison and persist steps that read the wrapped
  destination stand at program counters of at least `pBigBase + 35`, past
  the free of the destination cell in the crypto segment, so the generic
  convergence lemma applies to each.
-/

/-- An access, comparison or persist step of `p_big` stands at a program
    counter of at least `pBigBase + 35`. -/
theorem pBig_pc35_of_step {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    {u_b : CSys} (hu_b : PBigInvR u_b) {e_b : Option CEv} {u_bm : CSys}
    (hstep : M.step p_big h u_b e_b u_bm)
    (hkind : ∃ st, (CEv.emit e_b)[0]? = some st ∧
      ((∃ c1 via1 ev1 a1 d1, st = .access c1 via1 ev1 a1 d1) ∨
        (∃ c1 a1 b1 d1, st = .ctEq c1 a1 b1 d1) ∨
        (∃ c1 via1, st = .persist c1 via1))) :
    pBigBase + 35 ≤ (u_b.ctl 0).pc := by
  obtain ⟨st, hoff, hkind⟩ := hkind
  have houtF : ∀ c, (Decl.ofText p_big).outside c = false := pBig_declAt.1
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero hu_b.inv hstarted
    subst hc0
    rename_i iS rS lS
    have hcls : (∀ k off v o ty w a, iS = .store k off v o ty w a →
      ((u_b.ctl 0).pc = pBigBase + 117 ∧ k = 4) ∨
      (((u_b.ctl 0).pc = pBigBase + 35 ∨ (u_b.ctl 0).pc = pBigBase + 44 ∨ (u_b.ctl 0).pc = pBigBase + 58 ∨
        (u_b.ctl 0).pc = pBigBase + 66 ∨ (u_b.ctl 0).pc = pBigBase + 75 ∨ (u_b.ctl 0).pc = pBigBase + 84 ∨
        (u_b.ctl 0).pc = pBigBase + 92 ∨ (u_b.ctl 0).pc = pBigBase + 116) ∧ k = 1)) ∧
    (∀ r k off o ty w, iS = .load r k off o ty w → (u_b.ctl 0).pc = pBigBase + 36 ∧ k = 1) ∧
    (∀ r k off v o ty w, iS = .swap r k off v o ty w → (u_b.ctl 0).pc = pBigBase + 45 ∧ k = 1) ∧
    (∀ r key data pu, iS = .mac r key data pu → (u_b.ctl 0).pc = pBigBase + 132 ∧ key = 1) ∧
    (∀ key dest, iS = .wrap key dest → (u_b.ctl 0).pc = pBigBase + 15 ∧ key = 1 ∧ dest = 3) ∧
    (∀ r a b, iS = .ctEq r a b → (u_b.ctl 0).pc = pBigBase + 118 ∧ a = 1 ∧ b = 4) ∧
    (∀ l, iS = .unlock l → (u_b.ctl 0).pc = pBigBase + 136 ∧ l = 0) ∧
    (∀ q, iS = .ask q → (u_b.ctl 0).pc = pBigBase + 143 ∧ q = 0) ∧
    (∀ p, iS = .require p → (u_b.ctl 0).pc = pBigBase + 138 ∧ p = 0) ∧
    (∀ d, iS = .switchDomain d →
      ((u_b.ctl 0).pc = pBigBase + 141 ∧ d = 1) ∨ ((u_b.ctl 0).pc = pBigBase + 142 ∧ d = 0)) ∧
    (∀ k, iS = .free k →
      (((u_b.ctl 0).pc = pBigBase + 16 ∨ (u_b.ctl 0).pc = pBigBase + 21 ∨ (u_b.ctl 0).pc = pBigBase + 26 ∨
        (u_b.ctl 0).pc = pBigBase + 37 ∨ (u_b.ctl 0).pc = pBigBase + 46 ∨ (u_b.ctl 0).pc = pBigBase + 51 ∨
        (u_b.ctl 0).pc = pBigBase + 68 ∨ (u_b.ctl 0).pc = pBigBase + 77 ∨ (u_b.ctl 0).pc = pBigBase + 119 ∨
        (u_b.ctl 0).pc = pBigBase + 122 ∨ (u_b.ctl 0).pc = pBigBase + 133) ∧ k = 1) ∨
      ((u_b.ctl 0).pc = pBigBase + 17 ∧ k = 2) ∨ ((u_b.ctl 0).pc = pBigBase + 18 ∧ k = 3) ∨
      ((u_b.ctl 0).pc = pBigBase + 20 ∧ k = 2) ∨ ((u_b.ctl 0).pc = pBigBase + 120 ∧ k = 4)) := by
      by_cases hpc93 : (u_b.ctl 0).pc ≤ pBigBase + 93
      · obtain ⟨hstore, hload, hswap, hmac, hwrap, hct, hunlock, hask, hreq, hswitch, hfree⟩ :=
          pBig_class_extra_low hM hinstr ⟨hu_b.inv.pcRange.1, hu_b.inv.pcRange.2.1⟩ hpc93
        exact ⟨hstore, hload, hswap, hmac, hwrap, hct, hunlock, hask, hreq, hswitch, hfree⟩
      · obtain ⟨hstore, hload, hswap, hmac, hwrap, hct, hunlock, hask, hreq, hswitch, hfree⟩ :=
          pBig_class_extra_high hM hinstr ⟨hu_b.inv.pcRange.1, hu_b.inv.pcRange.2.1⟩ (by omega)
        exact ⟨hstore, hload, hswap, hmac, hwrap, hct, hunlock, hask, hreq, hswitch, hfree⟩
    obtain ⟨hstore, hload, hswap, -, -, hct, -⟩ := hcls
    cases hexec with
    | load r0 k0 off0 o0 ty0 w0 =>
      have h1 := (hload r0 k0 off0 o0 ty0 w0 rfl).1
      omega
    | store k0 off0 v0 o0 ty0 w0 a0 =>
      rcases hstore k0 off0 v0 o0 ty0 w0 a0 rfl with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    | swap r0 k0 off0 v0 o0 ty0 w0 =>
      have h1 := (hswap r0 k0 off0 v0 o0 ty0 w0 rfl).1
      omega
    | ctEq r0 a0 b0 =>
      have h1 := (hct r0 a0 b0 rfl).1
      omega
    | persist k0 =>
      have h1 := (pBig_persist_class hM hinstr).1
      omega
    | _ =>
      simp only [CEv.emit, Option.toList_some, List.getElem?_cons_zero,
        Option.some.injEq] at hoff
      rcases hkind with ⟨c1, via1, ev1, a1, d1, rfl⟩ | ⟨c1, a1, b1, d1, rfl⟩ |
        ⟨c1, via1, rfl⟩ <;>
        cases hoff
  | env houtStep =>
    simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff
    rcases hkind with ⟨c1, via1, ev1, a1, d1, rfl⟩ | ⟨c1, a1, b1, d1, rfl⟩ |
      ⟨c1, via1, rfl⟩ <;>
      subst hoff <;>
      simp only [OutsideStep, CodeModel.decl, houtF, Bool.false_eq_true, false_and] at houtStep
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff
    rcases hkind with ⟨c1, via1, ev1, a1, d1, rfl⟩ | ⟨c1, a1, b1, d1, rfl⟩ |
      ⟨c1, via1, rfl⟩ <;>
      cases hoff
  | noise htouches =>
    simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff
    rcases hkind with ⟨c1, via1, ev1, a1, d1, rfl⟩ | ⟨c1, a1, b1, d1, rfl⟩ |
      ⟨c1, via1, rfl⟩ <;>
      cases hoff
  | glitch hfin hcpu hout hstarted hended =>
    simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff
    rcases hkind with ⟨c1, via1, ev1, a1, d1, rfl⟩ | ⟨c1, a1, b1, d1, rfl⟩ |
      ⟨c1, via1, rfl⟩ <;>
      cases hoff

/-- The wrap-to-access clause of `PBigRunOkResid` over a reachable run. -/
theorem pBig_wrap_access_resid {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u) :
    ∀ (i j : Nat) (c0 : Ctx) (key0 : Cap) (dest0 : Loc) (c1 : Ctx) (via0 : Cap)
      (ev : Event) (auth0 : Option Msg) (dur0 : Nat), i < j →
      (emitted CEv.emit es)[i]? = some (.wrap c0 key0 dest0) →
      (emitted CEv.emit es)[j]? = some (.access c1 via0 ev auth0 dur0) →
      ev.loc = dest0 → ev.kind ≠ .write →
      ∃ k r, i < k ∧ k < j ∧ (emitted CEv.emit es)[k]? = some r ∧
        r.writeConverges (u0.ref.after ((emitted CEv.emit es).take k)) dest0 := by
  intro i j c0 key0 dest0 c1 via0 ev auth0 dur0 hij hiwrap hjacc hlocEv _
  apply pBig_wrap_converges hM hc hf hpw hu0 hr i j c0 key0 dest0 hij hiwrap
  · obtain ⟨t2, u2, u2m, e2, off2, he2, hr2, hu2, hstep2, hoff2, hlen21, hlen22, hkoff2, -⟩ :=
      pBig_step_eventR hM hc hf hpw hu0 hr hjacc
    have hoff02 : off2 = 0 := by
      have hoff3 : off2 < 3 := by
        have h2 := List.getElem?_eq_some_iff.mp hoff2
        obtain ⟨hlt, -⟩ := h2
        have hb := pBig_emit_length_le_three e2
        omega
      interval_cases off2
      · rfl
      · cases e2 with
        | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff2
        | some ev =>
          cases ev with
          | act c r _ d cell w rd =>
            cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
              List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
              List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff2
          | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
              reduceCtorEq] at hoff2
          | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
      · cases e2 with
        | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff2
        | some ev =>
          cases ev with
          | act c r _ d cell w rd =>
            cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
              List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
              List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff2
          | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
              reduceCtorEq] at hoff2
          | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
    subst hoff02
    have hstate2 : u0.ref.after ((emitted CEv.emit es).take j) = u2.ref := by
      have hsplit : emitted CEv.emit es =
          emitted CEv.emit (es.take t2) ++ emitted CEv.emit (es.drop t2) := by
        nth_rewrite 1 [← List.take_append_drop t2 es]
        simp only [emitted, List.flatMap_append]
      have hj_eq : j = (emitted CEv.emit (es.take t2)).length := by omega
      rw [hsplit, hj_eq, List.take_left]
      exact (pBig_ref_after_emitted hr2).symm
    have hfX := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr hjacc
    have hlive : ∃ cell, u2.ref.cells dest0 = some cell ∧ cell.state = .live := by
      rcases hfX with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfX
      · cases h1
      · cases h1
      · obtain ⟨-, -, hUs, ⟨cell, hcell, -, -, -, -, -, hloc, -, -, -, -, -, -⟩, -, -⟩ :=
          pBig_access_formX (pBigFormXR_to_formX hfX (by intro c' d' hcon; cases hcon))
        obtain ⟨-, cell2, hcell2, hlive2, -⟩ := hUs
        have hcc : cell2 = cell := Option.some.inj (hcell2.symm.trans hcell)
        subst hcc
        have hvia : via0.loc = dest0 := hloc.symm.trans hlocEv
        refine ⟨cell2, ?_, hlive2⟩
        rw [← hvia, ← hstate2]
        exact hcell2
    exact ⟨t2, u2, e2, u2m, .access c1 via0 ev auth0 dur0, hr2, hu2, he2, hstep2, hoff2,
      Or.inl ⟨c1, via0, ev, auth0, dur0, rfl⟩, by omega, hstate2, hlive⟩
  · exact fun u_b e_b u_bm hu_b hstep hkind => pBig_pc35_of_step hM hu_b hstep hkind

/-- The wrap-to-comparison clause of `PBigRunOkResid` over a reachable run. -/
theorem pBig_wrap_ctEq_resid {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u) :
    ∀ (i j : Nat) (c0 : Ctx) (key0 : Cap) (dest0 : Loc) (c2 : Ctx) (a0 b0 : Cap)
      (d1 : Nat), i < j →
      (emitted CEv.emit es)[i]? = some (.wrap c0 key0 dest0) →
      (emitted CEv.emit es)[j]? = some (.ctEq c2 a0 b0 d1) →
      ((a0.loc = dest0 ∧ b0.loc ≠ dest0) ∨ (b0.loc = dest0 ∧ a0.loc ≠ dest0)) →
      ∃ k r, i < k ∧ k < j ∧ (emitted CEv.emit es)[k]? = some r ∧
        r.writeConverges (u0.ref.after ((emitted CEv.emit es).take k)) dest0 := by
  intro i j c0 key0 dest0 c2 a0 b0 d1 hij hiwrap hjct hdisj
  apply pBig_wrap_converges hM hc hf hpw hu0 hr i j c0 key0 dest0 hij hiwrap
  · obtain ⟨t2, u2, u2m, e2, off2, he2, hr2, hu2, hstep2, hoff2, hlen21, hlen22, hkoff2, -⟩ :=
      pBig_step_eventR hM hc hf hpw hu0 hr hjct
    have hoff02 : off2 = 0 := by
      have hoff3 : off2 < 3 := by
        have h2 := List.getElem?_eq_some_iff.mp hoff2
        obtain ⟨hlt, -⟩ := h2
        have hb := pBig_emit_length_le_three e2
        omega
      interval_cases off2
      · rfl
      · cases e2 with
        | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff2
        | some ev =>
          cases ev with
          | act c r _ d cell w rd =>
            cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
              List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
              List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff2
          | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
              reduceCtorEq] at hoff2
          | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
      · cases e2 with
        | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff2
        | some ev =>
          cases ev with
          | act c r _ d cell w rd =>
            cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
              List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
              List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff2
          | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
              reduceCtorEq] at hoff2
          | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
    subst hoff02
    have hstate2 : u0.ref.after ((emitted CEv.emit es).take j) = u2.ref := by
      have hsplit : emitted CEv.emit es =
          emitted CEv.emit (es.take t2) ++ emitted CEv.emit (es.drop t2) := by
        nth_rewrite 1 [← List.take_append_drop t2 es]
        simp only [emitted, List.flatMap_append]
      have hj_eq : j = (emitted CEv.emit (es.take t2)).length := by omega
      rw [hsplit, hj_eq, List.take_left]
      exact (pBig_ref_after_emitted hr2).symm
    have hfX := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr hjct
    have hlive : ∃ cell, u2.ref.cells dest0 = some cell ∧ cell.state = .live := by
      rcases hfX with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfX
      · cases h1
      · cases h1
      · obtain ⟨-, hUsA, hUsB, -, -, -, -⟩ :=
          pBig_ctEq_formX (pBigFormXR_to_formX hfX (by intro c' d' hcon; cases hcon))
        rcases hdisj with ⟨hlocA, -⟩ | ⟨hlocB, -⟩
        · obtain ⟨-, cellA, hcellA, hliveA, -⟩ := hUsA
          exact ⟨cellA, by rwa [hlocA, hstate2] at hcellA, hliveA⟩
        · obtain ⟨-, cellB, hcellB, hliveB, -⟩ := hUsB
          exact ⟨cellB, by rwa [hlocB, hstate2] at hcellB, hliveB⟩
    exact ⟨t2, u2, e2, u2m, .ctEq c2 a0 b0 d1, hr2, hu2, he2, hstep2, hoff2,
      Or.inr (Or.inl ⟨c2, a0, b0, d1, rfl⟩), by omega, hstate2, hlive⟩
  · exact fun u_b e_b u_bm hu_b hstep hkind => pBig_pc35_of_step hM hu_b hstep hkind

/-- The wrap-to-persist clause of `PBigRunOkResid` over a reachable run. -/
theorem pBig_wrap_persist_resid {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u) :
    ∀ (i j : Nat) (c0 : Ctx) (key0 : Cap) (dest0 : Loc) (c2 : Ctx) (via0 : Cap),
      i < j →
      (emitted CEv.emit es)[i]? = some (.wrap c0 key0 dest0) →
      (emitted CEv.emit es)[j]? = some (.persist c2 via0) →
      via0.loc = dest0 →
      ∃ k r, i < k ∧ k < j ∧ (emitted CEv.emit es)[k]? = some r ∧
        r.writeConverges (u0.ref.after ((emitted CEv.emit es).take k)) dest0 := by
  intro i j c0 key0 dest0 c2 via0 hij hiwrap hjpers hlocVia
  apply pBig_wrap_converges hM hc hf hpw hu0 hr i j c0 key0 dest0 hij hiwrap
  · obtain ⟨t2, u2, u2m, e2, off2, he2, hr2, hu2, hstep2, hoff2, hlen21, hlen22, hkoff2, -⟩ :=
      pBig_step_eventR hM hc hf hpw hu0 hr hjpers
    have hoff02 : off2 = 0 := by
      have hoff3 : off2 < 3 := by
        have h2 := List.getElem?_eq_some_iff.mp hoff2
        obtain ⟨hlt, -⟩ := h2
        have hb := pBig_emit_length_le_three e2
        omega
      interval_cases off2
      · rfl
      · cases e2 with
        | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff2
        | some ev =>
          cases ev with
          | act c r _ d cell w rd =>
            cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
              List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
              List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff2
          | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
              reduceCtorEq] at hoff2
          | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
      · cases e2 with
        | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff2
        | some ev =>
          cases ev with
          | act c r _ d cell w rd =>
            cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
              List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
              List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff2
          | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
              reduceCtorEq] at hoff2
          | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
          | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
              List.getElem?_nil, reduceCtorEq] at hoff2
    subst hoff02
    have hstate2 : u0.ref.after ((emitted CEv.emit es).take j) = u2.ref := by
      have hsplit : emitted CEv.emit es =
          emitted CEv.emit (es.take t2) ++ emitted CEv.emit (es.drop t2) := by
        nth_rewrite 1 [← List.take_append_drop t2 es]
        simp only [emitted, List.flatMap_append]
      have hj_eq : j = (emitted CEv.emit (es.take t2)).length := by omega
      rw [hsplit, hj_eq, List.take_left]
      exact (pBig_ref_after_emitted hr2).symm
    have hfX := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr hjpers
    have hlive : ∃ cell, u2.ref.cells dest0 = some cell ∧ cell.state = .live := by
      rcases hfX with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfX
      · cases h1
      · cases h1
      · obtain ⟨-, hUs⟩ := pBig_persist_formX (pBigFormXR_to_formX hfX (by intro c' d' hcon; cases hcon))
        obtain ⟨-, cellP, hcellP, hliveP, -⟩ := hUs
        exact ⟨cellP, by rwa [hlocVia, hstate2] at hcellP, hliveP⟩
    exact ⟨t2, u2, e2, u2m, .persist c2 via0, hr2, hu2, he2, hstep2, hoff2,
      Or.inr (Or.inr ⟨c2, via0, rfl⟩), by omega, hstate2, hlive⟩
  · exact fun u_b e_b u_bm hu_b hstep hkind => pBig_pc35_of_step hM hu_b hstep hkind

end Gabbro.Core.Goal.M1
