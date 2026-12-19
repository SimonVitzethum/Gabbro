module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.ChainPrefS

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step uniqueness on S (assignment K3-W5 r4, NV:161): a step whose event is an
  exec of a `movRI`/`movRR`/`jmp`, a call, a wait or an offer of thread `0`
  lands in the forced next state. The event is generalised first, so the
  step cases are not blocked by its `rip`/`rax` projections.
-/

/-- An exec step of a `movRI` of thread `0` lands in the moved thread's state. -/
theorem sstep_exec_movRI_unique {code : Nat → Option S.SInstr} {os : S.Os}
    {hw : S.SHw} {s : S.SState} {t0 : S.Thread} {d : S.GReg} {imm : Nat}
    (hth : s.threads 0 = some t0) (hcode : code t0.rip = some (.movRI d imm))
    {s' : S.SState} (hstep : S.SStep code os hw s (.exec 0 t0.rip) s') :
    s' = stepState s (t0.set d imm).next := by
  obtain ⟨s'', e, hstep, he, hs⟩ : ∃ s'' e, S.SStep code os hw s e s'' ∧
      e = S.SEv.exec 0 t0.rip ∧ s'' = s' := ⟨s', _, hstep, rfl, rfl⟩
  cases hstep with
  | exec hth' _ _ hcode' _ hexec _ _ _ _ =>
    injection he with hk _
    subst hk
    have ht : _ = t0 := Option.some.inj (hth'.symm.trans hth)
    subst ht
    have hi : _ = S.SInstr.movRI d imm := Option.some.inj (hcode'.symm.trans hcode)
    subst hi
    cases hexec
    rw [← hs]
    rfl
  | _ => cases he

/-- An exec step of a `movRR` of thread `0` lands in the moved thread's state. -/
theorem sstep_exec_movRR_unique {code : Nat → Option S.SInstr} {os : S.Os}
    {hw : S.SHw} {s : S.SState} {t0 : S.Thread} {d sr : S.GReg}
    (hth : s.threads 0 = some t0) (hcode : code t0.rip = some (.movRR d sr))
    {s' : S.SState} (hstep : S.SStep code os hw s (.exec 0 t0.rip) s') :
    s' = stepState s (t0.set d (t0.reg sr)).next := by
  obtain ⟨s'', e, hstep, he, hs⟩ : ∃ s'' e, S.SStep code os hw s e s'' ∧
      e = S.SEv.exec 0 t0.rip ∧ s'' = s' := ⟨s', _, hstep, rfl, rfl⟩
  cases hstep with
  | exec hth' _ _ hcode' _ hexec _ _ _ _ =>
    injection he with hk _
    subst hk
    have ht : _ = t0 := Option.some.inj (hth'.symm.trans hth)
    subst ht
    have hi : _ = S.SInstr.movRR d sr := Option.some.inj (hcode'.symm.trans hcode)
    subst hi
    cases hexec
    rw [← hs]
    rfl
  | _ => cases he

/-- An exec step of a `jmp` of thread `0` lands in the jumped thread's state. -/
theorem sstep_exec_jmp_unique {code : Nat → Option S.SInstr} {os : S.Os}
    {hw : S.SHw} {s : S.SState} {t0 : S.Thread} {target : Nat}
    (hth : s.threads 0 = some t0) (hcode : code t0.rip = some (.jmp target))
    {s' : S.SState} (hstep : S.SStep code os hw s (.exec 0 t0.rip) s') :
    s' = stepState s { t0 with rip := target } := by
  obtain ⟨s'', e, hstep, he, hs⟩ : ∃ s'' e, S.SStep code os hw s e s'' ∧
      e = S.SEv.exec 0 t0.rip ∧ s'' = s' := ⟨s', _, hstep, rfl, rfl⟩
  cases hstep with
  | exec hth' _ _ hcode' _ hexec _ _ _ _ =>
    injection he with hk _
    subst hk
    have ht : _ = t0 := Option.some.inj (hth'.symm.trans hth)
    subst ht
    have hi : _ = S.SInstr.jmp target := Option.some.inj (hcode'.symm.trans hcode)
    subst hi
    cases hexec
    rw [← hs]
    rfl
  | _ => cases he

/-- A call step of thread `0` lands in its call state. -/
theorem sstep_call_unique {code : Nat → Option S.SInstr} {os : S.Os}
    {hw : S.SHw} {s : S.SState} {t0 : S.Thread}
    (hth : s.threads 0 = some t0) {n : Nat} {args : List Nat} {r : Nat}
    {ps : List S.Pending} {s' : S.SState}
    (hstep : S.SStep code os hw s (.call 0 n args r ps) s') :
    s' = S.callState os hw s 0 t0 r ps := by
  obtain ⟨s'', e, hstep, he, hs⟩ : ∃ s'' e, S.SStep code os hw s e s'' ∧
      e = S.SEv.call 0 n args r ps ∧ s'' = s' := ⟨s', _, hstep, rfl, rfl⟩
  cases hstep with
  | call hth' _ _ _ _ _ _ _ _ _ _ =>
    injection he with hk _ _ hr hps
    subst hk
    subst hr
    subst hps
    have ht : _ = t0 := Option.some.inj (hth'.symm.trans hth)
    subst ht
    rw [← hs]
  | _ => cases he

/-- A wait step of thread `0` lands in its blocked state. -/
theorem sstep_wait_unique {code : Nat → Option S.SInstr} {os : S.Os}
    {hw : S.SHw} {s : S.SState} {t0 : S.Thread}
    (hth : s.threads 0 = some t0) {s' : S.SState}
    (hstep : S.SStep code os hw s (.wait 0) s') :
    s' = stepState s { t0 with blocked := true } := by
  obtain ⟨s'', e, hstep, he, hs⟩ : ∃ s'' e, S.SStep code os hw s e s'' ∧
      e = S.SEv.wait 0 ∧ s'' = s' := ⟨s', _, hstep, rfl, rfl⟩
  cases hstep with
  | wait hth' _ _ _ _ _ =>
    injection he with hk
    subst hk
    have ht : _ = t0 := Option.some.inj (hth'.symm.trans hth)
    subst ht
    rw [← hs]
    rfl
  | _ => cases he

/-- An offer step of thread `0` lands in the offered state. -/
theorem sstep_offer_unique {code : Nat → Option S.SInstr} {os : S.Os}
    {hw : S.SHw} {s : S.SState} {t0 : S.Thread} {n : Nat}
    (hth : s.threads 0 = some t0) {s' : S.SState}
    (hstep : S.SStep code os hw s (.offer 0 n) s') :
    s' = { s with offer := (0, n) :: s.offer } := by
  obtain ⟨s'', e, hstep, he, hs⟩ : ∃ s'' e, S.SStep code os hw s e s'' ∧
      e = S.SEv.offer 0 n ∧ s'' = s' := ⟨s', _, hstep, rfl, rfl⟩
  cases hstep with
  | outsideOffer hth' _ _ _ _ =>
    injection he with hk hn
    subst hk
    have ht : _ = t0 := Option.some.inj (hth'.symm.trans hth)
    subst ht
    rw [← hs, hn]
  | _ => cases he

end Gabbro.Core.Goal.M1.Session2
