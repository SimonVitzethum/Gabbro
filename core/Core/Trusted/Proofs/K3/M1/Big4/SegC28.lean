module
public import Core.Trusted.Proofs.K3.M1.Big4.SegC27
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the lock segment of `p_big` (addresses `99` to `101`), with
  the actual two-step lock semantics: at `99` the lock first waits (the program
  counter stays) and then acquires; at `100` the second lock waits once and is then
  stuck, since the lock is held and a ticket is issued -- the unlock at `101` is
  unreachable, consistently with the ticket clauses of the invariant.
-/
/-- Act classification at program counter `99` of `p_big`: the first lock. -/
theorem act_lock99 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 96)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[96]? = some (.lock 0 0) := by
    rw [pBigS_lock (show (0 : Nat) < 3 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 96) = some (.lock 0 0) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  have ht99 := (hu.ticketLocks.2.2.1 (Or.inl hpc))
  rcases ht99 with ⟨-, htix⟩ | ⟨h100eq, -⟩
  · cases hexec with
    | lock lk rank hlocks htix2 =>
      rcases htix with ⟨hticket, -, -⟩ | ⟨hticket, htnext, -⟩
      · exfalso
        rw [hticket] at htix2
        cases htix2
      · have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc =
            (u.ctl 0).pc + 1 := rfl
        have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by
          omega
        refine ⟨?_, ?_⟩
        · refine inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
          refine pBigPhase_intro (q := pBigBase + 97) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · exact hpcnew.trans (by omega)
          · exact ended_convert hu.ended (by omega) (by omega)
          · refine ⟨by omega, by omega, ?_⟩
            intro c' hc'
            exact pcRange_other hu hc'
          · exact dom_convert hu.dom (by omega) (by omega)
          · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
              fun h => absurd h (by omega)⟩
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun h => absurd h (by omega)⟩
          · exact fun h => absurd h (by omega)
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun h => absurd h (by omega)⟩
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
          · exact fun h => absurd h (by omega)
          · exact fun _ => hu.askedCount (by omega)
          · exact fun h => absurd h (by omega)
          · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
          · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
          · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
            fun _ => Or.inr ⟨rfl, Or.inl ⟨rfl,
              htnext, rfl⟩⟩, fun h => absurd h (by omega),
            fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        · intro st hst
          simp only [Option.some.injEq] at hst
          subst hst
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          exact Or.inl rfl
    | lockWait lk rank hwait =>
      rcases htix with ⟨hticket, htnext, htlocks⟩ | ⟨hticket, -, -⟩
      · have hpcge : (u.ctl 0).pc ≤ (((u.ctl 0).atJoin (elaborateText p_big))).pc :=
          Nat.le_refl _
        refine ⟨?_, ?_⟩
        · refine inv_sameStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
          refine pBigPhase_intro (q := pBigBase + 96) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · exact hpc
          · exact ended_convert hu.ended (by omega) (by omega)
          · refine ⟨by omega, by omega, ?_⟩
            intro c' hc'
            exact pcRange_other hu hc'
          · exact dom_convert hu.dom (by omega) (by omega)
          · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
              fun h => absurd h (by omega)⟩
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun h => absurd h (by omega)⟩
          · exact fun h => absurd h (by omega)
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun h => absurd h (by omega)⟩
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
          · exact fun h => absurd h (by omega)
          · exact fun _ => hu.askedCount (by omega)
          · exact fun h => absurd h (by omega)
          · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
          · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
          · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
          · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun _ => Or.inl ⟨rfl, Or.inr ⟨by
                show some (u.ref.nextTicket 0) = some (u.ref.serving 0)
                rw [htnext], by
                show u.ref.nextTicket 0 + 1 = u.ref.serving 0 + 1
                rw [htnext], htlocks⟩⟩,
              fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
        · intro st hst
          simp only [Option.some.injEq] at hst
          subst hst
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          refine Or.inr ?_
          exact Or.inl rfl
      · exfalso
        rw [hticket] at hwait
        cases hwait
  · omega
/-- Act classification at program counter `100` of `p_big`: the second lock. -/
theorem act_lock100 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 97)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[97]? = some (.lock 0 0) := by
    rw [pBigS_lock (show (1 : Nat) < 3 by omega)]
    simp only [pBigLockSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 97) = some (.lock 0 0) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  have ht100 := hu.ticketLocks.2.2.1 (Or.inr hpc)
  rcases ht100 with ⟨h99eq, -⟩ | ⟨-, htix⟩
  · omega
  cases hexec with
  | lock lk rank hlocks htix2 =>
    exfalso
    rcases htix with ⟨-, -, htlocks⟩ | ⟨-, -, htlocks⟩
    · rw [htlocks] at hlocks
      cases hlocks
    · rw [htlocks] at hlocks
      cases hlocks
  | lockWait lk rank hwait =>
    rcases htix with ⟨hticket, htnext, htlocks⟩ | ⟨hticket, -, -⟩
    · have hpcge : (u.ctl 0).pc ≤ (((u.ctl 0).atJoin (elaborateText p_big))).pc :=
        Nat.le_refl _
      refine ⟨?_, ?_⟩
      · refine inv_sameStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
        refine pBigPhase_intro (q := pBigBase + 97) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact hpc
        · exact ended_convert hu.ended (by omega) (by omega)
        · refine ⟨by omega, by omega, ?_⟩
          intro c' hc'
          exact pcRange_other hu hc'
        · exact dom_convert hu.dom (by omega) (by omega)
        · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
            fun h => absurd h (by omega)⟩
        · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
            fun h => absurd h (by omega)⟩
        · exact fun h => absurd h (by omega)
        · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
            fun h => absurd h (by omega), fun h => absurd h (by omega),
            fun h => absurd h (by omega)⟩
        · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
            fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        · exact fun h => absurd h (by omega)
        · exact fun _ => hu.askedCount (by omega)
        · exact fun h => absurd h (by omega)
        · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
        · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
        · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
        · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
            fun _ => Or.inr ⟨rfl, Or.inr ⟨by
              show some (u.ref.nextTicket 0) = some (u.ref.serving 0)
              rw [htnext], by
              show u.ref.nextTicket 0 + 1 = u.ref.serving 0 + 1
              rw [htnext], htlocks⟩⟩,
            fun h => absurd h (by omega), fun h => absurd h (by omega),
            fun h => absurd h (by omega)⟩
      · intro st hst
        simp only [Option.some.injEq] at hst
        subst hst
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        refine Or.inr ?_
        exact Or.inl rfl
    · exfalso
      rw [hticket] at hwait
      cases hwait
/-- Act classification at program counter `101` of `p_big`: the unlock. -/
theorem act_unlock101 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 98)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[98]? = some (.unlock 0) := by
    rw [pBigS_lock (show (2 : Nat) < 3 by omega)]
    simp only [pBigLockSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 98) = some (.unlock 0) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hlocks101 : u.ref.locks 0 = some (0, 0) := hu.ticketLocks.2.2.2.2.1 hpc
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  refine ⟨?_, ?_⟩
  · refine inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
    refine pBigPhase_intro (q := pBigBase + 99) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.1 (by omega),
        fun h => absurd h (by omega), by
          intro _
          show (Step.apply (Step.apply u.ref (.lockRelease 0 0)) (.tick 0 d rd)).locks 0 = none
          show (Step.apply u.ref (.lockRelease 0 0)).locks 0 = none
          show (if (0 : Nat) = 0 ∧ (u.ref.locks 0).map Prod.fst = some 0 then none
            else u.ref.locks 0) = none
          have hf : (u.ref.locks 0).map Prod.fst = some 0 := congrArg (Option.map Prod.fst) hlocks101
          rw [if_pos ⟨rfl, hf⟩]⟩
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    refine Or.inr ?_
    exact Or.inl rfl
/-- Act classification at the lock segment of `p_big`. -/
theorem act_lock {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : pBigBase + pBigBase + 93 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 98)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  obtain ⟨hpc1, hpc2⟩ := hpc
  rw [pBigBase_eq] at hpc1 hpc2
  interval_cases h : (u.ctl 0).pc
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_lock99 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_lock100 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_unlock101 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
