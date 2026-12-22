module

public import Core.Trusted.Proofs.Ideal.TransportStep
public import Core.Trusted.Proofs.Ideal.TransportStep.TransportStepC

/-
  The first timing case of the canonical-step congruence, split out of `TransportStepB` for size.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Goal


theorem apply_canon_a2b_timing1 {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hthird : thirdC t = true) (hfourth : fourthD t = true) (htick : ∀ c d rd, t ≠ .tick c d rd) :
    coreEquivState (t.apply s) ((Step.ofUntimed (Step.untimed t)).apply s') := by
  have hcore := h
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  have hkeeps : ∀ (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (exec : Bool),
      s.keeps c base size label kind exec = s'.keeps c base size label kind exec :=
    fun c base size label kind exec => by
      cases h1 : s.durRegion <;> cases h2 : s.cells base <;>
        simp only [State.keeps, h1, h2, ← hdurRegion, ← hcells, ← hdom]
  cases t with
  | devWrite a1 a2 a3 => dsimp only [thirdC] at hthird; cases hthird
  | drainDev a1 => dsimp only [thirdC] at hthird; cases hthird
  | drainDevTo a1 a2 a3 a4 => dsimp only [thirdC] at hthird; cases hthird
  | flushDev a1 a2 a3 => dsimp only [thirdC] at hthird; cases hthird
  | glitch a1 a2 a3 a4 a5 => dsimp only [thirdC] at hthird; cases hthird
  | hwFlip a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | fork a1 => dsimp only [thirdC] at hthird; cases hthird
  | glitchPc a1 a2 a3 a4 a5 a6 => dsimp only [thirdC] at hthird; cases hthird
  | preempt a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | allocFail a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => dsimp only [thirdC] at hthird; cases hthird
  | spawnFail a1 a2 a3 => dsimp only [thirdC] at hthird; cases hthird
  | undRead a1 => dsimp only [thirdC] at hthird; cases hthird
  | undWrite a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | undReg a1 a2 a3 a4 a5 a6 => dsimp only [thirdC] at hthird; cases hthird
  | copyOut a1 => dsimp only [thirdC] at hthird; cases hthird
  | physObs a1 => dsimp only [thirdC] at hthird; cases hthird
  | restore a1 => dsimp only [thirdC] at hthird; cases hthird
  | clockJump a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | resetDev a1 => dsimp only [thirdC] at hthird; cases hthird
  | allocFresh a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => dsimp only [thirdC] at hthird; cases hthird
  | crashWarm => dsimp only [thirdC] at hthird; cases hthird
  | access a1 a2 a3 a4 a5 => dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl
  | spec a1 a2 a3 a4 a5 a6 a7 => dsimp only [fourthD] at hfourth; cases hfourth
  | noise a1 a2 => dsimp only [fourthD] at hfourth; cases hfourth
  | writeBack a1 => dsimp only [fourthD] at hfourth; cases hfourth
  | _ =>
    first
      | (dsimp only [halfA] at hh; exact ((by decide : ¬(true = false)) hh).elim)
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_canon hdevPending _, apply_devCache_canon hcells hheld hdevCache hcapCtxs _, ?_, apply_capCtxs_canon hcapCtxs _, ?_⟩ <;>
          dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | assumption
            | exact haliases | exact List.Perm.cons _ haliases
            | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                | (apply List.Perm.map <;> first | assumption | exact List.Perm.of_eq (congrFun hheld _)))
            | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
            | ((try simp only [State.keeps, State.inDurable, ← hdom, ← hcells, ← hdurRegion]);
                apply List.Perm.filter <;> assumption)
            | (apply List.Perm.map <;> assumption)
            | (apply upd_congr <;> first
                | rfl
                | assumption
                | (simp only [← hcells, ← hword, ← hheld, ← hdom, ← hticket, ← hdurRegion,
                    ← hreceived, ← harchElapsed, newestReceived]; first | rfl | assumption))
            | (simp only [hacquiredAt, hacquiredDom, harchElapsed, hdom] <;> rfl)
            | (simpa only [hkeeps, ← hword])
            | (simpa only [← hcells, ← hword, ← hdurable, ← hheld, ← hdom, ← hstartDom, ← hended,
                ← hstarted, ← helapsed, ← hlocks, ← hlockRank, ← hacquiredAt, ← hacquiredDom,
                ← hnextTicket, ← hserving, ← hticket, ← hdurRegion, ← hcreator, ← hspawner,
                ← hreceived, ← hprompted, ← hasked, ← haskedBy, ← hmarked, hkeeps])
            | ((try simp only [hkeeps]); (try split) <;> (try split) <;> (try dsimp only [↓reduceIte]) <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                    | assumption
                    | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))

end Gabbro.Core.IdealRun
