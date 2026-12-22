module

public import Core.Trusted.Proofs.Ideal.TransportStep

/- Transport of canonical steps, continued: the undeclared-access congruence cases and the generic
   remaining-constructors case of `apply_canon_b2b`, split by constructor half for heartbeat
   budgets. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Whether a step is among the first constructors of `Step` (proof splitting only). -/
def stepFirstHalf : Step → Bool
  | .alloc .. | .allocFail .. | .free .. | .access .. | .crypto .. | .ctEq .. | .tick ..
    | .send .. | .recv .. | .grant .. | .quarantine .. | .endCtx .. | .spawn .. | .spawnFail .. | .join ..
    | .switchDomain .. | .clockRead .. | .wrap .. | .lockAcquire .. | .lockRelease .. | .ask ..
    | .protect .. | .fence .. => true
  | .revoke .. | .erase .. | .mark .. | .require .. | .persist .. | .crash | .clause ..
    | .share .. | .fault .. | .lockWait .. | .touch .. | .spec .. | .noise .. | .writeBack ..
    | .glitch .. | .preempt .. | .devWrite .. | .drainDev .. | .drainDevTo .. | .flushDev .. | .undRead ..
    | .undWrite .. | .undReg .. | .copyOut .. | .physObs .. | .restore .. | .clockJump ..
    | .resetDev .. | .allocFresh .. | .crashWarm | .undRegRead .. | .aliasPage .. | .physObsCF ..
    | .hwFlip .. | .fork .. | .glitchPc .. => false

/-- An undeclared write changes the word and durable contents at one word identically in
    core-equivalent states. -/
theorem coreEquivState_undWrite {s s' : State} (h : coreEquivState s s') (l : Loc) (v : Nat) :
    coreEquivState ((Step.undWrite l v).apply s) ((Step.undWrite l v).apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed,
    hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion,
    hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced,
    hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  refine ⟨hcells, ?_, ?_, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed,
    hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion,
    hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, ?_, hsecret, hbypass, hsince, hrevoked, hshared, hforced,
    hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩
  · show upd s.word l v = upd s'.word l v
    rw [hword]
  · show upd s.durable l v = upd s'.durable l v
    rw [hdurable]
  · exact List.Perm.filter _ hdirty

/-- A restore sets the snapshotted fields identically in both states. -/
theorem coreEquivState_restore {s s' : State} (h : coreEquivState s s') (snap : Snap) :
    coreEquivState ((Step.restore snap).apply s) ((Step.restore snap).apply s') := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hevents,
    _, _, _, _, _, _, _, _, _, _, _, _, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hevents, List.Perm.refl _, List.Perm.refl _,
    List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _,
    List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, rfl, hdevPending,
    hdevCache, rfl, hcapCtxs, List.Perm.refl _⟩


/-- The a case of the generic remaining-constructors proof of `apply_canon_b2b`,
    split by constructor half for its heartbeat budget. -/
theorem apply_canon_b2b_generic_a {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hnorm : Step.untimed t = t)
    (hhalf : stepFirstHalf t = true) :
    coreEquivState (t.apply s) (t.apply s') := by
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
  cases t <;>
    first
      | (dsimp only [stepFirstHalf] at hhalf; exact (Bool.false_ne_true hhalf).elim)
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | (apply apply_access_coreEquiv hcore <;> rfl)
      | (cases hnorm;
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_self hdevPending _, apply_devCache_self hcells hheld hdevCache hcapCtxs _, ?_, apply_capCtxs_self hcapCtxs _, ?_⟩ <;>
            dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons, List.map_nil] <;>
            first
              | rfl
              | (exact True.intro)
              | exact ⟨True.intro, True.intro⟩
              | exact List.Perm.refl _
              | assumption
              | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
              | exact List.Perm.cons _ hcapCtxs
                      | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact ⟨True.intro, True.intro⟩
                | exact List.Perm.refl _
                | assumption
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
                  | exact ⟨True.intro, True.intro⟩
                  | exact List.Perm.refl _
                  | assumption
                  | (apply List.Perm.append <;> first
                      | rfl
                      | (exact True.intro)
                      | exact ⟨True.intro, True.intro⟩
                      | exact List.Perm.refl _
                      | assumption
                      | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                  | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                  | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))

/-- The b case of the generic remaining-constructors proof of `apply_canon_b2b`,
    split by constructor half for its heartbeat budget. -/
theorem apply_canon_b2b_generic_b {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hnorm : Step.untimed t = t)
    (hhalf : stepFirstHalf t = false) :
    coreEquivState (t.apply s) (t.apply s') := by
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
  have hdirtyF : ∀ (P : (Nat × Nat) → Bool), (List.filter P s.dirty).Perm (List.filter P s'.dirty) :=
    fun P => List.Perm.filter P hdirty
  cases t with
  | devWrite c via ev => exact apply_devWrite_coreEquiv hcore
  | drainDev l => exact apply_drainDev_coreEquiv hcore
  | drainDevTo c via ev v => exact apply_drainDevTo_coreEquiv hcore
  | undRead l => exact hcore
  | undWrite l v => exact coreEquivState_undWrite hcore l v
  | undReg c pc r v cap npc => exact hcore
  | copyOut l => exact hcore
  | physObs l => exact hcore
  | restore snap => exact coreEquivState_restore hcore snap
  | hwFlip a1 a2 => exact hcore
  | fork a1 => exact hcore
  | glitchPc a1 a2 a3 a4 a5 a6 => exact hcore
  | spawnFail a1 a2 a3 => exact hcore
  | _ =>
    first
      | (dsimp only [stepFirstHalf] at hhalf; exact ((by decide : ¬ (true = false)) hhalf).elim)
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | (apply apply_access_coreEquiv hcore <;> rfl)
      | (cases hnorm;
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_self hdevPending _, apply_devCache_self hcells hheld hdevCache hcapCtxs _, ?_, apply_capCtxs_self hcapCtxs _, ?_⟩ <;>
            dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons, List.map_nil] <;>
            first
              | rfl
              | exact hdirtyF _
              | (simp only [hdirty]; done)
              | (simp only [hfreshFree]; done)
              | (simp only [hcells, hword, hcreator, hdurable, hfreshFree]; done)
              | (simp only [hcreator]; done)
              | (exact True.intro)
              | exact ⟨True.intro, True.intro⟩
              | exact List.Perm.refl _
              | assumption
              | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
              | exact List.Perm.cons _ hcapCtxs
                      | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact ⟨True.intro, True.intro⟩
                | exact List.Perm.refl _
                | assumption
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
                  | exact ⟨True.intro, True.intro⟩
                  | exact List.Perm.refl _
                  | assumption
                  | (apply List.Perm.append <;> first
                      | rfl
                      | (exact True.intro)
                      | exact ⟨True.intro, True.intro⟩
                      | exact List.Perm.refl _
                      | assumption
                      | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                  | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                  | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))




/-- The first-half case of `apply_canon_a2b_timing2`'s generic proof (heartbeat split). -/
theorem apply_canon_a2b_timing2_first {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hthird : thirdC t = true) (hfourth : fourthD t = false)
    (htick : ∀ c d rd, t ≠ .tick c d rd) (hhalf : stepFirstHalf t = true) :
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
  cases t <;>
    first
      | (dsimp only [stepFirstHalf] at hhalf; exact (Bool.false_ne_true hhalf).elim)
      | (dsimp only [thirdC] at hthird; exact ((by decide : ¬(false = true)) hthird).elim)
      | (dsimp only [fourthD] at hfourth; exact ((by decide : ¬(true = false)) hfourth).elim)
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_canon hdevPending _, apply_devCache_canon hcells hheld hdevCache hcapCtxs _, ?_, apply_capCtxs_canon hcapCtxs _, ?_⟩ <;>
          dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
            | assumption
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                | assumption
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
                | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                | assumption
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                    | assumption
                    | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))

/-- The second-half case of `apply_canon_a2b_timing2`'s generic proof (heartbeat split). -/
theorem apply_canon_a2b_timing2_second {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hthird : thirdC t = true) (hfourth : fourthD t = false)
    (htick : ∀ c d rd, t ≠ .tick c d rd) (hhalf : stepFirstHalf t = false) :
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
  | clockJump c d => exact (Bool.false_ne_true (show (false = true) from hthird)).elim
  | resetDev d => exact (Bool.false_ne_true (show (false = true) from hthird)).elim
  | allocFresh a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => exact (Bool.false_ne_true (show (false = true) from hthird)).elim
  | crashWarm => exact (Bool.false_ne_true (show (false = true) from hthird)).elim
  | _ => first
      | (dsimp only [stepFirstHalf] at hhalf; exact ((by decide : ¬(true = false)) hhalf).elim)
      | (dsimp only [thirdC] at hthird; exact ((by decide : ¬(false = true)) hthird).elim)
      | (dsimp only [fourthD] at hfourth; exact ((by decide : ¬(true = false)) hfourth).elim)
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_canon hdevPending _, apply_devCache_canon hcells hheld hdevCache hcapCtxs _, ?_, apply_capCtxs_canon hcapCtxs _, ?_⟩ <;>
          dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
            | assumption
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                | assumption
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
                | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                | assumption
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                    | assumption
                    | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))

/-- The first-half case of `apply_canon_a2b_rest`'s generic proof (heartbeat split). -/
theorem apply_canon_a2b_rest_first {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hthird : thirdC t = false) (htick : ∀ c d rd, t ≠ .tick c d rd)
    (hhalf : stepFirstHalf t = true) :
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
  | devWrite c via ev =>
    show coreEquivState ((Step.devWrite c via ev).apply s) ((Step.devWrite c via ev).apply s')
    exact apply_devWrite_coreEquiv hcore
  | drainDev l =>
    show coreEquivState ((Step.drainDev l).apply s) ((Step.drainDev l).apply s')
    exact apply_drainDev_coreEquiv hcore
  | flushDev c loc gen =>
    show coreEquivState ((Step.flushDev c loc gen).apply s) ((Step.flushDev c loc gen).apply s')
    exact apply_flushDev_coreEquiv hcore
  | drainDevTo a1 a2 a3 a4 => exact (Bool.false_ne_true (show (false = true) from hhalf)).elim
  | glitch a1 a2 a3 a4 a5 => exact hcore
  | protect c via shp => exact apply_protect_coreEquiv hcore
  | preempt c c' shp =>
    refine ⟨hcells, hword, hdurable, ?_, hdom, hstartDom, ?_, hstarted, helapsed, harchElapsed, hlocks,
      hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
      hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
      hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, ?_, ?_, ?_,
      hdevPending, hdevCache, hfreshFree, ?_, haliases⟩
    · show upd (upd s.held c (s.held c ++ s.held c')) c' [] =
        upd (upd s'.held c (s'.held c ++ s'.held c')) c' []
      rw [hheld]
    · show upd s.ended c' true = upd s'.ended c' true
      rw [hended]
    · exact List.Perm.append (List.Perm.map _ (List.Perm.of_eq (congrFun hheld c'))) hshared
    · exact List.Perm.cons _ hforced
    · show s.shapeLab ||| shp = s'.shapeLab ||| shp
      rw [hshapeLab]
    · exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
  | lockWait a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | tick a1 a2 a3 => dsimp only [thirdC] at hthird; cases hthird
  | touch a1 a2 a3 => dsimp only [thirdC] at hthird; cases hthird
  | spec a1 a2 a3 a4 a5 a6 a7 => dsimp only [thirdC] at hthird; cases hthird
  | noise a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | writeBack a1 => dsimp only [thirdC] at hthird; cases hthird
  | undRead l => exact hcore
  | undWrite l v => exact coreEquivState_undWrite hcore l v
  | undReg c pc r v cap npc => exact hcore
  | copyOut l => exact hcore
  | physObs l => exact hcore
  | restore snap => exact coreEquivState_restore hcore snap
  | hwFlip a1 a2 => exact hcore
  | fork a1 => exact hcore
  | glitchPc a1 a2 a3 a4 a5 a6 => exact hcore
  | spawnFail a1 a2 a3 => exact hcore
  | clockJump c d => exact (Bool.false_ne_true (show (false = true) from hhalf)).elim
  | resetDev d => exact (Bool.false_ne_true (show (false = true) from hhalf)).elim
  | allocFresh a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => exact (Bool.false_ne_true (show (false = true) from hhalf)).elim
  | crashWarm => exact (Bool.false_ne_true (show (false = true) from hhalf)).elim
  | access c via ev auth dur =>
    dsimp only [Step.untimed, Step.ofUntimed]
    exact apply_access_coreEquiv hcore rfl rfl rfl
  | _ =>
    first
      | (dsimp only [stepFirstHalf] at hhalf; exact (Bool.false_ne_true hhalf).elim)
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_canon hdevPending _, apply_devCache_canon hcells hheld hdevCache hcapCtxs _, ?_, apply_capCtxs_canon hcapCtxs _, ?_⟩ <;>
          dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
            | assumption
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                | assumption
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
                | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                | assumption
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | exact haliases | exact List.Perm.cons _ haliases | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
                    | assumption
                    | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))

end Gabbro.Core.IdealRun
