module

public import Core.Trusted.Proofs.Ideal.TransportStep

/- Transport of canonical steps, second half: the remaining step constructors and the
   device steps, split out of `TransportStep` for size. -/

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
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  have hkeeps : ∀ (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (exec : Bool),
      s.keeps c base size label kind exec = s'.keeps c base size label kind exec :=
    fun c base size label kind exec => by
      cases h1 : s.durRegion <;> cases h2 : s.cells base <;>
        simp only [State.keeps, h1, h2, ← hdurRegion, ← hcells, ← hdom]
  cases t with
  | devWrite a1 a2 a3 => dsimp only [thirdC] at hthird; cases hthird
  | drainDev a1 => dsimp only [thirdC] at hthird; cases hthird
  | flushDev a1 a2 a3 => dsimp only [thirdC] at hthird; cases hthird
  | glitch a1 a2 a3 a4 a5 => dsimp only [thirdC] at hthird; cases hthird
  | preempt a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | allocFail a1 a2 a3 a4 a5 a6 a7 a8 => dsimp only [thirdC] at hthird; cases hthird
  | undRead a1 => dsimp only [thirdC] at hthird; cases hthird
  | undWrite a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | undReg a1 a2 a3 a4 a5 a6 => dsimp only [thirdC] at hthird; cases hthird
  | copyOut a1 => dsimp only [thirdC] at hthird; cases hthird
  | physObs a1 => dsimp only [thirdC] at hthird; cases hthird
  | restore a1 => dsimp only [thirdC] at hthird; cases hthird
  | spec a1 a2 a3 a4 a5 a6 a7 => dsimp only [fourthD] at hfourth; cases hfourth
  | noise a1 a2 => dsimp only [fourthD] at hfourth; cases hfourth
  | writeBack a1 => dsimp only [fourthD] at hfourth; cases hfourth
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_canon hdevPending _, apply_devCache_canon hcells hdevCache _⟩ <;>
          dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | assumption
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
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
                | exact List.Perm.refl _
                | assumption
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | assumption
                    | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))
theorem apply_canon_a2b_timing2 {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hthird : thirdC t = true) (hfourth : fourthD t = false) (htick : ∀ c d rd, t ≠ .tick c d rd) :
    coreEquivState (t.apply s) ((Step.ofUntimed (Step.untimed t)).apply s') := by
  have hcore := h
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  have hkeeps : ∀ (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (exec : Bool),
      s.keeps c base size label kind exec = s'.keeps c base size label kind exec :=
    fun c base size label kind exec => by
      cases h1 : s.durRegion <;> cases h2 : s.cells base <;>
        simp only [State.keeps, h1, h2, ← hdurRegion, ← hcells, ← hdom]
  cases t with
  | devWrite a1 a2 a3 => dsimp only [thirdC] at hthird; cases hthird
  | drainDev a1 => dsimp only [thirdC] at hthird; cases hthird
  | flushDev a1 a2 a3 => dsimp only [thirdC] at hthird; cases hthird
  | glitch a1 a2 a3 a4 a5 => dsimp only [thirdC] at hthird; cases hthird
  | preempt a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | allocFail a1 a2 a3 a4 a5 a6 a7 a8 => dsimp only [thirdC] at hthird; cases hthird
  | undRead a1 => dsimp only [thirdC] at hthird; cases hthird
  | undWrite a1 a2 => dsimp only [thirdC] at hthird; cases hthird
  | undReg a1 a2 a3 a4 a5 a6 => dsimp only [thirdC] at hthird; cases hthird
  | copyOut a1 => dsimp only [thirdC] at hthird; cases hthird
  | physObs a1 => dsimp only [thirdC] at hthird; cases hthird
  | restore a1 => dsimp only [thirdC] at hthird; cases hthird
  | lockWait a1 a2 => dsimp only [fourthD] at hfourth; cases hfourth
  | tick a1 a2 a3 => dsimp only [fourthD] at hfourth; cases hfourth
  | touch a1 a2 a3 => dsimp only [fourthD] at hfourth; cases hfourth
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_canon hdevPending _, apply_devCache_canon hcells hdevCache _⟩ <;>
          dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | assumption
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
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
                | exact List.Perm.refl _
                | assumption
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | assumption
                    | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))

theorem apply_canon_a2b_timing {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hthird : thirdC t = true)
    (htick : ∀ c d rd, t ≠ .tick c d rd) :
    coreEquivState (t.apply s) ((Step.ofUntimed (Step.untimed t)).apply s') := by
  cases hfourth : fourthD t <;>
    first
      | exact apply_canon_a2b_timing1 h hh hq hthird hfourth htick
      | exact apply_canon_a2b_timing2 h hh hq hthird hfourth htick

/-- An undeclared write changes the word and durable contents at one word identically in
    core-equivalent states. -/
theorem coreEquivState_undWrite {s s' : State} (h : coreEquivState s s') (l : Loc) (v : Nat) :
    coreEquivState ((Step.undWrite l v).apply s) ((Step.undWrite l v).apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed,
    hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion,
    hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced,
    hshapeLab, hdevPending, hdevCache⟩ := h
  refine ⟨hcells, ?_, ?_, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed,
    hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion,
    hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, ?_, hsecret, hbypass, hsince, hrevoked, hshared, hforced,
    hshapeLab, hdevPending, hdevCache⟩
  · show upd s.word l v = upd s'.word l v
    rw [hword]
  · show upd s.durable l v = upd s'.durable l v
    rw [hdurable]
  · exact List.Perm.filter _ hdirty

/-- A restore sets the snapshotted fields identically in both states. -/
theorem coreEquivState_restore {s s' : State} (h : coreEquivState s s') (snap : Snap) :
    coreEquivState ((Step.restore snap).apply s) ((Step.restore snap).apply s') := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hevents,
    _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hevents, List.Perm.refl _, List.Perm.refl _,
    List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _,
    List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, rfl, rfl, rfl⟩

/-- Application congruence to the canonical form, second half, remaining constructors. -/
theorem apply_canon_a2b_rest {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hthird : thirdC t = false) (htick : ∀ c d rd, t ≠ .tick c d rd) :
    coreEquivState (t.apply s) ((Step.ofUntimed (Step.untimed t)).apply s') := by
  have hcore := h
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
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
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_canon hdevPending _, apply_devCache_canon hcells hdevCache _⟩ <;>
          dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | assumption
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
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
                | exact List.Perm.refl _
                | assumption
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | assumption
                    | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))


theorem apply_canon_a2b {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (htick : ∀ c d rd, t ≠ .tick c d rd) :
    coreEquivState (t.apply s) ((Step.ofUntimed (Step.untimed t)).apply s') := by
  cases hthird : thirdC t <;>
    first
      | exact apply_canon_a2b_timing h hh hq hthird htick
      | exact apply_canon_a2b_rest h hh hq hthird htick
theorem apply_canon_b1 {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = true) (hnorm : Step.untimed t = t) :
    coreEquivState (t.apply s) (t.apply s') := by
  have hcore := h
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  have hkeeps : ∀ (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (exec : Bool),
      s.keeps c base size label kind exec = s'.keeps c base size label kind exec :=
    fun c base size label kind exec => by
      cases h1 : s.durRegion <;> cases h2 : s.cells base <;>
        simp only [State.keeps, h1, h2, ← hdurRegion, ← hcells, ← hdom]
  cases t <;>
    first
      | (dsimp only [halfA] at hh; exact (Bool.false_ne_true hh).elim)
      | (apply apply_access_coreEquiv hcore <;> rfl)
      | (cases hnorm;
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_self hdevPending _, apply_devCache_self hcells hdevCache _⟩ <;>
            dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons, List.map_nil] <;>
            first
              | rfl
              | (exact True.intro)
              | exact List.Perm.refl _
              | assumption
                      | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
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
                  | exact List.Perm.refl _
                  | assumption
                  | (apply List.Perm.append <;> first
                      | rfl
                      | (exact True.intro)
                      | exact List.Perm.refl _
                      | assumption
                      | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                  | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                  | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))

/-- Application congruence at a canonical step, second half. -/
theorem apply_canon_b2a {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = true) (hnorm : Step.untimed t = t) :
    coreEquivState (t.apply s) (t.apply s') := by
  have hcore := h
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  have hkeeps : ∀ (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (exec : Bool),
      s.keeps c base size label kind exec = s'.keeps c base size label kind exec :=
    fun c base size label kind exec => by
      cases h1 : s.durRegion <;> cases h2 : s.cells base <;>
        simp only [State.keeps, h1, h2, ← hdurRegion, ← hcells, ← hdom]
  cases t with
  | devWrite c via ev => dsimp only [quarterB] at hq; cases hq
  | drainDev l => dsimp only [quarterB] at hq; cases hq
  | flushDev c loc gen => dsimp only [quarterB] at hq; cases hq
  | undRead a1 => dsimp only [quarterB] at hq; cases hq
  | undWrite a1 a2 => dsimp only [quarterB] at hq; cases hq
  | undReg a1 a2 a3 a4 a5 a6 => dsimp only [quarterB] at hq; cases hq
  | copyOut a1 => dsimp only [quarterB] at hq; cases hq
  | physObs a1 => dsimp only [quarterB] at hq; cases hq
  | restore a1 => dsimp only [quarterB] at hq; cases hq
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact (Bool.false_ne_true hq).elim)
      | (apply apply_access_coreEquiv hcore <;> rfl)
      | (cases hnorm;
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_self hdevPending _, apply_devCache_self hcells hdevCache _⟩ <;>
            dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons, List.map_nil] <;>
            first
              | rfl
              | (exact True.intro)
              | exact List.Perm.refl _
              | assumption
                      | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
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
                  | exact List.Perm.refl _
                  | assumption
                  | (apply List.Perm.append <;> first
                      | rfl
                      | (exact True.intro)
                      | exact List.Perm.refl _
                      | assumption
                      | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                  | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                  | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))


/-- The generic remaining-constructors case of `apply_canon_b2b`, factored out for its
    heartbeat budget. -/
theorem apply_canon_b2b_generic {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hnorm : Step.untimed t = t) :
    coreEquivState (t.apply s) (t.apply s') := by
  have hcore := h
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  have hkeeps : ∀ (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (exec : Bool),
      s.keeps c base size label kind exec = s'.keeps c base size label kind exec :=
    fun c base size label kind exec => by
      cases h1 : s.durRegion <;> cases h2 : s.cells base <;>
        simp only [State.keeps, h1, h2, ← hdurRegion, ← hcells, ← hdom]
  cases t with
  | devWrite c via ev => exact apply_devWrite_coreEquiv hcore
  | drainDev l => exact apply_drainDev_coreEquiv hcore
  | flushDev c loc gen => exact apply_flushDev_coreEquiv hcore
  | undRead l => exact hcore
  | undWrite l v => exact coreEquivState_undWrite hcore l v
  | undReg c pc r v cap npc => exact hcore
  | copyOut l => exact hcore
  | physObs l => exact hcore
  | restore snap => exact coreEquivState_restore hcore snap
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | (apply apply_access_coreEquiv hcore <;> rfl)
      | (cases hnorm;
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_self hdevPending _, apply_devCache_self hcells hdevCache _⟩ <;>
            dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons, List.map_nil] <;>
            first
              | rfl
              | (exact True.intro)
              | exact List.Perm.refl _
              | assumption
                      | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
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
                  | exact List.Perm.refl _
                  | assumption
                  | (apply List.Perm.append <;> first
                      | rfl
                      | (exact True.intro)
                      | exact List.Perm.refl _
                      | assumption
                      | (simp only [← hword, ← hcells]; exact List.Perm.refl _))
                  | ((try simp only [← hword, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                  | (apply List.Perm.filter <;> assumption) | (simp only [← hcells, hdevCache, hdevPending]; split <;> split <;> simp only [hdevCache, hdevPending, ↓reduceIte]) | (simp_all only [hshapeLab, hdevPending, hdevCache, ← hcells, ↓reduceIte, eq_self_iff_true])))

theorem apply_canon_b2b {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (hnorm : Step.untimed t = t) :
    coreEquivState (t.apply s) (t.apply s') := by
  have hcore := h
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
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
  | undWrite l v => exact coreEquivState_undWrite hcore l v
  | restore snap => exact coreEquivState_restore hcore snap
  | _ => exact apply_canon_b2b_generic hcore hh hq hnorm

/-- Application congruence to the canonical form. -/
theorem apply_canon {s s' : State} (h : coreEquivState s s') {t : Step}
    (htick : ∀ c d rd, t ≠ .tick c d rd) :
    coreEquivState (t.apply s) ((Step.ofUntimed (Step.untimed t)).apply s') := by
  cases hhalf : halfA t <;> cases hq : quarterB t <;>
    first
      | exact apply_canon_a1 h hhalf htick
      | exact apply_canon_a2a h hhalf hq htick
      | exact apply_canon_a2b h hhalf hq htick

end Gabbro.Core.IdealRun
