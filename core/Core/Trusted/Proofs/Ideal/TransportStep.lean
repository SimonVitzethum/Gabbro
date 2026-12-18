module

public import Core.Trusted.Proofs.Ideal.TransportA

/- Transport of machine A steps between core-equivalent states, continued: application and
   execution congruence for the steps themselves, outside steps, transient runs and code steps. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Application congruence for an access step whose two events differ only in `rf` (and the ignored
    duration and authority fields): the resulting states are core-equivalent. -/
theorem apply_access_coreEquiv {s s' : State} (h : coreEquivState s s') {c c' : Ctx} {via via' : Cap}
    {ev ev' : Event} {auth auth' : Option Msg} {dur dur' : Nat} (hc : c' = c) (hvia : via' = via)
    (hproj : { ev' with rf := none } = { ev with rf := none }) :
    coreEquivState ((Step.access c via ev auth dur).apply s) ((Step.access c' via' ev' auth' dur').apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  injection hproj with hc1 hc2 hloc hord hval hrf hw hty hlabel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [hshapeLab, hdevPending, hdevCache, Step.apply, List.map_append, List.map_cons, List.map_nil,
      hc, hvia, hloc, hval, hc2, hlabel] <;>
    first
      | rfl
      | (exact True.intro)
      | (rw [hshapeLab])
      | exact List.Perm.refl _
      | assumption
      | exact ⟨hshared, hforced⟩
      | (simp only [List.map_append, List.map_cons, List.map_nil];
          apply List.Perm.append <;> first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | assumption
            | (rw [hshapeLab])
            | (apply List.singleton_perm_singleton.mpr; first | rfl | exact hproj | exact hproj.symm |
                simp only [hc1, hc2, hloc, hord, hval, hw, hty, hlabel]))
      | ((try simp only [hc, hloc, hval, hvia, ← hdom, ← hword, ← hdevPending, ← hdevCache]);
          apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
      | (apply upd_congr <;> first | rfl | assumption | exact hloc.symm | exact hval.symm)
      | (cases hw : ev.kind.writes <;>
          (try simp only [hw, hc2, hlabel, Bool.true_and, Bool.false_and, ↓reduceIte]) <;>
          (try split) <;>
          first
            | rfl
            | (exact True.intro)
            | (rw [hshapeLab])
            | exact List.Perm.refl _
            | assumption
            | (apply upd_congr <;> first | rfl | assumption | exact hloc.symm | exact hval.symm)
            | (simp only [List.map_append, List.map_cons, List.map_nil];
                apply List.Perm.append <;> first
                  | rfl
                  | (exact True.intro)
                  | exact List.Perm.refl _
                  | assumption
                  | (rw [hshapeLab])
                  | (apply List.singleton_perm_singleton.mpr;
                      first | rfl | exact hproj | exact hproj.symm |
                        simp only [hc1, hc2, hloc, hord, hval, hw, hty, hlabel]))
            | ((try simp only [hc, hloc, hval, hvia, ← hdom, ← hword, ← hdevPending, ← hdevCache]);
                apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption))

/-- The canonical duration-free, reads-from-free form of a step: the step `Step.untimed` sees,
    with the same constructor, context, handles and authority. -/
def Step.ofUntimed : Step → Step
  | .alloc c base size label kind purpose dur layout exec shp => .alloc c base size label kind purpose 0 layout exec shp
  | .allocFail c size label kind purpose dur layout exec => .allocFail c size label kind purpose 0 layout exec
  | .free c via dur shp => .free c via 0 shp
  | .access c via ev auth dur => .access c via { ev with rf := none } auth 0
  | .crypto c key nonce purpose algo dur => .crypto c key nonce purpose algo 0
  | .ctEq c a b dur => .ctEq c a b 0
  | .tick c dur rd => .tick c 0 rd
  | .send c m channel released authBy => .send c m channel released authBy
  | .recv c m => .recv c m
  | .grant c d cap authBy shp => .grant c d cap authBy shp
  | .quarantine c via => .quarantine c via
  | .endCtx c => .endCtx c
  | .spawn c c' d => .spawn c c' d
  | .join c c' => .join c c'
  | .switchDomain c d => .switchDomain c d
  | .clockRead c observed => .clockRead c observed
  | .wrap c key dest => .wrap c key dest
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockRelease c l => .lockRelease c l
  | .ask c qid => .ask c qid
  | .protect c via => .protect c via
  | .fence c order => .fence c order
  | .revoke c via => .revoke c via
  | .erase c via => .erase c via
  | .mark c p => .mark c p
  | .require c p => .require c p
  | .persist c via => .persist c via
  | .crash => .crash
  | .clause c holds => .clause c holds
  | .share c d cap shp => .share c d cap shp
  | .fault l v => .fault l v
  | .lockWait c l => .lockWait c l
  | .touch c cell w => .touch c cell w
  | .spec c pc n cell w sc ds => .spec c pc n cell w sc ds
  | .noise cell w => .noise cell w
  | .writeBack l => .writeBack l
  | .glitch c pc r v cap => .glitch c pc r v cap
  | .preempt c c' => .preempt c c'
  | .devWrite c via ev => .devWrite c via ev
  | .drainDev l => .drainDev l
  | .flushDev c loc gen => .flushDev c loc gen

/-- The canonical form is fixed by `Step.untimed`, and `Step.untimed` of it is itself. -/
theorem untimed_ofUntimed_untimed (t : Step) :
    Step.untimed (Step.ofUntimed (Step.untimed t)) = Step.ofUntimed (Step.untimed t) := by
  cases t <;> rfl

/-- Whether a step is in the first half of the step constructors (proof splitting only). -/
def halfA : Step → Bool
  | .alloc .. | .free .. | .access .. | .send .. | .recv .. | .grant .. | .quarantine ..
    | .endCtx c | .spawn .. | .join .. | .switchDomain .. | .clockRead .. | .crypto ..
    | .wrap .. | .lockAcquire .. | .lockRelease .. | .ask .. | .ctEq .. | .protect .. => true
  | .fence .. | .revoke .. | .erase .. | .mark .. | .require .. | .persist .. | .crash
    | .clause .. | .share .. | .fault .. | .lockWait .. | .tick .. | .touch .. | .spec ..
    | .noise .. | .writeBack .. | .glitch .. | .preempt .. | .allocFail .. | .devWrite ..
    | .drainDev .. | .flushDev .. => false

/-- Application congruence to the canonical form, first half of the step constructors: durations,
    reads-from indices and authorities do not change the core-equivalent result. -/
theorem apply_canon_a1 {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = true) (htick : ∀ c d rd, t ≠ .tick c d rd) :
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
  cases t <;>
    first
      | (dsimp only [halfA] at hh; exact (Bool.false_ne_true hh).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          dsimp only [hshapeLab, hdevPending, hdevCache, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | (rw [hshapeLab])
            | exact List.Perm.refl _
            | assumption
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | (rw [hshapeLab])
                | (apply List.Perm.map <;> first | assumption | exact List.Perm.of_eq (congrFun hheld _)))
            | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
            | ((try simp only [State.keeps, State.inDurable, ← hdom, ← hcells, ← hdurRegion]);
                apply List.Perm.filter <;> assumption)
            | (apply List.Perm.map <;> assumption)
            | (apply upd_congr <;> first
                | rfl
                | assumption
                | (simp only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hheld, ← hdom, ← hticket, ← hdurRegion,
                    ← hreceived, ← harchElapsed, newestReceived]; first | rfl | assumption))
            | (simp only [hacquiredAt, hacquiredDom, harchElapsed, hdom] <;> rfl)
            | (simpa only [hkeeps, ← hword, ← hdevPending, ← hdevCache])
            | (simpa only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hdurable, ← hheld, ← hdom, ← hstartDom, ← hended,
                ← hstarted, ← helapsed, ← hlocks, ← hlockRank, ← hacquiredAt, ← hacquiredDom,
                ← hnextTicket, ← hserving, ← hticket, ← hdurRegion, ← hcreator, ← hspawner,
                ← hreceived, ← hprompted, ← hasked, ← haskedBy, ← hmarked, hkeeps])
            | ((try simp only [hkeeps]); (try split) <;> (try split) <;> (try dsimp only [↓reduceIte]) <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | (rw [hshapeLab])
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | assumption
                    | (rw [hshapeLab])
                    | (simp only [← hword, ← hdevPending, ← hdevCache, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (rw [hshapeLab, hdevPending, hdevCache])))

/-- Whether a step is in the first ten of the second half of the step constructors (proof splitting only). -/
def quarterB : Step → Bool
  | .fence .. | .revoke .. | .erase .. | .mark .. | .require .. | .persist .. | .crash
    | .clause .. | .share .. | .fault .. => true
  | .alloc .. | .free .. | .access .. | .send .. | .recv .. | .grant .. | .quarantine ..
    | .endCtx c | .spawn .. | .join .. | .switchDomain .. | .clockRead .. | .crypto ..
    | .wrap .. | .lockAcquire .. | .lockRelease .. | .ask .. | .ctEq .. | .protect ..
    | .lockWait .. | .tick .. | .touch .. | .spec .. | .noise .. | .writeBack .. | .glitch ..
    | .preempt .. | .allocFail .. | .devWrite .. | .drainDev .. | .flushDev .. => false

/-- Application congruence to the canonical form, second half of the step constructors. -/
theorem apply_canon_a2a {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = true) (htick : ∀ c d rd, t ≠ .tick c d rd) :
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
  | devWrite c via ev => dsimp only [quarterB] at hq; cases hq
  | drainDev l => dsimp only [quarterB] at hq; cases hq
  | flushDev c loc gen => dsimp only [quarterB] at hq; cases hq
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact (Bool.false_ne_true hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          dsimp only [hshapeLab, hdevPending, hdevCache, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | (rw [hshapeLab])
            | exact List.Perm.refl _
            | assumption
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | (rw [hshapeLab])
                | (apply List.Perm.map <;> first | assumption | exact List.Perm.of_eq (congrFun hheld _)))
            | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
            | ((try simp only [State.keeps, State.inDurable, ← hdom, ← hcells, ← hdurRegion]);
                apply List.Perm.filter <;> assumption)
            | (apply List.Perm.map <;> assumption)
            | (apply upd_congr <;> first
                | rfl
                | assumption
                | (simp only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hheld, ← hdom, ← hticket, ← hdurRegion,
                    ← hreceived, ← harchElapsed, newestReceived]; first | rfl | assumption))
            | (simp only [hacquiredAt, hacquiredDom, harchElapsed, hdom] <;> rfl)
            | (simpa only [hkeeps, ← hword, ← hdevPending, ← hdevCache])
            | (simpa only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hdurable, ← hheld, ← hdom, ← hstartDom, ← hended,
                ← hstarted, ← helapsed, ← hlocks, ← hlockRank, ← hacquiredAt, ← hacquiredDom,
                ← hnextTicket, ← hserving, ← hticket, ← hdurRegion, ← hcreator, ← hspawner,
                ← hreceived, ← hprompted, ← hasked, ← haskedBy, ← hmarked, hkeeps])
            | ((try simp only [hkeeps]); (try split) <;> (try split) <;> (try dsimp only [↓reduceIte]) <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | (rw [hshapeLab])
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | assumption
                    | (rw [hshapeLab])
                    | (simp only [← hword, ← hdevPending, ← hdevCache, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (rw [hshapeLab, hdevPending, hdevCache])))


theorem apply_canon_a2b {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = false) (htick : ∀ c d rd, t ≠ .tick c d rd) :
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
    refine ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, ?_, hnonces, hkeysUsed, hkeysOnce, ?_, ?_, ?_, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, ?_, hdevCache⟩
    · simp only [Step.apply, List.map_append, List.map_cons, List.map_nil]
      exact List.Perm.append hevents (List.Perm.refl _)
    · exact List.Perm.cons _ hwritten
    · exact List.Perm.cons _ hdirty
    · by_cases hl : 0 < ev.label <;> simp only [Step.apply, hl, ↓reduceIte, hdom] <;>
        first | exact hsecret | exact List.Perm.cons _ hsecret
    · show (c, ev.loc, ev.value) :: s.devPending = (c, ev.loc, ev.value) :: s'.devPending
      rw [hdevPending]
  | drainDev l =>
    show coreEquivState ((Step.drainDev l).apply s) ((Step.drainDev l).apply s')
    refine ⟨hcells, ?_, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces, hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, ?_, hsince, hrevoked, hshared, hforced, hshapeLab, ?_, hdevCache⟩
    · show (fun x => if x = l then (s.devPending.find? (fun p => p.2.1 = l)).elim (s.word x) (fun p => p.2.2) else s.word x) =
        (fun x => if x = l then (s'.devPending.find? (fun p => p.2.1 = l)).elim (s'.word x) (fun p => p.2.2) else s'.word x)
      rw [hdevPending, hword]
    · cases hf : s.devPending.find? (fun p => p.2.1 = l) with
      | none =>
        have hf' : s'.devPending.find? (fun p => p.2.1 = l) = none := by
          rw [← hdevPending]; exact hf
        simp only [Step.apply, hf, hf']
        exact hbypass
      | some p0 =>
        obtain ⟨c1, l1, v1⟩ := p0
        have hf' : s'.devPending.find? (fun p => p.2.1 = l) = some (c1, l1, v1) := by
          rw [← hdevPending]; exact hf
        simp only [Step.apply, hf, hf', hword]
        exact List.Perm.cons _ hbypass
    · show s.devPending.filter (fun p => p.2.1 ≠ l) = s'.devPending.filter (fun p => p.2.1 ≠ l)
      rw [hdevPending]
  | flushDev c loc gen =>
    show coreEquivState ((Step.flushDev c loc gen).apply s) ((Step.flushDev c loc gen).apply s')
    refine ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces, hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, ?_⟩
    show s.devCache.filter (fun e => !(e.1 = loc ∧ e.2.1 = gen)) =
      s'.devCache.filter (fun e => !(e.1 = loc ∧ e.2.1 = gen))
    rw [hdevCache]
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          dsimp only [hshapeLab, hdevPending, hdevCache, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | (rw [hshapeLab])
            | exact List.Perm.refl _
            | assumption
                  | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | (rw [hshapeLab])
                | (apply List.Perm.map <;> first | assumption | exact List.Perm.of_eq (congrFun hheld _)))
            | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
            | ((try simp only [State.keeps, State.inDurable, ← hdom, ← hcells, ← hdurRegion]);
                apply List.Perm.filter <;> assumption)
            | (apply List.Perm.map <;> assumption)
            | (apply upd_congr <;> first
                | rfl
                | assumption
                | (simp only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hheld, ← hdom, ← hticket, ← hdurRegion,
                    ← hreceived, ← harchElapsed, newestReceived]; first | rfl | assumption))
            | (simp only [hacquiredAt, hacquiredDom, harchElapsed, hdom] <;> rfl)
            | (simpa only [hkeeps, ← hword, ← hdevPending, ← hdevCache])
            | (simpa only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hdurable, ← hheld, ← hdom, ← hstartDom, ← hended,
                ← hstarted, ← helapsed, ← hlocks, ← hlockRank, ← hacquiredAt, ← hacquiredDom,
                ← hnextTicket, ← hserving, ← hticket, ← hdurRegion, ← hcreator, ← hspawner,
                ← hreceived, ← hprompted, ← hasked, ← haskedBy, ← hmarked, hkeeps])
            | ((try simp only [hkeeps]); (try split) <;> (try split) <;> (try dsimp only [↓reduceIte]) <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | (rw [hshapeLab])
                | (apply List.Perm.append <;> first
                    | rfl
                    | (exact True.intro)
                    | exact List.Perm.refl _
                    | assumption
                    | (rw [hshapeLab])
                    | (simp only [← hword, ← hdevPending, ← hdevCache, ← hcells]; exact List.Perm.refl _))
                | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                | (apply List.Perm.filter <;> assumption) | (rw [hshapeLab, hdevPending, hdevCache])))

/-- Application congruence at a canonical step, first half: the same canonical step applied to
    core-equivalent states. -/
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
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            dsimp only [hshapeLab, hdevPending, hdevCache, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons, List.map_nil] <;>
            first
              | rfl
              | (exact True.intro)
              | exact List.Perm.refl _
              | assumption
              | (rw [hshapeLab])
                      | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | (rw [hshapeLab])
                | (apply List.Perm.map <;> first | assumption | exact List.Perm.of_eq (congrFun hheld _)))
              | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
              | ((try simp only [State.keeps, State.inDurable, ← hdom, ← hcells, ← hdurRegion]);
                  apply List.Perm.filter <;> assumption)
              | (apply List.Perm.map <;> assumption)
              | (apply upd_congr <;> first
                  | rfl
                  | assumption
                  | (simp only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hheld, ← hdom, ← hticket, ← hdurRegion,
                      ← hreceived, ← harchElapsed, newestReceived]; first | rfl | assumption))
              | (simp only [hacquiredAt, hacquiredDom, harchElapsed, hdom] <;> rfl)
              | (simpa only [hkeeps, ← hword, ← hdevPending, ← hdevCache])
              | (simpa only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hdurable, ← hheld, ← hdom, ← hstartDom, ← hended,
                  ← hstarted, ← helapsed, ← hlocks, ← hlockRank, ← hacquiredAt, ← hacquiredDom,
                  ← hnextTicket, ← hserving, ← hticket, ← hdurRegion, ← hcreator, ← hspawner,
                  ← hreceived, ← hprompted, ← hasked, ← haskedBy, ← hmarked, hkeeps])
              | ((try simp only [hkeeps]); (try split) <;> (try split) <;> (try dsimp only [↓reduceIte]) <;> first
                  | rfl
                  | (exact True.intro)
                  | exact List.Perm.refl _
                  | assumption
                  | (rw [hshapeLab])
                  | (apply List.Perm.append <;> first
                      | rfl
                      | (exact True.intro)
                      | exact List.Perm.refl _
                      | assumption
                      | (rw [hshapeLab])
                      | (simp only [← hword, ← hdevPending, ← hdevCache, ← hcells]; exact List.Perm.refl _))
                  | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                  | (apply List.Perm.filter <;> assumption) | (rw [hshapeLab, hdevPending, hdevCache])))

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
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact (Bool.false_ne_true hq).elim)
      | (apply apply_access_coreEquiv hcore <;> rfl)
      | (cases hnorm;
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            dsimp only [hshapeLab, hdevPending, hdevCache, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons, List.map_nil] <;>
            first
              | rfl
              | (exact True.intro)
              | exact List.Perm.refl _
              | assumption
              | (rw [hshapeLab])
                      | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | (rw [hshapeLab])
                | (apply List.Perm.map <;> first | assumption | exact List.Perm.of_eq (congrFun hheld _)))
              | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
              | ((try simp only [State.keeps, State.inDurable, ← hdom, ← hcells, ← hdurRegion]);
                  apply List.Perm.filter <;> assumption)
              | (apply List.Perm.map <;> assumption)
              | (apply upd_congr <;> first
                  | rfl
                  | assumption
                  | (simp only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hheld, ← hdom, ← hticket, ← hdurRegion,
                      ← hreceived, ← harchElapsed, newestReceived]; first | rfl | assumption))
              | (simp only [hacquiredAt, hacquiredDom, harchElapsed, hdom] <;> rfl)
              | (simpa only [hkeeps, ← hword, ← hdevPending, ← hdevCache])
              | (simpa only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hdurable, ← hheld, ← hdom, ← hstartDom, ← hended,
                  ← hstarted, ← helapsed, ← hlocks, ← hlockRank, ← hacquiredAt, ← hacquiredDom,
                  ← hnextTicket, ← hserving, ← hticket, ← hdurRegion, ← hcreator, ← hspawner,
                  ← hreceived, ← hprompted, ← hasked, ← haskedBy, ← hmarked, hkeeps])
              | ((try simp only [hkeeps]); (try split) <;> (try split) <;> (try dsimp only [↓reduceIte]) <;> first
                  | rfl
                  | (exact True.intro)
                  | exact List.Perm.refl _
                  | assumption
                  | (rw [hshapeLab])
                  | (apply List.Perm.append <;> first
                      | rfl
                      | (exact True.intro)
                      | exact List.Perm.refl _
                      | assumption
                      | (rw [hshapeLab])
                      | (simp only [← hword, ← hdevPending, ← hdevCache, ← hcells]; exact List.Perm.refl _))
                  | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                  | (apply List.Perm.filter <;> assumption) | (rw [hshapeLab, hdevPending, hdevCache])))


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
    refine ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, ?_, hnonces, hkeysUsed, hkeysOnce, ?_, ?_, ?_, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, ?_, hdevCache⟩
    · simp only [Step.apply, List.map_append, List.map_cons, List.map_nil]
      exact List.Perm.append hevents (List.Perm.refl _)
    · exact List.Perm.cons _ hwritten
    · exact List.Perm.cons _ hdirty
    · by_cases hl : 0 < ev.label <;> simp only [Step.apply, hl, ↓reduceIte, hdom] <;>
        first | exact hsecret | exact List.Perm.cons _ hsecret
    · show (c, ev.loc, ev.value) :: s.devPending = (c, ev.loc, ev.value) :: s'.devPending
      rw [hdevPending]
  | drainDev l =>
    show coreEquivState ((Step.drainDev l).apply s) ((Step.drainDev l).apply s')
    refine ⟨hcells, ?_, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces, hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, ?_, hsince, hrevoked, hshared, hforced, hshapeLab, ?_, hdevCache⟩
    · show (fun x => if x = l then (s.devPending.find? (fun p => p.2.1 = l)).elim (s.word x) (fun p => p.2.2) else s.word x) =
        (fun x => if x = l then (s'.devPending.find? (fun p => p.2.1 = l)).elim (s'.word x) (fun p => p.2.2) else s'.word x)
      rw [hdevPending, hword]
    · cases hf : s.devPending.find? (fun p => p.2.1 = l) with
      | none =>
        have hf' : s'.devPending.find? (fun p => p.2.1 = l) = none := by
          rw [← hdevPending]; exact hf
        simp only [Step.apply, hf, hf']
        exact hbypass
      | some p0 =>
        obtain ⟨c1, l1, v1⟩ := p0
        have hf' : s'.devPending.find? (fun p => p.2.1 = l) = some (c1, l1, v1) := by
          rw [← hdevPending]; exact hf
        simp only [Step.apply, hf, hf', hword]
        exact List.Perm.cons _ hbypass
    · show s.devPending.filter (fun p => p.2.1 ≠ l) = s'.devPending.filter (fun p => p.2.1 ≠ l)
      rw [hdevPending]
  | flushDev c loc gen =>
    show coreEquivState ((Step.flushDev c loc gen).apply s) ((Step.flushDev c loc gen).apply s')
    refine ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces, hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, ?_⟩
    show s.devCache.filter (fun e => !(e.1 = loc ∧ e.2.1 = gen)) =
      s'.devCache.filter (fun e => !(e.1 = loc ∧ e.2.1 = gen))
    rw [hdevCache]
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact ((by decide : ¬(true = false)) hq).elim)
      | (apply apply_access_coreEquiv hcore <;> rfl)
      | (cases hnorm;
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            dsimp only [hshapeLab, hdevPending, hdevCache, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons, List.map_nil] <;>
            first
              | rfl
              | (exact True.intro)
              | exact List.Perm.refl _
              | assumption
              | (rw [hshapeLab])
                      | (apply List.Perm.append <;> first
                | rfl
                | (exact True.intro)
                | exact List.Perm.refl _
                | assumption
                | (rw [hshapeLab])
                | (apply List.Perm.map <;> first | assumption | exact List.Perm.of_eq (congrFun hheld _)))
              | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
              | ((try simp only [State.keeps, State.inDurable, ← hdom, ← hcells, ← hdurRegion]);
                  apply List.Perm.filter <;> assumption)
              | (apply List.Perm.map <;> assumption)
              | (apply upd_congr <;> first
                  | rfl
                  | assumption
                  | (simp only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hheld, ← hdom, ← hticket, ← hdurRegion,
                      ← hreceived, ← harchElapsed, newestReceived]; first | rfl | assumption))
              | (simp only [hacquiredAt, hacquiredDom, harchElapsed, hdom] <;> rfl)
              | (simpa only [hkeeps, ← hword, ← hdevPending, ← hdevCache])
              | (simpa only [← hcells, ← hword, ← hdevPending, ← hdevCache, ← hdurable, ← hheld, ← hdom, ← hstartDom, ← hended,
                  ← hstarted, ← helapsed, ← hlocks, ← hlockRank, ← hacquiredAt, ← hacquiredDom,
                  ← hnextTicket, ← hserving, ← hticket, ← hdurRegion, ← hcreator, ← hspawner,
                  ← hreceived, ← hprompted, ← hasked, ← haskedBy, ← hmarked, hkeeps])
              | ((try simp only [hkeeps]); (try split) <;> (try split) <;> (try dsimp only [↓reduceIte]) <;> first
                  | rfl
                  | (exact True.intro)
                  | exact List.Perm.refl _
                  | assumption
                  | (rw [hshapeLab])
                  | (apply List.Perm.append <;> first
                      | rfl
                      | (exact True.intro)
                      | exact List.Perm.refl _
                      | assumption
                      | (rw [hshapeLab])
                      | (simp only [← hword, ← hdevPending, ← hdevCache, ← hcells]; exact List.Perm.refl _))
                  | ((try simp only [← hword, ← hdevPending, ← hdevCache, ← hdom, ← hcells]); apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
                  | (apply List.Perm.filter <;> assumption) | (rw [hshapeLab, hdevPending, hdevCache])))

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
