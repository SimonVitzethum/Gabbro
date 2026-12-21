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
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  injection hproj with hc1 hc2 hloc hord hval hrf hw hty hlabel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [hshapeLab, Step.apply, List.map_append, List.map_cons, List.map_nil,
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
            | (apply List.singleton_perm_singleton.mpr; first | rfl | exact hproj | exact hproj.symm |
                simp only [hc1, hc2, hloc, hord, hval, hw, hty, hlabel]))
      | ((try simp only [hc, hloc, hval, hvia, ← hdom, ← hword]);
          apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
      | (rw [hfreshFree, hloc, hc2])
      | (apply upd_congr <;> first | rfl | assumption | exact hloc.symm | exact hval.symm)
      | (cases hw : ev.kind.writes <;>
          (try simp only [hw, hc2, hlabel, Bool.true_and, Bool.false_and, ↓reduceIte]) <;>
          (try split) <;>
          first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | assumption
            | (rw [hfreshFree, hloc, hc2])
            | (apply upd_congr <;> first | rfl | assumption | exact hloc.symm | exact hval.symm)
            | (simp only [List.map_append, List.map_cons, List.map_nil];
                apply List.Perm.append <;> first
                  | rfl
                  | (exact True.intro)
                  | exact List.Perm.refl _
                  | assumption
                  | (apply List.singleton_perm_singleton.mpr;
                      first | rfl | exact hproj | exact hproj.symm |
                        simp only [hc1, hc2, hloc, hord, hval, hw, hty, hlabel]))
            | ((try simp only [hc, hloc, hval, hvia, ← hdom, ← hword]);
                apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption))

/-- The canonical duration-free, reads-from-free form of a step: the step `Step.untimed` sees,
    with the same constructor, context, handles and authority. -/
def Step.ofUntimed : Step → Step
  | .alloc c base size label kind purpose dur layout exec shp => .alloc c base size label kind purpose 0 layout exec shp
  | .allocFail c size label kind purpose dur layout exec owner shp => .allocFail c size label kind purpose 0 layout exec owner shp
  | .free c via dur shp => .free c via 0 shp
  | .access c via ev auth dur => .access c via { ev with rf := none } auth 0
  | .crypto c key nonce purpose algo dur => .crypto c key nonce purpose algo 0
  | .ctEq c a b dur => .ctEq c a b 0
  | .tick c dur rd => .tick c 0 rd
  | .send c m channel released authBy => .send c m channel released authBy
  | .recv c m => .recv c m
  | .grant c d cap authBy shp => .grant c d cap authBy shp
  | .quarantine c via shp => .quarantine c via shp
  | .endCtx c shp => .endCtx c shp
  | .spawn c c' d => .spawn c c' d
  | .join c c' => .join c c'
  | .switchDomain c d shp => .switchDomain c d shp
  | .clockRead c observed => .clockRead c observed
  | .wrap c key dest => .wrap c key dest
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockRelease c l => .lockRelease c l
  | .ask c qid => .ask c qid
  | .protect c via shp => .protect c via shp
  | .fence c order => .fence c order
  | .revoke c via shp => .revoke c via shp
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
  | .preempt c c' shp => .preempt c c' shp
  | .devWrite c via ev => .devWrite c via ev
  | .drainDev l => .drainDev l
  | .drainDevTo c via ev v => .drainDevTo c via ev v
  | .flushDev c loc gen => .flushDev c loc gen
  | .undRead l => .undRead l
  | .undWrite l v => .undWrite l v
  | .undReg c pc r v cap npc => .undReg c pc r v cap npc
  | .copyOut l => .copyOut l
  | .physObs l => .physObs l
  | .restore snap => .restore snap
  | .clockJump c d => .clockJump c d
  | .resetDev d => .resetDev d
  | .allocFresh c base size label kind purpose dur layout exec shp content =>
      .allocFresh c base size label kind purpose 0 layout exec shp content
  | .crashWarm => .crashWarm
  | .undRegRead c r v => .undRegRead c r v | .aliasPage virt phys size => .aliasPage virt phys size | .physObsCF c pc nxt => .physObsCF c pc nxt
  | .hwFlip k v => .hwFlip k v | .fork snap => .fork snap | .glitchPc c pc r v cap npc => .glitchPc c pc r v cap npc
/-- The canonical form is fixed by `Step.untimed`, and `Step.untimed` of it is itself. -/
theorem untimed_ofUntimed_untimed (t : Step) :
    Step.untimed (Step.ofUntimed (Step.untimed t)) = Step.ofUntimed (Step.untimed t) := by
  cases t <;> rfl

/-- Whether a step is in the first half of the step constructors (proof splitting only). -/
def halfA : Step → Bool
  | .alloc .. | .free .. | .access .. | .send .. | .recv .. | .grant .. | .quarantine ..
    | .endCtx c shp | .spawn .. | .join .. | .switchDomain .. | .clockRead .. | .crypto ..
    | .wrap .. | .lockAcquire .. | .lockRelease .. | .ask .. | .ctEq .. | .protect .. => true
  | .fence .. | .revoke .. | .erase .. | .mark .. | .require .. | .persist .. | .crash
    | .clause .. | .share .. | .fault .. | .lockWait .. | .tick .. | .touch .. | .spec ..
    | .noise .. | .writeBack .. | .glitch .. | .preempt .. | .allocFail .. | .devWrite ..
    | .drainDev .. | .drainDevTo .. | .flushDev .. | .undRead .. | .undWrite .. | .undReg ..
    | .copyOut .. | .physObs .. | .restore .. | .clockJump .. | .resetDev ..
    | .allocFresh .. | .crashWarm | .undRegRead .. | .aliasPage .. | .physObsCF .. | .hwFlip .. | .fork .. | .glitchPc .. => false

/-- The device translation cache after a step: an ending step (revocation, free, quarantine, leaving
    stale entries for the holders of its cell), a step losing a handle (grant away, end, domain
    change, leaving the loser's entry) and a flush change it, and those read only the cells, the
    held handles, the holder contexts and the cache itself, so core-equivalent states stay
    permutation-equivalent there under every step, canonical or not. -/
theorem apply_devCache_canon {s s' : State} (hcells : s.cells = s'.cells) (hheld : s.held = s'.held)
    (hdevCache : s.devCache.Perm s'.devCache) (hcapCtxs : s.capCtxs.Perm s'.capCtxs) (t : Step) :
    ((t.apply s).devCache).Perm (((Step.ofUntimed (Step.untimed t)).apply s').devCache) := by
  have hlef : ∀ c, s.loseEntries c = s'.loseEntries c := fun c => by
    funext cap
    unfold State.loseEntries
    rw [hcells, hheld]
  cases t <;> simp only [Step.apply, Step.untimed, Step.ofUntimed, State.charge, State.staleEntries, State.loseEntries, ← hcells, ← hheld] <;>
    first
      | exact hdevCache
      | exact List.Perm.refl _
      | exact List.Perm.filter _ hdevCache
      | (simp only [hlef, ← hheld]; exact List.Perm.append (List.Perm.refl _) hdevCache)
      | (split <;> try split_ifs <;> first
          | exact hdevCache
          | exact List.Perm.append (List.Perm.refl _) hdevCache
          | exact List.Perm.append (List.Perm.filterMap _ hcapCtxs) hdevCache)
  all_goals exact hdevCache

/-- The plain form of `apply_devCache_canon`. -/
theorem apply_devCache_self {s s' : State} (hcells : s.cells = s'.cells) (hheld : s.held = s'.held)
    (hdevCache : s.devCache.Perm s'.devCache) (hcapCtxs : s.capCtxs.Perm s'.capCtxs) (t : Step) :
    ((t.apply s).devCache).Perm ((t.apply s').devCache) := by
  have hlef : ∀ c, s.loseEntries c = s'.loseEntries c := fun c => by
    funext cap
    unfold State.loseEntries
    rw [hcells, hheld]
  cases t <;> simp only [Step.apply, State.charge, State.staleEntries, State.loseEntries, ← hcells, ← hheld] <;>
    first
      | exact hdevCache
      | exact List.Perm.refl _
      | exact List.Perm.filter _ hdevCache
      | (simp only [hlef, ← hheld]; exact List.Perm.append (List.Perm.refl _) hdevCache)
      | (try split <;> try split_ifs <;> first
          | exact hdevCache
          | exact List.Perm.append (List.Perm.refl _) hdevCache
          | exact List.Perm.append (List.Perm.filterMap _ hcapCtxs) hdevCache)
  all_goals exact hdevCache

theorem apply_capCtxs_canon {s s' : State} (hcapCtxs : s.capCtxs.Perm s'.capCtxs) (t : Step) :
    ((t.apply s).capCtxs).Perm (((Step.ofUntimed (Step.untimed t)).apply s').capCtxs) := by
  cases t <;> simp only [Step.apply, Step.untimed, Step.ofUntimed, State.charge] <;>
    first
      | exact hcapCtxs
      | exact List.Perm.refl _
      | exact List.Perm.cons _ haliases | exact haliases | exact List.Perm.cons _ hcapCtxs
      | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
      | exact List.Perm.filter _ hcapCtxs

theorem apply_capCtxs_self {s s' : State} (hcapCtxs : s.capCtxs.Perm s'.capCtxs) (t : Step) :
    ((t.apply s).capCtxs).Perm ((t.apply s').capCtxs) := by
  cases t <;> simp only [Step.apply, State.charge] <;>
    first
      | exact hcapCtxs
      | exact List.Perm.refl _
      | exact List.Perm.cons _ haliases | exact haliases | exact List.Perm.cons _ hcapCtxs
      | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
      | exact List.Perm.filter _ hcapCtxs

/-- The queued device writes after a step: only a device write (which queues) and a drain (which
    drops the drained location) change them, and both read only the queue itself. -/
theorem apply_devPending_canon {s s' : State} (hdevPending : s.devPending = s'.devPending) (t : Step) :
    (t.apply s).devPending = ((Step.ofUntimed (Step.untimed t)).apply s').devPending := by
  cases t <;> simp only [Step.apply, Step.untimed, Step.ofUntimed, State.charge, hdevPending]

/-- The plain form of `apply_devPending_canon`. -/
theorem apply_devPending_self {s s' : State} (hdevPending : s.devPending = s'.devPending) (t : Step) :
    (t.apply s).devPending = (t.apply s').devPending := by
  cases t <;> simp only [Step.apply, State.charge, hdevPending]

/-- A device write applied to equivalent states: the write is queued and recorded the same way in
    both, and every other field is unchanged or changed as the states already agree. -/
theorem apply_devWrite_coreEquiv {s s' : State} (h : coreEquivState s s') {c : Ctx} {via : Cap}
    {ev : Event} :
    coreEquivState ((Step.devWrite c via ev).apply s) ((Step.devWrite c via ev).apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  refine ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, ?_, hnonces, hkeysUsed, hkeysOnce, ?_, ?_, ?_, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, ?_, hdevCache, (by exact hfreshFree), hcapCtxs, haliases⟩
  · simp only [Step.apply, List.map_append, List.map_cons, List.map_nil]
    exact List.Perm.append hevents (List.Perm.refl _)
  · exact List.Perm.cons _ hwritten
  · exact hdirty
  · by_cases hl : 0 < ev.label <;> simp only [Step.apply, hl, ↓reduceIte, hdom] <;>
      first | exact hsecret | exact List.Perm.cons _ hsecret
  · show (c, via, ev) :: s.devPending = (c, via, ev) :: s'.devPending
    rw [hdevPending]

/-- A drain of the device queue applied to equivalent states: the drained word and the bypass
    entry are read off the same queue, and the queue loses the drained location in both. -/
theorem apply_drainDev_coreEquiv {s s' : State} (h : coreEquivState s s') {l : Loc} :
    coreEquivState ((Step.drainDev l).apply s) ((Step.drainDev l).apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  refine ⟨hcells, ?_, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, ?_, hnonces, hkeysUsed, hkeysOnce, hwritten, ?_, hsecret, ?_, hsince, hrevoked, hshared, hforced, hshapeLab, ?_, hdevCache, (by simp only [Step.apply, hfreshFree, hdevPending]), hcapCtxs, haliases⟩
  · show (fun x => if x = l then (s.devPending.find? (fun p => p.2.2.loc = l)).elim (s.word x) (fun p => p.2.2.value) else s.word x) =
      (fun x => if x = l then (s'.devPending.find? (fun p => p.2.2.loc = l)).elim (s'.word x) (fun p => p.2.2.value) else s'.word x)
    rw [hdevPending, hword]
  · cases hf : s.devPending.find? (fun p => p.2.2.loc = l) with
    | none =>
      have hf' : s'.devPending.find? (fun p => p.2.2.loc = l) = none := by
        rw [← hdevPending]; exact hf
      simp only [Step.apply, hf, hf', List.map_append, List.map_cons, List.map_nil]
      exact hevents
    | some p0 =>
      have hf' : s'.devPending.find? (fun p => p.2.2.loc = l) = some p0 := by
        rw [← hdevPending]; exact hf
      simp only [Step.apply, hf, hf']
      show ((s.events ++ [({ p0.2.2 with loc := l, ctx := p0.1, rf := none } : Event)]).map
          (fun ev => { ev with rf := none })).Perm
        ((s'.events ++ [({ p0.2.2 with loc := l, ctx := p0.1, rf := none } : Event)]).map
          (fun ev => { ev with rf := none }))
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact List.Perm.append hevents (List.Perm.refl _)
  · cases hf : s.devPending.find? (fun p => p.2.2.loc = l) with
    | none =>
      have hf' : s'.devPending.find? (fun p => p.2.2.loc = l) = none := by
        rw [← hdevPending]; exact hf
      simp only [Step.apply, hf, hf']
      exact hdirty
    | some p0 =>
      have hf' : s'.devPending.find? (fun p => p.2.2.loc = l) = some p0 := by
        rw [← hdevPending]; exact hf
      simp only [Step.apply, hf, hf']
      exact List.Perm.cons _ hdirty
  · cases hf : s.devPending.find? (fun p => p.2.2.loc = l) with
    | none =>
      have hf' : s'.devPending.find? (fun p => p.2.2.loc = l) = none := by
        rw [← hdevPending]; exact hf
      simp only [Step.apply, hf, hf']
      exact hbypass
    | some p0 =>
      obtain ⟨c1, via1, e1⟩ := p0
      have hf' : s'.devPending.find? (fun p => p.2.2.loc = l) = some (c1, via1, e1) := by
        rw [← hdevPending]; exact hf
      simp only [Step.apply, hf, hf', hword]
      exact List.Perm.cons _ hbypass
  · show s.devPending.filter (fun p => p.2.2.loc ≠ l) = s'.devPending.filter (fun p => p.2.2.loc ≠ l)
    rw [hdevPending]

/-- A landed drain applied to equivalent states: the landed word, bypass and dirty entries are
    read off the same step, and the queue loses the drained location in both. -/
theorem apply_drainDevTo_coreEquiv {s s' : State} (h : coreEquivState s s') {c : Ctx} {via : Cap}
    {ev : Event} {v : Nat} :
    coreEquivState ((Step.drainDevTo c via ev v).apply s) ((Step.drainDevTo c via ev v).apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  refine ⟨hcells, ?_, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, ?_, hnonces, hkeysUsed, hkeysOnce, hwritten, ?_, hsecret, ?_, hsince, hrevoked, hshared, hforced, hshapeLab, ?_, hdevCache, (by simp only [Step.apply, hfreshFree]), hcapCtxs, haliases⟩
  · show upd s.word ev.loc v = upd s'.word ev.loc v
    rw [hword]
  · simp only [Step.apply, List.map_append, List.map_cons, List.map_nil]
    exact List.Perm.append hevents (List.Perm.refl _)
  · exact List.Perm.cons _ hdirty
  · show ((c, ev.loc, s.word ev.loc, false) :: s.bypass).Perm
      ((c, ev.loc, s'.word ev.loc, false) :: s'.bypass)
    rw [hword]
    exact List.Perm.cons _ hbypass
  · show s.devPending.filter (fun p => p.2.2.loc ≠ ev.loc) =
      s'.devPending.filter (fun p => p.2.2.loc ≠ ev.loc)
    rw [hdevPending]

/-- A flush of the device translation cache applied to equivalent states: both caches lose the
    flushed entry. -/
theorem apply_flushDev_coreEquiv {s s' : State} (h : coreEquivState s s') {c : Ctx} {loc gen : Nat} :
    coreEquivState ((Step.flushDev c loc gen).apply s) ((Step.flushDev c loc gen).apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  refine ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces, hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, ?_, (by exact hfreshFree), hcapCtxs, haliases⟩
  exact List.Perm.filter _ hdevCache

/-- A protection applied to equivalent states: both held lists map the protected handle to its
    read-only copy in the protector's list, and both shape labels gain the protection's shape. -/
theorem apply_protect_coreEquiv {s s' : State} (h : coreEquivState s s') {c : Ctx} {via : Cap} {shp : Label} :
    coreEquivState ((Step.protect c via shp).apply s) ((Step.protect c via shp).apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  refine ⟨hcells, hword, hdurable, ?_, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks, hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator, hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces, hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, ?_, hdevPending, hdevCache, (by exact hfreshFree), hcapCtxs, haliases⟩
  · funext k
    by_cases hk : k = c
    · subst hk
      simp only [Step.apply, upd, if_pos rfl]
      rw [hheld]
    · simp only [Step.apply, upd, hk, if_false]
      exact congrFun hheld k
  · dsimp only [Step.apply]
    rw [hshapeLab]

/-- Application congruence to the canonical form, first half of the step constructors: durations,
    reads-from indices and authorities do not change the core-equivalent result. -/
theorem apply_canon_a1 {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = true) (htick : ∀ c d rd, t ≠ .tick c d rd) :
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
      | (dsimp only [halfA] at hh; exact (Bool.false_ne_true hh).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_canon hdevPending _, apply_devCache_canon hcells hheld hdevCache hcapCtxs _, ?_, apply_capCtxs_canon hcapCtxs _, ?_⟩ <;>
          dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | exact ⟨True.intro, True.intro⟩
            | exact List.Perm.refl _
            | exact List.Perm.cons _ haliases | exact haliases | exact List.Perm.cons _ hcapCtxs
            | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
            | assumption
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

/-- Whether a step is in the first ten of the second half of the step constructors (proof splitting only). -/
def quarterB : Step → Bool
  | .fence .. | .revoke .. | .erase .. | .mark .. | .require .. | .persist .. | .crash
    | .clause .. | .share .. | .fault .. => true
  | .alloc .. | .free .. | .access .. | .send .. | .recv .. | .grant .. | .quarantine ..
    | .endCtx c shp | .spawn .. | .join .. | .switchDomain .. | .clockRead .. | .crypto ..
    | .wrap .. | .lockAcquire .. | .lockRelease .. | .ask .. | .ctEq .. | .protect ..
    | .lockWait .. | .tick .. | .touch .. | .spec .. | .noise .. | .writeBack .. | .glitch ..
    | .preempt .. | .allocFail .. | .devWrite .. | .drainDev .. | .drainDevTo .. | .flushDev ..
    | .undRead .. | .undWrite .. | .undReg .. | .copyOut .. | .physObs .. | .restore ..
    | .clockJump .. | .resetDev .. | .allocFresh .. | .crashWarm | .undRegRead .. | .aliasPage .. | .physObsCF .. | .hwFlip .. | .fork .. | .glitchPc .. => false

/-- Whether a step is a wait, tick or touch step (proof splitting only). -/
def fourthD : Step → Bool
  | .lockWait .. | .tick .. | .touch .. => true
  | .alloc .. | .free .. | .access .. | .send .. | .recv .. | .grant .. | .quarantine ..
    | .endCtx c shp | .spawn .. | .join .. | .switchDomain .. | .clockRead .. | .crypto ..
    | .wrap .. | .lockAcquire .. | .lockRelease .. | .ask .. | .ctEq .. | .protect ..
    | .fence .. | .revoke .. | .erase .. | .mark .. | .require .. | .persist .. | .crash
    | .clause .. | .share .. | .fault .. | .spec .. | .noise .. | .writeBack .. | .glitch ..
    | .preempt .. | .allocFail .. | .devWrite .. | .drainDev .. | .drainDevTo .. | .flushDev ..
    | .undRead .. | .undWrite .. | .undReg .. | .copyOut .. | .physObs .. | .restore ..
    | .clockJump .. | .resetDev .. | .allocFresh .. | .crashWarm | .undRegRead .. | .aliasPage .. | .physObsCF .. | .hwFlip .. | .fork .. | .glitchPc .. => false

/-- Whether a step is a timing or hardware step of the second half (proof splitting only). -/
def thirdC : Step → Bool
  | .lockWait .. | .tick .. | .touch .. | .spec .. | .noise .. | .writeBack .. => true
  | .alloc .. | .free .. | .access .. | .send .. | .recv .. | .grant .. | .quarantine ..
    | .endCtx c shp | .spawn .. | .join .. | .switchDomain .. | .clockRead .. | .crypto ..
    | .wrap .. | .lockAcquire .. | .lockRelease .. | .ask .. | .ctEq .. | .protect ..
    | .fence .. | .revoke .. | .erase .. | .mark .. | .require .. | .persist .. | .crash
    | .clause .. | .share .. | .fault .. | .glitch .. | .preempt .. | .allocFail ..
    | .devWrite .. | .drainDev .. | .drainDevTo .. | .flushDev .. | .undRead .. | .undWrite .. | .undReg ..
    | .copyOut .. | .physObs .. | .restore .. | .clockJump .. | .resetDev ..
    | .allocFresh .. | .crashWarm | .undRegRead .. | .aliasPage .. | .physObsCF .. | .hwFlip .. | .fork .. | .glitchPc .. => false

/-- Application congruence to the canonical form, second half of the step constructors. -/
theorem apply_canon_a2a {s s' : State} (h : coreEquivState s s') {t : Step}
    (hh : halfA t = false) (hq : quarterB t = true) (htick : ∀ c d rd, t ≠ .tick c d rd) :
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
  | devWrite c via ev => dsimp only [quarterB] at hq; cases hq
  | drainDev l => dsimp only [quarterB] at hq; cases hq
  | drainDevTo c via ev v => dsimp only [quarterB] at hq; cases hq
  | flushDev c loc gen => dsimp only [quarterB] at hq; cases hq
  | _ =>
    first
      | (dsimp only [quarterB] at hq; exact (Bool.false_ne_true hq).elim)
      | exact (htick _ _ _ rfl).elim
      | (dsimp only [Step.untimed, Step.ofUntimed]; exact apply_access_coreEquiv hcore rfl rfl rfl)
      | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_devPending_canon hdevPending _, apply_devCache_canon hcells hheld hdevCache hcapCtxs _, ?_, apply_capCtxs_canon hcapCtxs _, ?_⟩ <;>
          dsimp only [hshapeLab, ← hcells, Step.apply, Step.untimed, Step.ofUntimed, State.charge, List.map_append, List.map_cons,
            List.map_nil] <;>
          first
            | rfl
            | (exact True.intro)
            | exact ⟨True.intro, True.intro⟩
            | exact List.Perm.refl _
            | exact List.Perm.cons _ haliases | exact haliases | exact List.Perm.cons _ hcapCtxs
            | exact List.Perm.cons _ (List.Perm.cons _ hcapCtxs)
            | assumption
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

end Gabbro.Core.IdealRun
