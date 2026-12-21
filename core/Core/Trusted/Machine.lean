module

public import Core.Trusted.Ref.MachineBaseB

@[expose] public section

namespace Gabbro.Core.Ref

/-- Drop the first (newest) pending device write at `l`, keeping every other entry. -/
def dropFirstPendingAt (l : Loc) : List (Ctx × Cap × Event) → List (Ctx × Cap × Event)
  | [] => []
  | p :: ps => if p.2.2.loc = l then ps else p :: dropFirstPendingAt l ps

/-- Drop the first occurrence of the named pending device write, keeping every other entry. -/
def dropFirstPending (t : Ctx × Cap × Event) : List (Ctx × Cap × Event) → List (Ctx × Cap × Event)
  | [] => []
  | p :: ps => if decide (p.1 = t.1 ∧ p.2.1 = t.2.1) && p.2.2.same t.2.2 then ps
      else p :: dropFirstPending t ps

  /-- The state after one step. `alloc` zeroes a new cell's words in memory and durable contents
    (only a recreated durable cell kept by `State.keeps` keeps its contents, and a secret there is
    still owed its erasure); without row 31, `allocFresh` leaves the earlier owner's free contents,
    labelled top where read unwritten. An erasure, a non-keeping creation covering a word and a
    fault writing zero discharge every secret written there; an erasure clears durable contents too. -/
def Step.apply (s : State) : Step → State
  | .alloc c base size label kind purpose dur layout exec shape =>
      let gen : Nat := (s.cells base).elim 0 fun cell => cell.gen + 1
      let keep : Bool := s.keeps c base size label kind exec
      ({ s with
        shapeLab := s.shapeLab ||| shape
        cells := upd s.cells base (some
          { size := size, owner := s.dom c, gen := gen, label := label, kind := kind, purpose := purpose,
            state := .live, layout := layout, exec := exec })
        sinceStart := base :: s.sinceStart
        creator := fun l g => if l = base ∧ g = gen then c else s.creator l g
        bypass := if keep then s.bypass else
          (List.range size).map (fun k => (c, base + k, s.word (base + k), false)) ++ s.bypass
        word := fun l => if keep = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l
        durable := fun l => if keep = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l
        dirty := s.dirty.filter fun p => keep || !decide (base ≤ p.1 ∧ p.1 < base + size)
        secretWrites := s.secretWrites.filter fun p => keep || !decide (base ≤ p.2.1 ∧ p.2.1 < base + size)
        written := s.written.filter fun p => keep || !decide (base ≤ p.2 ∧ p.2 < base + size)
        freshFree := s.freshFree.filter fun l => keep || !decide (base ≤ l ∧ l < base + size)
        capCtxs := c :: s.capCtxs
        held := upd s.held c ({ loc := base, gen := gen, write := true } :: s.held c) })
  | .allocFresh c base size label kind purpose dur layout exec shape content =>
      let gen : Nat := (s.cells base).elim 0 fun cell => cell.gen + 1
      let keep : Bool := s.keeps c base size label kind exec
      ({ s with
        shapeLab := s.shapeLab ||| shape
        cells := upd s.cells base (some
          { size := size, owner := s.dom c, gen := gen, label := label, kind := kind, purpose := purpose,
            state := .live, layout := layout, exec := exec })
        sinceStart := base :: s.sinceStart
        creator := fun l g => if l = base ∧ g = gen then c else s.creator l g
        bypass := if keep then s.bypass else
          (List.range size).map (fun k => (c, base + k, s.word (base + k), false)) ++ s.bypass
        word := fun l => if keep = false ∧ base ≤ l ∧ l < base + size then content l else s.word l
        durable := fun l => if keep = false ∧ base ≤ l ∧ l < base + size then content l else s.durable l
        dirty := s.dirty.filter fun p => keep || !decide (base ≤ p.1 ∧ p.1 < base + size)
        freshFree := if keep then s.freshFree.filter fun l => !(base ≤ l ∧ l < base + size) else
          (List.range size).map (fun k => base + k) ++
            s.freshFree.filter fun l => !(base ≤ l ∧ l < base + size)
        capCtxs := c :: s.capCtxs
        held := upd s.held c ({ loc := base, gen := gen, write := true } :: s.held c) })
  | .free c via dur shape =>
      ({ s with
        shapeLab := s.shapeLab ||| shape
        cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .freed })
        devCache := (match s.cells via.loc with
          | some cell => if cell.gen = via.gen then s.staleEntries via cell.size ++ s.devCache else s.devCache
          | none => s.devCache)
        held := upd s.held c ((s.held c).filter fun x => x ≠ via) })
  | .access c via ev _ dur =>
      ({ s with
        events := s.events ++ [ev]
        bypass := if ev.kind.writes then (c, ev.loc, s.word ev.loc, false) :: s.bypass else s.bypass
        secretWrites := if ev.kind.writes && decide (0 < ev.label) then
            (s.dom c, ev.loc, via.loc, via.gen) :: s.secretWrites else s.secretWrites
        word := if ev.kind.writes then upd s.word ev.loc ev.value else s.word
        dirty := if ev.kind.writes then (ev.loc, ev.value) :: s.dirty else s.dirty
        freshFree := if ev.kind.writes then s.freshFree.filter fun l => decide (l ≠ ev.loc) else s.freshFree
        written := if ev.kind.writes then (c, ev.loc) :: s.written else s.written })
  | .send .. => s
  | .recv c m =>
      { s with received := s.received ++ [(c, m)],
               prompted := if (c, m.qid) ∈ s.askedBy then s.prompted ++ [(c, m)] else s.prompted }
  | .grant c d cap _ shape =>
      { s with shapeLab := s.shapeLab ||| shape,
               capCtxs := d :: c :: s.capCtxs,
               devCache := s.loseEntries c cap ++ s.devCache,
               held := upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d (cap :: s.held d),
               sharedCells := cap.loc :: s.sharedCells }
  | .quarantine c via shp =>
      { s with
        shapeLab := s.shapeLab ||| shp
        cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined })
        devCache := (match s.cells via.loc with
          | some cell => if cell.gen = via.gen then s.staleEntries via cell.size ++ s.devCache else s.devCache
          | none => s.devCache)
        held := upd s.held c ((s.held c).filter fun x => x ≠ via) }
  | .endCtx c shp =>
      { s with
        shapeLab := s.shapeLab ||| shp
        ended := upd s.ended c true
        held := upd s.held c []
        devCache := (s.held c).flatMap (s.loseEntries c) ++ s.devCache }
  | .spawn c c' d =>
      { s with
        dom := upd s.dom c' d
        started := upd s.started c' true
        startDom := upd s.startDom c' d
        spawner := upd s.spawner c' (some c) }
  | .join .. => s
  | .switchDomain c d shp =>
      { s with
        shapeLab := s.shapeLab ||| shp
        dom := upd s.dom c d
        held := upd s.held c []
        devCache := (s.held c).flatMap (s.loseEntries c) ++ s.devCache }
  | .clockRead .. => s
  | .crypto c key nonce _ _ dur =>
      ({ s with
        noncesSeen := match nonce with
          | none => s.noncesSeen
          | some n => ((key.loc, key.gen), s.word n) :: s.noncesSeen
        keysUsed := (key.loc, key.gen) :: s.keysUsed
        keysOnce := match nonce with
          | none => (key.loc, key.gen) :: s.keysOnce
          | some _ => s.keysOnce })
  | .wrap .. => s
  | .lockAcquire c l rank =>
      { s with
        locks := upd s.locks l (some (c, rank))
        lockRank := upd s.lockRank l (some rank)
        acquiredAt := upd s.acquiredAt l (s.archElapsed (s.dom c))
        acquiredDom := upd s.acquiredDom l (s.dom c)
        serving := upd s.serving l (s.serving l + 1)
        ticket := upd s.ticket c (upd (s.ticket c) l none) }
  | .lockWait c l =>
      { s with
        ticket := upd s.ticket c (upd (s.ticket c) l (some (s.nextTicket l)))
        nextTicket := upd s.nextTicket l (s.nextTicket l + 1) }
  | .lockRelease c l =>
      { s with
        locks := fun l' => if l' = l ∧ (s.locks l).map Prod.fst = some c then none else s.locks l' }
  | .ask c qid => { s with asked := s.asked ++ [qid], askedBy := s.askedBy ++ [(c, qid)] }
  | .ctEq .. => s
  | .protect c via shp =>
      { s with shapeLab := s.shapeLab ||| shp,
               held := upd s.held c ((s.held c).map fun cap =>
          if cap.loc = via.loc ∧ cap.gen = via.gen then { cap with write := false } else cap) }
  | .fence c _ => { s with bypass := s.bypass.map fun p => if p.1 = c then (p.1, p.2.1, p.2.2.1, true) else p }
  | .revoke c via shp =>
      { s with
        shapeLab := s.shapeLab ||| shp
        revoked := (via.loc, via.gen) :: s.revoked
        devCache := (match s.cells via.loc with
          | some cell => if cell.gen = via.gen then s.staleEntries via cell.size ++ s.devCache else s.devCache
          | none => s.devCache)
        held := upd s.held c ((s.held c).filter fun x => x ≠ via)
        cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined }) }
  | .erase c via =>
      let size : Nat := (s.cells via.loc).elim 1 fun cell => cell.size
      { s with
        bypass := (List.range size).map (fun k => (c, via.loc + k, s.word (via.loc + k), false)) ++ s.bypass
        word := fun l => if via.loc ≤ l ∧ l < via.loc + size then 0 else s.word l
        durable := fun l => if via.loc ≤ l ∧ l < via.loc + size then 0 else s.durable l
        dirty := s.dirty.filter fun p => !decide (via.loc ≤ p.1 ∧ p.1 < via.loc + size)
        freshFree := s.freshFree.filter fun l => !decide (via.loc ≤ l ∧ l < via.loc + size)
        written := s.written.filter fun p => !decide (via.loc ≤ p.2 ∧ p.2 < via.loc + size)
        secretWrites := s.secretWrites.filter fun p => !decide (via.loc ≤ p.2.1 ∧ p.2.1 < via.loc + size) }
  | .mark _ p => { s with marked := s.marked ++ [p] }
  | .require .. => s
  | .persist c via =>
      let size : Nat := (s.cells via.loc).elim 1 fun cell => cell.size
      { s with
        durable := fun l => if via.loc ≤ l ∧ l < via.loc + size then s.word l else s.durable l
        dirty := s.dirty.filter fun p => !decide (via.loc ≤ p.1 ∧ p.1 < via.loc + size) }
  | .crash =>
      { s with
        cells := fun l => (s.cells l).map fun cell => { cell with state := .freed }
        held := fun _ => []
        written := s.written.filter fun p => s.inDurable p.2
        secretWrites := s.secretWrites.filter fun w => s.inDurable w.2.1
        word := s.durable
        dirty := []
        devPending := []
        devCache := []
        locks := fun _ => none
        serving := s.nextTicket
        ticket := fun _ _ => none
        dom := s.startDom
        started := fun c => decide (c = 0)
        asked := []
        received := []
        prompted := []
        askedBy := []
        marked := []
        ended := fun _ => false
        spawner := fun _ => none
        freshFree := []
        aliases := []
        forced := []
        sinceStart := [] }
  | .crashWarm =>
      { s with
        cells := fun l => (s.cells l).map fun cell => { cell with state := .freed }
        held := fun _ => []
        written := s.written.filter fun p => s.inDurable p.2
        secretWrites := s.secretWrites.filter fun w => s.inDurable w.2.1
        word := s.durable
        dirty := []
        locks := fun _ => none
        serving := s.nextTicket
        ticket := fun _ _ => none
        dom := s.startDom
        started := fun c => decide (c = 0)
        asked := []
        received := []
        prompted := []
        askedBy := []
        marked := []
        ended := fun _ => false
        spawner := fun _ => none
        freshFree := []
        aliases := []
        forced := []
        sinceStart := [] }
  | .clause .. => s
  | .share c d cap shape =>
      { s with
        shapeLab := s.shapeLab ||| shape
        capCtxs := d :: c :: s.capCtxs
        held := upd s.held d (cap :: s.held d)
        sharedCells := cap.loc :: s.sharedCells }
  | .fault l v =>
      { s with
        word := upd s.word l v
        durable := upd s.durable l v
        freshFree := s.freshFree.filter fun x => decide (x ≠ l)
        dirty := s.dirty.filter fun p => !decide (p.1 = l)
        secretWrites := if v = 0 then s.secretWrites.filter fun p => !decide (p.2.1 = l) else s.secretWrites
        written := if v = 0 then s.written.filter fun p => !decide (p.2 = l) else s.written }
  | .tick c dur _ => { s.charge c dur with
      archElapsed := upd s.archElapsed (s.dom c) (s.archElapsed (s.dom c) + dur) }
  | .touch .. => s
  | .spec c _ _ _ _ _ durSum => s.charge c durSum
  | .noise .. => s
  | .writeBack l =>
      { s with durable := upd s.durable l (s.word l), dirty := s.dirty.filter fun p => !decide (p.1 = l) }
  | .glitch .. => s
  | .preempt c c' shp =>
      { s with shapeLab := s.shapeLab ||| shp, ended := upd s.ended c' true,
               capCtxs := c :: c' :: s.capCtxs,
               held := upd (upd s.held c (s.held c ++ s.held c')) c' [],
               sharedCells := (s.held c').map Cap.loc ++ s.sharedCells, forced := c' :: s.forced }
  | .devWrite c via ev =>
      ({ s with
        events := s.events ++ [ev]
        secretWrites := if decide (0 < ev.label) then
            (s.dom c, ev.loc, via.loc, via.gen) :: s.secretWrites else s.secretWrites
        devPending := (c, via, ev) :: s.devPending
        written := (c, ev.loc) :: s.written })
  | .drainDev l =>
      { s with
        events := (s.devPending.find? (fun p => p.2.2.loc = l)).elim s.events
          (fun p => s.events ++ [{ p.2.2 with loc := l, ctx := p.1, rf := none }]),
        word := fun x => if x = l then
          (s.devPending.find? (fun p => p.2.2.loc = l)).elim (s.word x) (fun p => p.2.2.value) else s.word x,
        bypass := (s.devPending.find? (fun p => p.2.2.loc = l)).elim s.bypass
          (fun p => (p.1, l, s.word l, false) :: s.bypass),
        dirty := (s.devPending.find? (fun p => p.2.2.loc = l)).elim s.dirty
          (fun p => (l, p.2.2.value) :: s.dirty),
        freshFree := (s.devPending.find? (fun p => p.2.2.loc = l)).elim s.freshFree
          (fun _ => s.freshFree.filter fun x => decide (x ≠ l)),
        devPending := dropFirstPendingAt l s.devPending }
  | .drainDevTo c via ev v =>
      { s with
        events := s.events ++ [{ ev with value := v, ctx := c, rf := none }],
        word := upd s.word ev.loc v,
        bypass := (c, ev.loc, s.word ev.loc, false) :: s.bypass,
        dirty := (ev.loc, v) :: s.dirty,
        freshFree := s.freshFree.filter fun x => decide (x ≠ ev.loc),
        devPending := dropFirstPending (c, via, ev) s.devPending }
  | .flushDev c loc gen =>
      { s with devCache := s.devCache.filter fun e => !(e.1 = c ∧ e.2.1 = loc ∧ e.2.2.1 = gen) }
  | .allocFail .. => s
  | .clockJump .. => s
  | .resetDev d =>
      let devCell : Loc → Bool := fun l => (List.range (l + 1)).any fun b => match s.cells b with
        | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
        | none => false
      { s with
        word := fun l => if devCell l then 0 else s.word l
        durable := fun l => if devCell l then 0 else s.durable l
        freshFree := s.freshFree.filter fun l => !devCell l
        dirty := s.dirty.filter fun p => !devCell p.1
        held := upd s.held d []
        devPending := [] }
  | .undRead .. => s
  | .undWrite l v =>
      { s with
        word := upd s.word l v
        durable := upd s.durable l v
        dirty := s.dirty.filter fun p => !decide (p.1 = l) }
  | .undReg .. => s
  | .undRegRead .. => s
  | .aliasPage virt phys size => { s with aliases := (virt, phys, size) :: s.aliases }
  | .physObsCF .. => s
  | .hwFlip .. => s
  | .fork .. => s
  | .glitchPc .. => s
  | .copyOut l => { s with copies := s.copies ++ [(l, s.word l)] }
  | .physObs l => { s with physSeen := s.physSeen ++ [(l, s.word l)] }
  | .restore snap =>
      { s with
        cells := snap.cells
        word := snap.word
        held := snap.held
        dom := snap.dom
        ended := snap.ended
        elapsed := snap.elapsed
        noncesSeen := snap.noncesSeen
        keysUsed := snap.keysUsed
        keysOnce := snap.keysOnce
        locks := snap.locks
        asked := snap.asked
        marked := snap.marked
        durable := snap.durable
        dirty := snap.dirty
        received := snap.received
        prompted := snap.prompted
        askedBy := snap.askedBy
        lockRank := snap.lockRank
        secretWrites := snap.secretWrites
        written := snap.written
        started := snap.started
        acquiredAt := snap.acquiredAt
        acquiredDom := snap.acquiredDom
        sharedCells := snap.sharedCells
        startDom := snap.startDom
        nextTicket := snap.nextTicket
        serving := snap.serving
        ticket := snap.ticket
        bypass := snap.bypass
        sinceStart := snap.sinceStart
        revoked := snap.revoked
        creator := snap.creator
        spawner := snap.spawner
        forced := snap.forced
        durRegion := snap.durRegion
        shapeLab := snap.shapeLab
        archElapsed := snap.archElapsed
        freshFree := snap.freshFree
        aliases := snap.aliases
        regOf := snap.regOf }

/-- A run is a list of steps. -/
abbrev Run := List Step

/-- The state after a run, applying its steps from the left. -/
def State.after (s : State) (steps : Run) : State := steps.foldl Step.apply s

/-- `P` holds at every step of the run, on the state before the step. -/
def AllSteps (init : State) (steps : Run) (P : State → Step → Prop) : Prop :=
  ∀ k st, steps[k]? = some st → P (init.after (steps.take k)) st

/-- Program order: same context, earlier index. -/
def Po (es : List Event) (i j : Nat) : Prop :=
  i < j ∧ ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ a.ctx = b.ctx

/-- Synchronises-with: a releasing write read by an acquiring read. -/
def Sw (es : List Event) (i j : Nat) : Prop :=
  ∃ w r, es[i]? = some w ∧ es[j]? = some r ∧ r.rf = some i ∧
    w.kind.writes = true ∧ w.order.releases = true ∧ r.order.acquires = true

/-- Happens-before: the transitive closure of program order and synchronises-with. -/
inductive HB (es : List Event) : Nat → Nat → Prop
  | po {i j} : Po es i j → HB es i j
  | sw {i j} : Sw es i j → HB es i j
  | trans {i j k} : HB es i j → HB es j k → HB es i k

/-- Two events of different contexts conflict on an address when one writes it. -/
def Conflict (a b : Event) : Prop :=
  a.loc = b.loc ∧ a.ctx ≠ b.ctx ∧ (a.kind.writes = true ∨ b.kind.writes = true)

/-- A data race: conflicting events, one non-atomic, unordered by happens-before. -/
def Race (es : List Event) (i j : Nat) : Prop :=
  ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ Conflict a b ∧
    (a.order.atomic = false ∨ b.order.atomic = false) ∧ ¬ HB es i j ∧ ¬ HB es j i

end Gabbro.Core.Ref
