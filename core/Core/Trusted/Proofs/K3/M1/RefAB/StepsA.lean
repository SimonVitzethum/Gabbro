module

public import Core.Trusted.Proofs.K3.M1.RefAB.WellFormed
public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A step constructions for the list refuters: from a state whose context `0`
  stands at an instruction, one acting step (the successor's control and reference
  state read off), one environment step, the branch-join fields of a control with no
  branch open, and the fields a tick, a touch and the other steps the refuter bodies
  use leave unchanged or set, each by `rfl` on the step's defining match.
-/

/-- Closing the branch labels of a control with none open changes no field but the
    (empty) branch list, and its label is `0`. -/
theorem ctl_atJoin_fields {l : Ctl} (hl : l.ctl = []) (code : Code) :
    (l.atJoin code).pc = l.pc ∧ (∀ r, (l.atJoin code).reg r = l.reg r) ∧
    (∀ r, (l.atJoin code).lab r = l.lab r) ∧ (∀ r, (l.atJoin code).cap r = l.cap r) ∧
    (∀ r, (l.atJoin code).msg r = l.msg r) ∧ (∀ r, (l.atJoin code).rel r = l.rel r) ∧
    (∀ r, (l.atJoin code).capLab r = l.capLab r) ∧
    (∀ r, (l.atJoin code).msgLab r = l.msgLab r) ∧
    (∀ r, (l.atJoin code).taken r = l.taken r) ∧ (l.atJoin code).ctl = [] ∧
    (l.atJoin code).ctlLab = 0 := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · simp only [Ctl.atJoin, hl, List.filter_nil]
  · simp only [Ctl.ctlLab, Ctl.atJoin, hl, List.filter_nil, List.foldl_nil]

/-- A state whose context `0` has started, not ended and is no outside party is not
    final. -/
theorem not_codeFinal_of {decl : Decl} {u : CSys}
    (hstart : u.ref.started 0 = true) (hend : u.ref.ended 0 = false)
    (hout : decl.outside 0 = false) :
    ¬ CodeFinal decl u := by
  intro hfin
  have hended := hfin 0 hstart hout
  rw [hend] at hended
  cases hended

/-- One acting step of machine A, with the successor's control at the acting context
    and its reference state read off. -/
theorem act_from {M : CodeModel} {p : String} {h : Hw} {u : CSys} {c : Ctx}
    {instr : Instr} {r : Option Step} {l : Ctl}
    (hfin : ¬ CodeFinal (M.decl p) u) (hout : (M.decl p).outside c = false)
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code p).instr (u.ctl c).pc = some instr)
    (hexec : Exec h u.ref c ((u.ctl c).atJoin (M.code p))
      (h.dur instr (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) instr))
      u.wallTimeline instr r l) :
    ∃ v, CStep (M.code p) (M.decl p) h u
        (some (.act c r (visibleTo u.ref r)
          (h.dur instr (u.uarch (h.timingCell (u.ref.dom c)))
            (ctlView (u.ctl c) instr))
          (h.timingCell (u.ref.dom c))
          (h.touch (u.uarch (h.timingCell (u.ref.dom c))) instr
            (touchOf (u.ctl c) l instr)) instr.readsArrival)) v ∧
      v.ctl c = l ∧ (∀ c', c' ≠ c → v.ctl c' = u.ctl c') ∧
      v.ref = Step.apply (applyOpt u.ref r)
        (.tick c (h.dur instr (u.uarch (h.timingCell (u.ref.dom c)))
          (ctlView (u.ctl c) instr)) instr.readsArrival) :=
  ⟨_, CStep.act hfin hout hstart hend hinstr hexec, updAtSelf _ _ _,
    fun c' hc => updAtOther _ _ hc, rfl⟩

/-- One environment step of machine A, with the successor's reference state and
    control read off. -/
theorem env_from {M : CodeModel} {p : String} {h : Hw} {u : CSys} {r : Step}
    (hfin : ¬ CodeFinal (M.decl p) u ∨ r = .crash ∨ ∃ c m, r = .recv c m)
    (hout : OutsideStep (M.decl p) h h.confined h.faults h.crashes u.ref r) :
    ∃ v, CStep (M.code p) (M.decl p) h u (some (.env r)) v ∧
      v.ref = Step.apply u.ref r ∧ v.ctl = afterOutside (M.code p) r u.ctl ∧
      v.uarch = u.uarch :=
  ⟨_, CStep.env hfin hout, rfl, rfl, rfl⟩

/-- A touch changes no reference state. -/
theorem apply_touch (s : State) (c cell w : Nat) :
    Step.apply s (.touch c cell w) = s := rfl

/-- A tick charges the elapsed and architectural times only: every other field the
    refuter gadgets read is unchanged, except `elapsed` and `archElapsed`. -/
theorem apply_tick_fields (s : State) (c d : Nat) (rd : Bool) :
    (Step.apply s (.tick c d rd)).cells = s.cells ∧
    (Step.apply s (.tick c d rd)).held = s.held ∧
    (Step.apply s (.tick c d rd)).started = s.started ∧
    (Step.apply s (.tick c d rd)).ended = s.ended ∧
    (Step.apply s (.tick c d rd)).dom = s.dom ∧
    (Step.apply s (.tick c d rd)).word = s.word ∧
    (Step.apply s (.tick c d rd)).durable = s.durable ∧
    (Step.apply s (.tick c d rd)).askedBy = s.askedBy ∧
    (Step.apply s (.tick c d rd)).received = s.received ∧
    (Step.apply s (.tick c d rd)).prompted = s.prompted ∧
    (Step.apply s (.tick c d rd)).marked = s.marked ∧
    (Step.apply s (.tick c d rd)).locks = s.locks ∧
    (Step.apply s (.tick c d rd)).ticket = s.ticket ∧
    (Step.apply s (.tick c d rd)).serving = s.serving ∧
    (Step.apply s (.tick c d rd)).nextTicket = s.nextTicket ∧
    (Step.apply s (.tick c d rd)).sinceStart = s.sinceStart ∧
    (Step.apply s (.tick c d rd)).secretWrites = s.secretWrites ∧
    (Step.apply s (.tick c d rd)).written = s.written ∧
    (Step.apply s (.tick c d rd)).events = s.events ∧
    (Step.apply s (.tick c d rd)).elapsed =
      upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + d) ∧
    (Step.apply s (.tick c d rd)).archElapsed =
      upd s.archElapsed (s.dom c) (s.archElapsed (s.dom c) + d) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- The state after a tick and its touch. -/
theorem after_tick_touch (s : State) (c d cell w : Nat) (rd : Bool) :
    s.after [.tick c d rd, .touch c cell w] = Step.apply s (.tick c d rd) := by
  show Step.apply (Step.apply s (.tick c d rd)) (.touch c cell w) = _
  rw [apply_touch]

/-- An allocation records its cell live at its base, hands the handle to its context,
    remembers the base as allocated in this start, and names its creator. -/
theorem apply_alloc_fields (s : State) (c base size label : Nat) (kind : Kind)
    (purpose dur : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
    (Step.apply s (.alloc c base size label kind purpose dur layout exec)).cells =
      upd s.cells base (some
        { size := size, owner := s.dom c,
          gen := (s.cells base).elim 0 fun cell => cell.gen + 1, label := label,
          kind := kind, purpose := purpose, state := .live, layout := layout,
          exec := exec }) ∧
    (Step.apply s (.alloc c base size label kind purpose dur layout exec)).held =
      upd s.held c
        ({ loc := base, gen := (s.cells base).elim 0 fun cell => cell.gen + 1,
           write := true } :: s.held c) ∧
    (Step.apply s (.alloc c base size label kind purpose dur layout exec)).sinceStart =
      base :: s.sinceStart ∧
    (Step.apply s (.alloc c base size label kind purpose dur layout exec)).creator =
      fun l g => if l = base ∧ g = (s.cells base).elim 0 fun cell => cell.gen + 1
        then c else s.creator l g :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An ask records the question asked by its context. -/
theorem apply_ask_fields (s : State) (c q : Nat) :
    (Step.apply s (.ask c q)).askedBy = s.askedBy ++ [(c, q)] ∧
    (Step.apply s (.ask c q)).asked = s.asked ++ [q] :=
  ⟨rfl, rfl⟩

/-- A receive records the answer, prompted when the question was already asked. -/
theorem apply_recv_fields (s : State) (c : Ctx) (m : Msg) :
    (Step.apply s (.recv c m)).received = s.received ++ [(c, m)] :=
  ⟨rfl⟩

/-- A grant passes the handle to the receiver and marks the cell shared. -/
theorem apply_grant_fields (s : State) (c d : Ctx) (cap : Cap) (a : Option Msg) :
    (Step.apply s (.grant c d cap a)).held =
      upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d
        (cap :: s.held d) ∧
    (Step.apply s (.grant c d cap a)).sharedCells = cap.loc :: s.sharedCells :=
  ⟨rfl, rfl⟩

/-- A spawn starts its context in the named domain, by the spawning context. -/
theorem apply_spawn_fields (s : State) (c c' : Ctx) (d : Nat) :
    (Step.apply s (.spawn c c' d)).started = upd s.started c' true ∧
    (Step.apply s (.spawn c c' d)).dom = upd s.dom c' d ∧
    (Step.apply s (.spawn c c' d)).startDom = upd s.startDom c' d ∧
    (Step.apply s (.spawn c c' d)).spawner = upd s.spawner c' (some c) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A free marks the cell freed and drops the handle from its context. -/
theorem apply_free_fields (s : State) (c : Ctx) (via : Cap) (dur : Nat) :
    (Step.apply s (.free c via dur)).cells =
      upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with state := .freed }) ∧
    (Step.apply s (.free c via dur)).held =
      upd s.held c ((s.held c).filter fun x => x ≠ via) :=
  ⟨rfl, rfl⟩

/-- Waiting for a lock takes a ticket and advances the next ticket. -/
theorem apply_lockWait_fields (s : State) (c l : Nat) :
    (Step.apply s (.lockWait c l)).ticket =
      upd s.ticket c (upd (s.ticket c) l (some (s.nextTicket l))) ∧
    (Step.apply s (.lockWait c l)).nextTicket = upd s.nextTicket l (s.nextTicket l + 1) :=
  ⟨rfl, rfl⟩

/-- Acquiring a lock records its holder, rank and acquisition time, serves the next
    ticket and clears the acquirer's ticket. -/
theorem apply_lockAcquire_fields (s : State) (c l rank : Nat) :
    (Step.apply s (.lockAcquire c l rank)).locks = upd s.locks l (some (c, rank)) ∧
    (Step.apply s (.lockAcquire c l rank)).lockRank = upd s.lockRank l (some rank) ∧
    (Step.apply s (.lockAcquire c l rank)).serving =
      upd s.serving l (s.serving l + 1) ∧
    (Step.apply s (.lockAcquire c l rank)).ticket =
      upd s.ticket c (upd (s.ticket c) l none) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Ending a context ends it and drops its handles. -/
theorem apply_endCtx_fields (s : State) (c : Ctx) :
    (Step.apply s (.endCtx c)).ended = upd s.ended c true ∧
    (Step.apply s (.endCtx c)).held = upd s.held c [] :=
  ⟨rfl, rfl⟩

/-- Switching domain clears the context's handles and changes its domain. -/
theorem apply_switch_fields (s : State) (c : Ctx) (d : Nat) :
    (Step.apply s (.switchDomain c d)).dom = upd s.dom c d ∧
    (Step.apply s (.switchDomain c d)).held = upd s.held c [] :=
  ⟨rfl, rfl⟩

/-- A mark records the point. -/
theorem apply_mark (s : State) (c p : Nat) :
    (Step.apply s (.mark c p)).marked = s.marked ++ [p] := rfl

/-- The start control of a context: at its entry, every register empty. -/
theorem ctl_init_fields (code : Code) (c : Ctx) :
    (Ctl.init code c).pc = code.entry c ∧ (∀ r, (Ctl.init code c).reg r = 0) ∧
    (∀ r, (Ctl.init code c).cap r = noCap) ∧ (∀ r, (Ctl.init code c).msg r = none) ∧
    (∀ r, (Ctl.init code c).lab r = 0) ∧ (∀ r, (Ctl.init code c).rel r = false) ∧
    (∀ r, (Ctl.init code c).capLab r = 0) ∧ (∀ r, (Ctl.init code c).msgLab r = 0) ∧
    (∀ r, (Ctl.init code c).taken r = 0) ∧ (Ctl.init code c).ctl = [] :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

end Gabbro.Core.Goal.M1.RefAB
