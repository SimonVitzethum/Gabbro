module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.WellFormed
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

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

/-- Closing the branch labels of any control changes no field but the branch list:
    address, registers, labels, handles, messages, release flags and taken entries
    stay as they are. -/
theorem ctl_atJoin_fields_gen {l : Ctl} (code : Code) :
    (l.atJoin code).pc = l.pc ∧ (∀ r, (l.atJoin code).reg r = l.reg r) ∧
    (∀ r, (l.atJoin code).lab r = l.lab r) ∧ (∀ r, (l.atJoin code).cap r = l.cap r) ∧
    (∀ r, (l.atJoin code).msg r = l.msg r) ∧ (∀ r, (l.atJoin code).rel r = l.rel r) ∧
    (∀ r, (l.atJoin code).capLab r = l.capLab r) ∧
    (∀ r, (l.atJoin code).msgLab r = l.msgLab r) ∧
    (∀ r, (l.atJoin code).taken r = l.taken r) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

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

/-- One taken branch step of machine A from a control with no branch open: the
    successor stands at the branch target with the branch's label open, every other
    field as the joined control had it, and the reference state charged with the tick. -/
theorem branch_act {M : CodeModel} {p : String} {h : Hw} {u : CSys} {entry st tgt : Nat}
    (hout0 : (M.decl p).outside 0 = false)
    (hfin : ¬ CodeFinal (M.decl p) u)
    (hstart : u.ref.started 0 = true) (hend : u.ref.ended 0 = false)
    (hpc : (u.ctl 0).pc = entry) (hctl : (u.ctl 0).ctl = [])
    (hinstr : (M.code p).instr entry = some (.branch st tgt))
    (hreg : ((u.ctl 0).atJoin (M.code p)).reg st ≠ 0) :
    ∃ v, CStep (M.code p) (M.decl p) h u
        (some (.act 0 none (visibleTo u.ref none)
          (h.dur (.branch st tgt) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.branch st tgt)))
          (h.timingCell (u.ref.dom 0))
          (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.branch st tgt)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code p)).branched st tgt)
              (.branch st tgt))) (Instr.branch st tgt).readsArrival)) v ∧
      (v.ctl 0).pc = tgt ∧
      (v.ctl 0).ctl = [(((u.ctl 0).atJoin (M.code p)).lab st ||| 0, entry)] ∧
      (∀ r, (v.ctl 0).reg r = ((u.ctl 0).atJoin (M.code p)).reg r) ∧
      (∀ r, (v.ctl 0).lab r = ((u.ctl 0).atJoin (M.code p)).lab r) ∧
      (∀ r, (v.ctl 0).cap r = ((u.ctl 0).atJoin (M.code p)).cap r) ∧
      (∀ r, (v.ctl 0).msg r = ((u.ctl 0).atJoin (M.code p)).msg r) ∧
      (∀ r, (v.ctl 0).capLab r = ((u.ctl 0).atJoin (M.code p)).capLab r) ∧
      (∀ r, (v.ctl 0).msgLab r = ((u.ctl 0).atJoin (M.code p)).msgLab r) ∧
      (∀ r, (v.ctl 0).rel r = ((u.ctl 0).atJoin (M.code p)).rel r) ∧
      (∀ r, (v.ctl 0).taken r = ((u.ctl 0).atJoin (M.code p)).taken r) ∧
      v.ref = Step.apply (applyOpt u.ref none)
        (.tick 0 (h.dur (.branch st tgt) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.branch st tgt))) (Instr.branch st tgt).readsArrival) := by
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p))
      (h.dur (.branch st tgt) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.branch st tgt)))
      u.wallTimeline (.branch st tgt) none
      (((u.ctl 0).atJoin (M.code p)).branched st tgt) :=
    Exec.branchTaken st tgt hreg
  obtain ⟨v, hstep, hvctl, -, href⟩ := act_from (M := M) (p := p) (h := h)
    (u := u) (c := 0) (instr := .branch st tgt) (r := none)
    (l := (((u.ctl 0).atJoin (M.code p)).branched st tgt))
    hfin hout0 hstart hend (by rw [hpc]; exact hinstr) hexec
  refine ⟨v, hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, href⟩
  · rw [hvctl]
    rfl
  · rw [hvctl]
    show ((((u.ctl 0).atJoin (M.code p)).branched st tgt).ctl) =
      [(((u.ctl 0).atJoin (M.code p)).lab st ||| 0, entry)]
    simp only [Ctl.branched, Ctl.atJoin, hctl, List.filter_nil, List.find?_nil,
      Option.map_none, Option.getD_none, List.filter_nil]
    rw [hpc]
  · intro r
    rw [hvctl]
    rfl
  · intro r
    rw [hvctl]
    rfl
  · intro r
    rw [hvctl]
    rfl
  · intro r
    rw [hvctl]
    rfl
  · intro r
    rw [hvctl]
    rfl
  · intro r
    rw [hvctl]
    rfl
  · intro r
    rw [hvctl]
    rfl
  · intro r
    rw [hvctl]
    rfl

/-- One environment step of machine A, with the successor's reference state and
control read off. -/
theorem env_from {M : CodeModel} {p : String} {h : Hw} {u : CSys} {r : Step}
    (hfin : ¬ CodeFinal (M.decl p) u ∨ r = .crash ∨ ∃ c m, r = .recv c m)
    (hout : OutsideStep (M.decl p) h h.confined h.faults h.crashes u.ref r) :
    ∃ v, CStep (M.code p) (M.decl p) h u (some (.env r)) v ∧
      v.ref = Step.apply u.ref r ∧ v.ctl = afterOutside (M.code p) r u.ctl ∧
      v.uarch = u.uarch :=
  ⟨_, CStep.env hout, rfl, rfl, rfl⟩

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
    (purpose dur : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) (shp : Nat) :
    (Step.apply s (.alloc c base size label kind purpose dur layout exec shp)).cells =
      upd s.cells base (some
        { size := size, owner := s.dom c,
          gen := (s.cells base).elim 0 fun cell => cell.gen + 1, label := label,
          kind := kind, purpose := purpose, state := .live, layout := layout,
          exec := exec }) ∧
    (Step.apply s (.alloc c base size label kind purpose dur layout exec shp)).held =
      upd s.held c
        ({ loc := base, gen := (s.cells base).elim 0 fun cell => cell.gen + 1,
           write := true } :: s.held c) ∧
    (Step.apply s (.alloc c base size label kind purpose dur layout exec shp)).sinceStart =
      base :: s.sinceStart ∧
    (Step.apply s (.alloc c base size label kind purpose dur layout exec shp)).creator =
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
  rfl

/-- A grant passes the handle to the receiver and marks the cell shared. -/
theorem apply_grant_fields (s : State) (c d : Ctx) (cap : Cap) (a : Option Msg) (shp : Nat) :
    (Step.apply s (.grant c d cap a shp)).held =
      upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d
        (cap :: s.held d) ∧
    (Step.apply s (.grant c d cap a shp)).sharedCells = cap.loc :: s.sharedCells :=
  ⟨rfl, rfl⟩

/-- A spawn starts its context in the named domain, by the spawning context. -/
theorem apply_spawn_fields (s : State) (c c' : Ctx) (d : Nat) :
    (Step.apply s (.spawn c c' d)).started = upd s.started c' true ∧
    (Step.apply s (.spawn c c' d)).dom = upd s.dom c' d ∧
    (Step.apply s (.spawn c c' d)).startDom = upd s.startDom c' d ∧
    (Step.apply s (.spawn c c' d)).spawner = upd s.spawner c' (some c) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A free marks the cell freed and drops the handle from its context. -/
theorem apply_free_fields (s : State) (c : Ctx) (via : Cap) (dur shp : Nat) :
    (Step.apply s (.free c via dur shp)).cells =
      upd s.cells via.loc ((s.cells via.loc).map fun cell => { cell with state := .freed }) ∧
    (Step.apply s (.free c via dur shp)).held =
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

/-- The control of context `0` at the start is its initial control. -/
theorem init_ctl_zero {M : CodeModel} {p : String} :
    (M.init p).ctl 0 = Ctl.init (M.code p) 0 := rfl

/-- The reference state at the start is the empty state in the program's starting
    domains and durable region: no cell, word, handle, question, answer, mark, lock
    or charge. -/
theorem init_ref_fields {M : CodeModel} {p : String} :
    (M.init p).ref.cells = (fun _ => none) ∧ (M.init p).ref.word = (fun _ => 0) ∧
    (M.init p).ref.held = (fun _ => []) ∧ (M.init p).ref.dom = M.initDom p ∧
    (M.init p).ref.started = (fun c => decide (c = 0)) ∧
    (M.init p).ref.ended = (fun _ => false) ∧
    (M.init p).ref.events = [] ∧ (M.init p).ref.elapsed = (fun _ => 0) ∧
    (M.init p).ref.askedBy = [] ∧ (M.init p).ref.received = [] ∧
    (M.init p).ref.prompted = [] ∧ (M.init p).ref.marked = [] ∧
    (M.init p).ref.durable = (fun _ => 0) ∧ (M.init p).ref.locks = (fun _ => none) ∧
    (M.init p).ref.lockRank = (fun _ => none) ∧ (M.init p).ref.ticket = (fun _ _ => none) ∧
    (M.init p).ref.serving = (fun _ => 0) ∧ (M.init p).ref.nextTicket = (fun _ => 0) ∧
    (M.init p).ref.sinceStart = [] ∧ (M.init p).ref.secretWrites = [] ∧
    (M.init p).ref.written = [] ∧ (M.init p).ref.archElapsed = (fun _ => 0) ∧
    (M.init p).ref.durRegion = durableOfText p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The fields of the start control of context `0` under branch joining: at its entry,
    registers, labels, handles and messages empty. -/
theorem init_atJoin_fields {M : CodeModel} {p : String} (r : Reg) :
    (((M.init p).ctl 0).atJoin (M.code p)).pc = (M.code p).entry 0 ∧
    (((M.init p).ctl 0).atJoin (M.code p)).reg r = 0 ∧
    (((M.init p).ctl 0).atJoin (M.code p)).cap r = noCap ∧
    (((M.init p).ctl 0).atJoin (M.code p)).msg r = none ∧
    (((M.init p).ctl 0).atJoin (M.code p)).lab r = 0 ∧
    (((M.init p).ctl 0).atJoin (M.code p)).rel r = false ∧
    (((M.init p).ctl 0).atJoin (M.code p)).capLab r = 0 ∧
    (((M.init p).ctl 0).atJoin (M.code p)).msgLab r = 0 ∧
    (((M.init p).ctl 0).atJoin (M.code p)).ctlLab = 0 ∧
    (((M.init p).ctl 0).atJoin (M.code p)).ctl = [] := by
  have hctl : (Ctl.init (M.code p) 0).ctl = [] :=
    (ctl_init_fields (M.code p) 0).2.2.2.2.2.2.2.2.2
  have haj := ctl_atJoin_fields hctl (M.code p)
  refine ⟨?_, (haj.2.1 r).trans ((ctl_init_fields (M.code p) 0).2.1 r),
    (haj.2.2.2.1 r).trans ((ctl_init_fields (M.code p) 0).2.2.1 r),
    (haj.2.2.2.2.1 r).trans ((ctl_init_fields (M.code p) 0).2.2.2.1 r),
    (haj.2.2.1 r).trans ((ctl_init_fields (M.code p) 0).2.2.2.2.1 r),
    (haj.2.2.2.2.2.1 r).trans ((ctl_init_fields (M.code p) 0).2.2.2.2.2.1 r),
    (haj.2.2.2.2.2.2.1 r).trans ((ctl_init_fields (M.code p) 0).2.2.2.2.2.2.1 r),
    (haj.2.2.2.2.2.2.2.1 r).trans ((ctl_init_fields (M.code p) 0).2.2.2.2.2.2.2.1 r),
    haj.2.2.2.2.2.2.2.2.2.2, haj.2.2.2.2.2.2.2.2.2.1⟩
  exact haj.1

/-- The declarations of a printed text with empty header are well formed when no body
    line reads as a declaration. -/
theorem declsWellFormed_printNil {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ([] : List DeclLine).length + ss.length ≠ 0)
    (h54 : ∀ s ∈ ss, declareLine (joinWords (printStmt s)) = false) :
    DeclsWellFormed (printTextOf [] ss) := by
  refine declsWellFormed_printTextOf (fun d hd => absurd hd List.not_mem_nil) hss hne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by exact List.nodup_nil) ?_ ?_ ?_ h54 <;>
    ((repeat intro) <;> simp_all only [List.not_mem_nil, exists_false, false_or, or_false,
      false_implies] <;> omega)

/-- A printed text with empty header is well formed when its jump and branch targets
    land on body lines or at its end. -/
theorem wellFormed_printNil {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ([] : List DeclLine).length + ss.length ≠ 0)
    (hnoalloc : ss.all (fun s => match s with | .alloc .. => false | _ => true) = true)
    (htargets : ∀ t, (∃ s ∈ ss, s = .jump t ∨ ∃ r, s = .branch r t) →
      t < ss.length) :
    WellFormedText (printTextOf [] ss) := by
  refine wellFormedText_printTextOf (fun d hd => absurd hd List.not_mem_nil) hss hne
    (declsWellFormed_printNil hss hne fun s hs => declareLine_printStmt (hss s hs)) hnoalloc ?_ ?_
  · intro t ht
    exact ⟨Nat.zero_le t, by simpa only [List.length_nil, Nat.zero_add] using htargets t ht⟩
  · intro c l hl
    cases hl

/-- The selected rows of a printed text with empty header hold of the reference
    hardware (fault-free, blind host matching the default contract). -/
theorem rowsHold_printNil {M : CodeModel} (hE : M.elaborate = elaborateText)
    {ss : List Stmt} (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ([] : List DeclLine).length + ss.length ≠ 0)
    {h : Hw} (hplat : h.PlatformOk) (hblind : h.blindHost = false)
    (hholds : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 32, 18, 29] : List Nat), (catalogue i).holds h) :
    M.rowsHold (printTextOf [] ss) h := by
  refine rowsHold_of ?_ hplat ?_
  · intro i hi
    refine rowsOf_mem_cases hE (fun d hd => absurd hd List.not_mem_nil) hss hne
      hholds ?_ hi
    intro j hj
    rw [rowsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) hss hne] at hj
    obtain rfl : j = 29 := by
      simpa only [List.filterMap_nil, List.nil_append, List.append_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using hj
    exact hholds 29 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  · have hos : osOfText (printTextOf [] ss) = 0 := by
      rw [osOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) hss hne]
      rfl
    rw [hos, blind_osZero, hblind]

/-- Context `0` is no outside party of a printed text whose header declares none. -/
theorem outside_zero_printNil {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ([] : List DeclLine).length + ss.length ≠ 0) :
    (Decl.ofText (printTextOf [] ss)).outside 0 = false := by
  rw [decl_outside_printTextOf (fun d hd => absurd hd List.not_mem_nil) hss hne]
  rfl

/-- No device is declared by a printed text with empty header. -/
theorem devices_printNil {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ([] : List DeclLine).length + ss.length ≠ 0) :
    devicesOfText (printTextOf [] ss) = [] := by
  rw [devicesOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil) hss hne]
  rfl

/-- The first instruction of a printed text is a `const` into register `r` of value
    `n`: its acting step, the successor control there (address one past, the register
    set, all else still the start control's), and the start reference state charged
    with the tick. -/
theorem const_act_from_init {M : CodeModel} {p : String} {h : Hw}
    (hfin : ¬ CodeFinal (M.decl p) (M.init p)) (hout : (M.decl p).outside 0 = false)
    {entry r n : Nat}
    (hpc : ((M.init p).ctl 0).pc = entry)
    (hinstr : (M.code p).instr entry = some (.const r n)) :
    ∃ v cell w, CStep (M.code p) (M.decl p) h (M.init p)
        (some (.act 0 none false
          (h.dur (.const r n) ((M.init p).uarch (h.timingCell ((M.init p).ref.dom 0)))
            (ctlView ((M.init p).ctl 0) (.const r n))) cell w false)) v ∧
      (v.ctl 0).pc = entry + 1 ∧
      (∀ k, (v.ctl 0).reg k = if k = r then n % 2 ^ 64 else 0) ∧
      (∀ k, (v.ctl 0).cap k = noCap) ∧ (∀ k, (v.ctl 0).lab k = 0) ∧
      (∀ k, (v.ctl 0).msg k = none) ∧ (v.ctl 0).ctl = [] ∧
      v.ref = Step.apply (M.init p).ref
        (.tick 0 (h.dur (.const r n) ((M.init p).uarch (h.timingCell ((M.init p).ref.dom 0)))
          (ctlView ((M.init p).ctl 0) (.const r n))) false) := by
  have hexec : Exec h (M.init p).ref 0 (((M.init p).ctl 0).atJoin (M.code p))
      (h.dur (.const r n) ((M.init p).uarch (h.timingCell ((M.init p).ref.dom 0)))
        (ctlView ((M.init p).ctl 0) (.const r n)))
      (M.init p).wallTimeline (.const r n) none
      ((((M.init p).ctl 0).atJoin (M.code p)).set r n
        ((((M.init p).ctl 0).atJoin (M.code p)).ctlLab)).next :=
    Exec.const r n
  obtain ⟨v, hstep, hvctl, -, href⟩ := act_from (M := M) (p := p) (h := h)
    (u := M.init p) (c := 0) (instr := .const r n) (r := none)
    (l := ((((M.init p).ctl 0).atJoin (M.code p)).set r n
      ((((M.init p).ctl 0).atJoin (M.code p)).ctlLab)).next)
    hfin hout rfl rfl (by rw [hpc]; exact hinstr) hexec
  refine ⟨v, _, _, hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvctl]
    show (((M.init p).ctl 0).atJoin (M.code p)).pc + 1 = entry + 1
    rw [(init_atJoin_fields (M := M) (p := p) 0).1]
    exact congrArg (· + 1) hpc
  · intro k
    rw [hvctl]
    show upd (((M.init p).ctl 0).atJoin (M.code p)).reg r (n % 2 ^ 64) k =
      if k = r then n % 2 ^ 64 else 0
    by_cases hk : k = r
    · subst hk
      rw [updAtSelf]
      simp only [↓reduceIte]
    · rw [updAtOther _ _ hk, (init_atJoin_fields (M := M) (p := p) k).2.1]
      simp only [hk, ↓reduceIte]
  · intro k
    rw [hvctl]
    exact (init_atJoin_fields (M := M) (p := p) k).2.2.1
  · intro k
    rw [hvctl]
    show upd (((M.init p).ctl 0).atJoin (M.code p)).lab r
        ((((M.init p).ctl 0).atJoin (M.code p)).ctlLab) k = 0
    by_cases hk : k = r
    · subst hk
      rw [updAtSelf, (init_atJoin_fields (M := M) (p := p) 0).2.2.2.2.2.2.2.2.1]
    · rw [updAtOther _ _ hk]
      exact (init_atJoin_fields (M := M) (p := p) k).2.2.2.2.1
  · intro k
    rw [hvctl]
    exact (init_atJoin_fields (M := M) (p := p) k).2.2.2.1
  · rw [hvctl]
    exact (init_atJoin_fields (M := M) (p := p) 0).2.2.2.2.2.2.2.2.2
  · rw [href]
    rfl

end Gabbro.Core.Goal.M1.RefAB
