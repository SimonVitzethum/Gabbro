module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.Rows
public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A classification for the sending-loop family (assignment K3-W1b): every state
  reachable from the start of a family program keeps context `0` alone started and
  unended, at program counter `head`, `head + 1` or `head + 2`, with every register empty and zero;
  every step of `CStep C d h` from such a state (cpu faults off) is a send, a jump, an
  environment receive, crash, write-back or fault, a transient run, or noise -- no glitch,
  outside access, allocation, grant or share. The step classification (`cstep_f1_class`)
  is kept as its own lemma, and the reachable-state classification (`f1_a_class`) is
  proved from it by induction on `ReachesBy`. This is the `p0` classification
  (`RunsA.lean`) with the head address, send label and declared answer labels as
  parameters, and with a fault disjunct for `p_fault`, whose rows carry no row `3`.
-/

/-- The reference-state invariant of the states reachable at a family program: only
    context `0` is started, no context has ended, every domain is `0`, no cell exists, no
    durable region is held, nothing is asked, prompted or dirty, and every received answer
    is one for context `0` at the label `qlab` declares for its question with a word
    payload. Words and durable contents carry no clause: a fault step (possible only at
    `p_fault`) writes them arbitrarily and no step of the loop reads them. -/
def f1RefInv (qlab : Nat → Nat) (s : State) : Prop :=
  (∀ c, s.started c = decide (c = 0)) ∧ (∀ c, s.ended c = false) ∧
  (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  (∀ l, s.cells l = none) ∧
  s.durRegion = none ∧ s.asked = [] ∧ s.askedBy = [] ∧ s.prompted = [] ∧ s.dirty = [] ∧
  (∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = qlab p.2.qid ∧ p.2.payload < 2 ^ 64) ∧
  s.devPending = []

/-- The invariant of the states reachable at a family program: the reference invariant,
    context `0` at the head or after it, every other context at the head entry, and every
    control register empty and zero with no branch label open. -/
def f1AInv (head : Nat) (qlab : Nat → Nat) (u : CSys) : Prop :=
  f1RefInv qlab u.ref ∧ ((u.ctl 0).pc = head ∨ (u.ctl 0).pc = head + 1 ∨ (u.ctl 0).pc = head + 2) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = head) ∧
  ∀ c r, (u.ctl c).reg r = 0 ∧ (u.ctl c).lab r = 0 ∧ (u.ctl c).rel r = false ∧
    (u.ctl c).cap r = noCap ∧ (u.ctl c).msg r = none ∧ (u.ctl c).capLab r = 0 ∧
    (u.ctl c).msgLab r = 0 ∧ (u.ctl c).taken r = 0 ∧ (u.ctl c).ctl = []

/-- A reference step of a run at a family program: the send of context `0` (label `lbl`,
    channel `0`, no release, no authority), its tick or touch, a receive of context `0` at
    the declared label with a word payload, a crash, a write-back, a transient run of
    context `0`, noise, or a fault with a word value. -/
def f1AllowedStep (lbl ch : Nat) (qlab : Nat → Nat) (r : Step) : Prop :=
  r = .send 0 ⟨0, lbl, 0⟩ ch false none ∨ (∃ d rd, r = .tick 0 d rd) ∨
  (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨ (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  (∃ cell w, r = .noise cell w) ∨ ∃ l v, r = .fault l v ∧ v < 2 ^ 64

/-- An event of a step at a family program: the send or jump of context `0`, an environment
    receive of context `0` at the declared label with a word payload, a crash, a write-back,
    a transient run of context `0` standing at the head or after it, noise, or a fault. -/
def f1EvForm (head lbl ch : Nat) (qlab : Nat → Nat) (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨0, lbl, 0⟩ ch false none)) true d cell w false) ∧
    (u.ctl 0).pc = head + 1) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧ (u.ctl 0).pc = head) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧ (u.ctl 0).pc = head + 2) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧
    (pc = head ∨ pc = head + 1 ∨ pc = head + 2)) ∨
  (∃ cell w, e = some (.noise cell w)) ∨
  ∃ l v, e = some (.env (.fault l v)) ∧ v < 2 ^ 64

/-- The reference invariant at the start state of a family program: the start state of
    `M.init p` has context `0` alone started, in domain `0`, with no cell and no durable
    region, and no answer received. -/
theorem f1RefInv_init {M : CodeModel} {p : String} {qlab : Nat → Nat}
    (hdomains : ∀ c, domainsOfText p c = 0) (hdurable : durableOfText p = none) :
    f1RefInv qlab (M.init p).ref := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · intro c
    rfl
  · intro c
    rfl
  · intro c
    show domainsOfText p c = 0
    exact hdomains c
  · intro c
    show domainsOfText p c = 0
    exact hdomains c
  · intro l
    rfl
  · show durableOfText p = none
    exact hdurable
  · intro p hp
    cases hp

/-- The start state of `M.init p` keeps the invariant, when every context enters at
    `head`. -/
theorem f1AInv_init {M : CodeModel} {p : String} {head : Nat} {qlab : Nat → Nat}
    (hentry : ∀ c, (M.code p).entry c = head)
    (hdomains : ∀ c, domainsOfText p c = 0) (hdurable : durableOfText p = none) :
    f1AInv head qlab (M.init p) := by
  refine ⟨f1RefInv_init hdomains hdurable, Or.inl ?_, ?_, ?_⟩
  · show (Ctl.init (M.code p) 0).pc = head
    simp only [Ctl.init, hentry]
  · intro c _
    show (Ctl.init (M.code p) c).pc = head
    simp only [Ctl.init, hentry]
  · intro c r
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The context of a step from an invariant state which has started is `0`. -/
theorem f1_ctx_eq_zero {head : Nat} {qlab : Nat → Nat} {u : CSys} (hu : f1AInv head qlab u) {c : Ctx} (hst : u.ref.started c = true) :
    c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- A tick keeps the reference invariant: it charges the elapsed times only. -/
theorem f1RefInv_tick {qlab : Nat → Nat} {s : State} (hs : f1RefInv qlab s) (c : Ctx) (d : Nat) (rd : Bool) :
    f1RefInv qlab (Step.apply s (.tick c d rd)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- A transient run keeps the reference invariant: it charges the elapsed time only. -/
theorem f1RefInv_spec {qlab : Nat → Nat} {s : State} (hs : f1RefInv qlab s) (c : Ctx) (pc n cell w : Nat)
    (sc : List TChoice) (ds : Nat) :
    f1RefInv qlab (Step.apply s (.spec c pc n cell w sc ds)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- A receive of context `0` at label `0` with a word payload keeps the reference invariant
    when nothing was asked: the answer is recorded, nothing is prompted. -/
theorem f1RefInv_recv {qlab : Nat → Nat} {s : State} (hs : f1RefInv qlab s) {m : Msg}
    (hl : m.label = qlab m.qid)
    (hp : m.payload < 2 ^ 64) :
    f1RefInv qlab (Step.apply s (.recv 0 m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, ?_, h12⟩
  · show (if (0, m.qid) ∈ s.askedBy then s.prompted ++ [(0, m)] else s.prompted) = []
    rw [h8]
    simp only [List.not_mem_nil, ↓reduceIte]
    exact h9
  · intro p hp
    change p ∈ s.received ++ [(0, m)] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl
    · exact h11 p hp
    · exact ⟨rfl, hl, hp⟩

/-- A crash keeps the reference invariant: it restarts context `0` in its start domain, with
    no cell, the durable words (all `0`) as words, and no question, answer or mark. -/
theorem f1RefInv_crash {qlab : Nat → Nat} {s : State} (hs : f1RefInv qlab s) :
    f1RefInv qlab (Step.apply s .crash) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, -, -, -⟩ := hs
  refine ⟨fun c => rfl, fun c => rfl, fun c => h4 c, h4, ?_, h6, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · intro l
    show (s.cells l).map (fun cell => { cell with state := CellState.freed }) = none
    rw [h5 l]
    rfl
  · intro p hp
    cases hp

/-- A write-back keeps the reference invariant: the word written back is `0`. -/
theorem f1RefInv_writeBack {qlab : Nat → Nat} {s : State} (hs : f1RefInv qlab s) (l : Loc) :
    f1RefInv qlab (Step.apply s (.writeBack l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11, h12⟩
  show s.dirty.filter (fun p => !decide (p.1 = l)) = []
  rw [h10]
  rfl

/-- A fault keeps the reference invariant: it writes only the word and durable contents
    at the faulted location, over which the invariant carries no clause. -/
theorem f1RefInv_fault {qlab : Nat → Nat} {s : State} (hs : f1RefInv qlab s) (l : Loc)
    (v : Nat) : f1RefInv qlab (Step.apply s (.fault l v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11, h12⟩
  show s.dirty.filter (fun p => !decide (p.1 = l)) = []
  rw [h10]
  rfl

/-- A drain keeps the reference invariant: it changes no field the invariant carries. -/
theorem f1RefInv_drainDev {qlab : Nat → Nat} {s : State} (hs : f1RefInv qlab s) (l : Loc) :
    f1RefInv qlab (Step.apply s (.drainDev l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11, ?_⟩
  · show (s.devPending.find? fun p => p.2.loc = l).elim s.dirty
      (fun p => (l, p.2.value) :: s.dirty) = []
    rw [h12]
    simp only [List.find?_nil, Option.elim_none]
    exact h10
  show s.devPending.filter (fun p => p.2.loc ≠ l) = []
  rw [h12]
  rfl

/-- The steps a classified event emits are allowed steps. -/
theorem f1_allowed_emit {head lbl ch : Nat} {qlab : Nat → Nat} {u : CSys} {e : Option CEv}
    (he : @f1EvForm head lbl ch qlab u e) :
    ∀ st ∈ CEv.emit e, f1AllowedStep lbl ch qlab st := by
  intro st hst
  rcases he with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, hv⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl⟩))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, v, rfl, hv⟩)))))))

/-- An outside step at a family program is a receive of context `0`, a crash, a
    write-back, or a fault with a word value: the outside parties are none, so no outside
    access, allocation, grant or share stands. -/
theorem outsideStep_f1_class {d : Decl} {h : Hw} {qlab : Nat → Nat}
    (hout : ∀ c, d.outside c = false) (hqlab : ∀ q, d.qlabel q = qlab q)
    {s : State} (hs : f1RefInv qlab s) {r : Step}
    (hOut : OutsideStep d h h.confined h.faults h.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    (∃ l, r = .writeBack l) ∨ ∃ l v, r = .fault l v ∧ v < 2 ^ 64 := by
  cases r <;> simp only [OutsideStep, hout, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · have hst := hOut.1
      rw [hs.1] at hst
      simp only [decide_eq_true_eq] at hst
      exact hst
    · have hl := hOut.2.1
      rw [hqlab] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hOut.2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · obtain ⟨-, c1, v1, hp, -⟩ := hOut
    rw [hs.2.2.2.2.2.2.2.2.2.2.2] at hp
    cases hp

/-- Step classification at `p0`: from an invariant state, a step of machine A at `p0` under
    fault-free hardware keeps the invariant, its event is a send, a jump, a receive, a crash,
    a write-back, a transient run or noise, and the reference steps it emits are allowed. -/
theorem cstep_f1_class {C : Code} {d : Decl} {head lbl ch : Nat} {qlab : Nat → Nat} {h : Hw}
    (hc : h.cpuFaults = false)
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .const 0 0) ∨ (pc = head + 1 ∧ i = .send 0 0 lbl ch false none) ∨
        (pc = head + 2 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head)
    (hout : ∀ c, d.outside c = false) (hqlab : ∀ q, d.qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) {e : Option CEv} {v : CSys}
    (hstep : CStep C d h u e v) :
    f1AInv head qlab v ∧ @f1EvForm head lbl ch qlab u e ∧
      (∀ st ∈ CEv.emit e, f1AllowedStep lbl ch qlab st) := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := f1_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    obtain ⟨hctlReg0, hctlLab0, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
    have haj := ctl_atJoin_fields hctl0 C
    have hregA : ((u.ctl 0).atJoin C).reg 0 = 0 := (haj.2.1 0).trans hctlReg0
    have hlabA : ((u.ctl 0).atJoin C).lab 0 = 0 := (haj.2.2.1 0).trans hctlLab0
    have hctlLabA : ((u.ctl 0).atJoin C).ctlLab = 0 := by
      simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
    obtain (⟨hpc0, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc2, rfl⟩) := hInstr _ _ hinstr
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact f1RefInv_tick href _ _ false
      · refine Or.inr (Or.inl ?_)
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin C).pc + 1 = head + 1
        rw [haj.1, hpc0]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show upd ((u.ctl 0).atJoin C).reg 0 (0 % 2 ^ 64) r = 0
            by_cases hr : r = 0
            · subst hr
              show upd ((u.ctl 0).atJoin C).reg 0 (0 % 2 ^ 64) 0 = 0
              rw [updAtSelf]
            · show upd ((u.ctl 0).atJoin C).reg 0 (0 % 2 ^ 64) r = 0
              rw [updAtOther _ _ hr, haj.2.1 r]
              exact (hctlInv 0 r).1
          · show upd ((u.ctl 0).atJoin C).lab 0
                (((u.ctl 0).atJoin C).ctlLab) r = 0
            by_cases hr : r = 0
            · subst hr
              show upd ((u.ctl 0).atJoin C).lab 0
                  (((u.ctl 0).atJoin C).ctlLab) 0 = 0
              rw [updAtSelf, hctlLabA]
            · show upd ((u.ctl 0).atJoin C).lab 0
                  (((u.ctl 0).atJoin C).ctlLab) r = 0
              rw [updAtOther _ _ hr, haj.2.2.1 r]
              exact (hctlInv 0 r).2.1
          · show upd ((u.ctl 0).atJoin C).rel 0 false r = false
            by_cases hr : r = 0
            · subst hr
              show upd ((u.ctl 0).atJoin C).rel 0 false 0 = false
              rw [updAtSelf]
            · show upd ((u.ctl 0).atJoin C).rel 0 false r = false
              rw [updAtOther _ _ hr, haj.2.2.2.1 r]
              exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin C).cap r = noCap
            rw [haj.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin C).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.2.1
          · show ((u.ctl 0).atJoin C).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inr (Or.inl ⟨h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.const 0 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
            (touchOf (u.ctl 0) ((((u.ctl 0).atJoin C).set 0 0
              (((u.ctl 0).atJoin C).ctlLab)).next) (.const 0 0)), ?_, hpc0⟩)
        simp only [visibleTo, Instr.readsArrival]
      · refine f1_allowed_emit (head := head) (u := u) ?_
        refine Or.inr (Or.inl ⟨h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.const 0 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
            (touchOf (u.ctl 0) ((((u.ctl 0).atJoin C).set 0 0
              (((u.ctl 0).atJoin C).ctlLab)).next) (.const 0 0)), ?_, hpc0⟩)
        simp only [visibleTo, Instr.readsArrival]
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact f1RefInv_tick href _ _ false
      · refine Or.inr (Or.inr ?_)
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin C).pc + 1 = head + 2
        rw [haj.1, hpc1]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin C).reg r = 0
            rw [haj.2.1 r]
            exact (hctlInv 0 r).1
          · show ((u.ctl 0).atJoin C).lab r = 0
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).2.1
          · show ((u.ctl 0).atJoin C).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin C).cap r = noCap
            rw [haj.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin C).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.2.1
          · show ((u.ctl 0).atJoin C).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inl ⟨h.dur (.send 0 0 lbl ch false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 lbl ch false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 lbl ch false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin C).next)
              (.send 0 0 lbl ch false none)), ?_, hpc1⟩
        simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel, Nat.or_zero,
          authMsg, visibleTo, Bool.false_eq_true, ite_false, Instr.readsArrival]
      · refine f1_allowed_emit (head := head) (u := u) ?_
        refine Or.inl ⟨h.dur (.send 0 0 lbl ch false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 lbl ch false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 lbl ch false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin C).next)
              (.send 0 0 lbl ch false none)), ?_, hpc1⟩
        simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel, Nat.or_zero,
          authMsg, visibleTo, Bool.false_eq_true, ite_false, Instr.readsArrival]
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact f1RefInv_tick href _ _ false
      · refine Or.inl ?_
        simp only [upd, ↓reduceIte]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin C).reg r = 0
            rw [haj.2.1 r]
            exact (hctlInv 0 r).1
          · show ((u.ctl 0).atJoin C).lab r = 0
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).2.1
          · show ((u.ctl 0).atJoin C).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin C).cap r = noCap
            rw [haj.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin C).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.2.1
          · show ((u.ctl 0).atJoin C).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inr (Or.inr (Or.inl ⟨h.dur (.jump head) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump head)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump head)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin C) with pc := head }) (.jump head)),
          ?_, hpc2⟩))
        simp only [visibleTo, Instr.readsArrival]
      · refine f1_allowed_emit (head := head) (u := u) ?_
        refine Or.inr (Or.inr (Or.inl ⟨h.dur (.jump head) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump head)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump head)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin C) with pc := head }) (.jump head)),
          ?_, hpc2⟩))
        simp only [visibleTo, Instr.readsArrival]
  | env houtStep =>
    rcases outsideStep_f1_class hout hqlab href houtStep with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, v, rfl, hv⟩)
    · subst hc0
      refine ⟨⟨f1RefInv_recv href hl hp, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
      · refine f1_allowed_emit (head := head) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
    · refine ⟨⟨f1RefInv_crash href, ?_, ?_, ?_⟩, ?_, ?_⟩
      · refine Or.inl ?_
        show (Ctl.init C 0).pc = head
        simp only [Ctl.init, hentry]
      · intro c _
        show (Ctl.init C c).pc = head
        simp only [Ctl.init, hentry]
      · intro c r
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · refine f1_allowed_emit (head := head) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · refine ⟨⟨f1RefInv_writeBack href l, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
      · refine f1_allowed_emit (head := head) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
    · refine ⟨⟨f1RefInv_fault href l v, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, v, rfl, hv⟩)))))))
      · refine f1_allowed_emit (head := head) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, v, rfl, hv⟩)))))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := f1_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
    · exact f1RefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0),
        wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩))))))
    · refine f1_allowed_emit (head := head) (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0),
        wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩))))))
  | noise htouches =>
    refine ⟨⟨href, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))
    · refine f1_allowed_emit (head := head) (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification at `p0` (`a_class`): by induction on the run, the end state
    keeps the invariant, every event of the run is a classified event, and every reference step
    the run emits is allowed. -/
theorem f1_a_class {C : Code} {d : Decl} {head lbl ch : Nat} {qlab : Nat → Nat} {h : Hw}
    (hc : h.cpuFaults = false)
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .const 0 0) ∨ (pc = head + 1 ∧ i = .send 0 0 lbl ch false none) ∨
        (pc = head + 2 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head)
    (hout : ∀ c, d.outside c = false) (hqlab : ∀ q, d.qlabel q = qlab q) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, f1AInv head qlab s →
    ReachesBy (CStep C d h) s es u →
    f1AInv head qlab u ∧ (∀ e ∈ es, ∃ s, @f1EvForm head lbl ch qlab s e) ∧
      (∀ st ∈ emitted CEv.emit es, f1AllowedStep lbl ch qlab st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_f1_class hc hInstr hentry hout hqlab hs hstep
    obtain ⟨ihinv, ihevs, ihsteps⟩ := ih hinv
    refine ⟨ihinv, ?_, ?_⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨_, hev⟩
      · exact ihevs e' he'
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hst | hst
      · exact hemit st hst
      · exact ihsteps st hst

end Gabbro.Core.Goal.M1.FamB
