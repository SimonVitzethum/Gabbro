module

public import Core.Trusted.Proofs.K3.Goal.FreeBadText
public import Core.Trusted.Proofs.K3.GuaranteesA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification at the refused witness `p0bad` (the send-first loop of `FreeBadText`):
  from the canonical empty start every region register is `0` at label `0`, the send at the
  entry address `3` is public, the jump at `4` returns to it, and the environment steps are
  a receive at label `0`, a crash, a write-back, a transient run or noise — the same
  classification as `p0` before its writing line, with the pc range `{3, 4}`. This is the
  canonical side of the free-start refuter: the witness keeps every canonical guarantee
  precisely because the empty start writes nothing top-labelled into register `0`.
-/

/-- The declarations of the witness at `M0.decl p0bad`, in the fields the classification
    reads: all empty defaults, as `p0`'s. -/
theorem p0bad_declAt : (∀ c, (M0.decl p0bad).outside c = false) ∧
    (∀ q, (M0.decl p0bad).qlabel q = 0) ∧ (∀ ch, (M0.decl p0bad).protocol ch = none) ∧
    (∀ c, (M0.decl p0bad).reach c = none) ∧ (∀ d, (M0.decl p0bad).budget d = none) ∧
    (∀ d, (M0.decl p0bad).memLimit d = none) ∧ (∀ l, (M0.decl p0bad).holdLimit l = none) ∧
    (∀ w, (M0.decl p0bad).recover w = true) ∧ (M0.decl p0bad).constDuration = none ∧
    (∀ c, domainsOfText p0bad c = 0) ∧ durableOfText p0bad = none := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, hconst,
    hrecover, -, -, -, hdurable, hdomains, -⟩ := p0bad_decl
  exact ⟨ho, hq, hproto, hreach, hbudget, hmem, hhold, hrecover, hconst, hdomains, hdurable⟩

/-- Rows `7` and `3`, the rows of the witness, hold only of fault-free hardware, as `p0`'s. -/
theorem p0bad_rowsHold_faultfree {h : Hw} (hr : M0.rowsHold p0bad h) :
    h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h := hr.1 7 (by rw [p0bad_rowsOf]; exact List.mem_cons_self)
  have h3 : (catalogue 3).holds h :=
    hr.1 3 (by rw [p0bad_rowsOf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩

/-- The reference-state invariant of the states reachable at the witness: only context `0`
    is started, no context has ended, every domain is `0`, no cell exists, every word and
    durable word is `0`, nothing is asked, prompted or dirty, and every received answer is
    one for context `0` at label `0` with a word payload. -/
def BadRefInv (s : State) : Prop :=
  (∀ c, s.started c = decide (c = 0)) ∧ (∀ c, s.ended c = false) ∧
  (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  (∀ l, s.cells l = none) ∧ (∀ l, s.word l = 0) ∧ (∀ l, s.durable l = 0) ∧
  s.durRegion = none ∧ s.asked = [] ∧ s.askedBy = [] ∧ s.prompted = [] ∧ s.dirty = [] ∧
  (∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧ s.devPending = []

/-- The invariant of the states reachable at `p0bad`: the reference invariant, context `0` at
    program counter `0` or `1`, every other context at its entry `0`, and every control
    register empty and zero with no branch label open. -/
def BadInv (u : CSys) : Prop :=
  BadRefInv u.ref ∧ ((u.ctl 0).pc = 3 ∨ (u.ctl 0).pc = 4) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = 3) ∧
  ∀ c r, (u.ctl c).reg r = 0 ∧ (u.ctl c).lab r = 0 ∧ (u.ctl c).rel r = false ∧
    (u.ctl c).cap r = noCap ∧ (u.ctl c).msg r = none ∧ (u.ctl c).capLab r = 0 ∧
    (u.ctl c).msgLab r = 0 ∧ (u.ctl c).taken r = 0 ∧ (u.ctl c).ctl = []

/-- An event of a step at `p0bad`: the send or jump of context `0`, an environment receive of
    context `0` at label `0` with a word payload, a crash, a write-back, a transient run of
    context `0` standing at `0` or `1`, or noise. -/
def BadEvForm (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false) ∧
    (u.ctl 0).pc = 3) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧ (u.ctl 0).pc = 4) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧ (pc = 3 ∨ pc = 4)) ∨
  ∃ cell w, e = some (.noise cell w)


/-- The reference invariant at the start state of `M0` at `p0bad`. -/
theorem badRefInv_init : BadRefInv (M0.init p0bad).ref := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hdomains, hdurable⟩ := p0bad_declAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro c
    rfl
  · intro c
    rfl
  · intro c
    show domainsOfText p0bad c = 0
    exact hdomains c
  · intro c
    show domainsOfText p0bad c = 0
    exact hdomains c
  · intro l
    rfl
  · intro l
    rfl
  · intro l
    rfl
  · show durableOfText p0bad = none
    exact hdurable
  · intro p hp
    cases hp
  · rfl

/-- The start state of `M0` at `p0bad` keeps the invariant. -/
theorem badInv_init : BadInv (M0.init p0bad) := by
  refine ⟨badRefInv_init, Or.inl ?_, ?_, ?_⟩
  · show (Ctl.init (M0.code p0bad) 0).pc = 3
    simp only [Ctl.init, p0bad_code_entry]
  · intro c _
    show (Ctl.init (M0.code p0bad) c).pc = 3
    simp only [Ctl.init, p0bad_code_entry]
  · intro c r
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The context of a step from an invariant state which has started is `0`. -/
theorem bad_ctx_eq_zero {u : CSys} (hu : BadInv u) {c : Ctx} (hst : u.ref.started c = true) :
    c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- A tick keeps the reference invariant: it charges the elapsed times only. -/
theorem badRefInv_tick {s : State} (hs : BadRefInv s) (c : Ctx) (d : Nat) (rd : Bool) :
    BadRefInv (Step.apply s (.tick c d rd)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- A transient run keeps the reference invariant: it charges the elapsed time only. -/
theorem badRefInv_spec {s : State} (hs : BadRefInv s) (c : Ctx) (pc n cell w : Nat)
    (sc : List TChoice) (ds : Nat) :
    BadRefInv (Step.apply s (.spec c pc n cell w sc ds)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- A receive of context `0` at label `0` with a word payload keeps the reference invariant
    when nothing was asked: the answer is recorded, nothing is prompted. -/
theorem badRefInv_recv {s : State} (hs : BadRefInv s) {m : Msg} (hl : m.label = 0)
    (hp : m.payload < 2 ^ 64) :
    BadRefInv (Step.apply s (.recv 0 m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, h12, ?_, h14⟩
  · show (if (0, m.qid) ∈ s.askedBy then s.prompted ++ [(0, m)] else s.prompted) = []
    rw [h10]
    simp only [List.not_mem_nil, ↓reduceIte]
    exact h11
  · intro p hp
    change p ∈ s.received ++ [(0, m)] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl
    · exact h13 p hp
    · exact ⟨rfl, hl, hp⟩

/-- A crash keeps the reference invariant: it restarts context `0` in its start domain, with
    no cell, the durable words (all `0`) as words, and no question, answer or mark. -/
theorem badRefInv_crash {s : State} (hs : BadRefInv s) :
    BadRefInv (Step.apply s .crash) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, -, -, -⟩ := hs
  refine ⟨fun c => rfl, fun c => rfl, fun c => h4 c, h4, ?_, fun l => h7 l, h7, h8, rfl, rfl,
    rfl, rfl, ?_, rfl⟩
  · intro l
    show (s.cells l).map (fun cell => { cell with state := CellState.freed }) = none
    rw [h5 l]
    rfl
  · intro p hp
    cases hp

/-- A write-back keeps the reference invariant: the word written back is `0`. -/
theorem badRefInv_writeBack {s : State} (hs : BadRefInv s) (l : Loc) :
    BadRefInv (Step.apply s (.writeBack l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9, h10, h11, ?_, h13, h14⟩
  · intro x
    show upd s.durable l (s.word l) x = 0
    by_cases hx : x = l
    · rw [hx, updAtSelf]
      exact h6 l
    · rw [updAtOther _ _ hx]
      exact h7 x
  · show s.dirty.filter (fun p => !decide (p.1 = l)) = []
    rw [h12]
    rfl

/-- The steps a classified event emits are allowed steps. -/
theorem bad_allowed_emit {u : CSys} {e : Option CEv} (he : @BadEvForm u e) :
    ∀ st ∈ CEv.emit e, AllowedStep st := by
  intro st hst
  rcases he with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl rfl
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
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩))))))

/-- An outside step at `p0bad` is a receive of context `0`, a crash, or a write-back: the outside
    parties of `p0bad` are none, so no outside access, allocation, grant or share stands, and a
    fault is excluded by the hardware. -/
theorem outsideStep_bad_class {h : Hw} (hf : h.faults = false) {s : State} (hs : BadRefInv s) {r : Step}
    (hOut : OutsideStep (M0.decl p0bad) h h.confined h.faults h.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    ∃ l, r = .writeBack l := by
  obtain ⟨hout, hqlab, -, -, -, -, -, -, -, -, -⟩ := p0bad_declAt
  have hpend : s.devPending = [] := hs.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases r <;> simp only [OutsideStep, hout, hf, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · have hst := hOut.1
      rw [hs.1] at hst
      simp only [decide_eq_true_eq] at hst
      exact hst
    · have hl := hOut.2.1
      rw [hqlab] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · obtain ⟨c, v, hc, -⟩ := hOut.2
    rw [hpend] at hc
    cases hc

/-- Step classification at `p0bad`: from an invariant state, a step of machine A at `p0bad` under
    fault-free hardware keeps the invariant, its event is a send, a jump, a receive, a crash,
    a write-back, a transient run or noise, and the reference steps it emits are allowed. -/
theorem cstep_bad_class {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : BadInv u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M0.code p0bad) (M0.decl p0bad) h u e v) :
    BadInv v ∧ @BadEvForm u e ∧ (∀ st ∈ CEv.emit e, AllowedStep st) := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := bad_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    obtain ⟨hctlReg0, hctlLab0, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
    have haj := ctl_atJoin_fields hctl0 (M0.code p0bad)
    have hregA : ((u.ctl 0).atJoin (M0.code p0bad)).reg 0 = 0 := (haj.2.1 0).trans hctlReg0
    have hlabA : ((u.ctl 0).atJoin (M0.code p0bad)).lab 0 = 0 := (haj.2.2.1 0).trans hctlLab0
    have hctlLabA : ((u.ctl 0).atJoin (M0.code p0bad)).ctlLab = 0 := by
      simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
    obtain (⟨hpc0, rfl⟩ | ⟨hpc1, rfl⟩) := p0bad_code_instr_cases _ _ hinstr
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact badRefInv_tick href _ _ false
      · refine Or.inr ?_
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin (M0.code p0bad)).pc + 1 = 4
        rw [haj.1, hpc0]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin (M0.code p0bad)).reg r = 0
            rw [haj.2.1 r]
            exact (hctlInv 0 r).1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).lab r = 0
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).2.1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).cap r = noCap
            rw [haj.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.2.1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inl ⟨h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M0.code p0bad)).next)
              (.send 0 0 0 0 false none)), ?_, hpc0⟩
        simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel_zero_zero,
          authMsg, visibleTo, Bool.false_eq_true, ite_false, Instr.readsArrival]
      · refine bad_allowed_emit (u := u) ?_
        refine Or.inl ⟨h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M0.code p0bad)).next)
              (.send 0 0 0 0 false none)), ?_, hpc0⟩
        simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel_zero_zero,
          authMsg, visibleTo, Bool.false_eq_true, ite_false, Instr.readsArrival]
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact badRefInv_tick href _ _ false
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
          · show ((u.ctl 0).atJoin (M0.code p0bad)).reg r = 0
            rw [haj.2.1 r]
            exact (hctlInv 0 r).1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).lab r = 0
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).2.1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).cap r = noCap
            rw [haj.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.2.1
          · show ((u.ctl 0).atJoin (M0.code p0bad)).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inr (Or.inl ⟨h.dur (.jump 3) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump 3)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 3)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0bad)) with pc := 3 }) (.jump 3)),
          ?_, hpc1⟩)
        simp only [visibleTo, Instr.readsArrival]
      · refine bad_allowed_emit (u := u) ?_
        refine Or.inr (Or.inl ⟨h.dur (.jump 3) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump 3)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 3)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0bad)) with pc := 3 }) (.jump 3)),
          ?_, hpc1⟩)
        simp only [visibleTo, Instr.readsArrival]
  | env houtStep =>
    rcases outsideStep_bad_class hf href houtStep with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      refine ⟨⟨badRefInv_recv href hl hp, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))
      · refine bad_allowed_emit (u := u) ?_
        refine Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))
    · refine ⟨⟨badRefInv_crash href, ?_, ?_, ?_⟩, ?_, ?_⟩
      · refine Or.inl ?_
        show (Ctl.init (M0.code p0bad) 0).pc = 3
        simp only [Ctl.init, p0bad_code_entry]
      · intro c _
        show (Ctl.init (M0.code p0bad) c).pc = 3
        simp only [Ctl.init, p0bad_code_entry]
      · intro c r
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · refine bad_allowed_emit (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine ⟨⟨badRefInv_writeBack href l, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))
      · refine bad_allowed_emit (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := bad_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
    · exact badRefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0),
        wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩)))))
    · refine bad_allowed_emit (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0),
        wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩)))))
  | noise htouches =>
    refine ⟨⟨href, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))
    · refine bad_allowed_emit (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification at `p0bad` (`a_class_bad`): by induction on the run, the end state
    keeps the invariant, every event of the run is a classified event, and every reference step
    the run emits is allowed. -/
theorem a_class_bad {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, BadInv s →
    ReachesBy (CStep (M0.code p0bad) (M0.decl p0bad) h) s es u →
    BadInv u ∧ (∀ e ∈ es, ∃ s, @BadEvForm s e) ∧ (∀ st ∈ emitted CEv.emit es, AllowedStep st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_bad_class hf hc hs hstep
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

/-- The reachable states and steps of `M0` at `p0bad` under hardware satisfying its rows. -/
theorem bad_class_init {h : Hw} (hrows : M0.rowsHold p0bad h) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M0.step p0bad h) (M0.init p0bad) es u) :
    BadInv u ∧ (∀ e ∈ es, ∃ s, @BadEvForm s e) ∧ (∀ st ∈ emitted CEv.emit es, AllowedStep st) := by
  obtain ⟨hf, hc⟩ := p0bad_rowsHold_faultfree hrows
  exact a_class_bad hf hc badInv_init hr


end Gabbro.Core.Goal
