module

public import Core.Trusted.Proofs.K3.M1.Inout.AllStepsA
public import Core.Trusted.Proofs.K3.M1.Inout.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A invariant for the ask-once family from a free admissible start: context `0`
  alone started, at one of the five body addresses, asking one question (the free entry
  register `0`, which no body instruction writes) once and echoing each newest answer to
  it. The reference state holds no cell and no word, asked lists naming at most that one
  question, received answers at label `0` with word payloads, and prompted answers only
  to the asked question. In the control the label bookkeeping is canonical, only message
  register `1` may hold an answer, and at the send and jump addresses register `2` is the
  payload of the held answer; number and handle registers are otherwise free.
-/

/-- The reference invariant of the ask-once family from a free start. -/
def InoutRefInvFree (s : State) : Prop :=
  (∀ c, s.started c = decide (c = 0)) ∧ (∀ c, s.ended c = false) ∧
  (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  (∀ l, s.cells l = none) ∧ (∀ l, s.word l = 0) ∧ (∀ l, s.durable l = 0) ∧
  s.durRegion = none ∧ s.dirty = [] ∧
  ((s.asked = [] ∧ s.askedBy = []) ∨ (∃ q, s.asked = [q] ∧ s.askedBy = [(0, q)])) ∧
  (∀ p ∈ s.prompted, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64 ∧
    (0, p.2.qid) ∈ s.askedBy) ∧
  (∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  s.devPending = []

/-- The control invariant of context `0` in the ask-once family from a free start. -/
def InoutCtlInvFree (l : Ctl) : Prop :=
  (∀ r, l.lab r = 0) ∧ (∀ r, l.rel r = false) ∧ (∀ r, l.capLab r = 0) ∧
  (∀ r, l.msgLab r = 0) ∧ l.ctl = [] ∧ (∀ r, r ≠ 1 → l.msg r = none) ∧
  (∀ m, l.msg 1 = some m → m.label = 0 ∧ m.payload < 2 ^ 64) ∧
  ∀ r, r ≠ 1 → l.taken r = 0

/-- The canonical-bookkeeping control of a context that never started, at its entry,
    from a free start. -/
def CtlZeroInvFree (l : Ctl) : Prop :=
  (∀ r, l.lab r = 0) ∧ (∀ r, l.rel r = false) ∧ (∀ r, l.msg r = none) ∧
  (∀ r, l.capLab r = 0) ∧ (∀ r, l.msgLab r = 0) ∧ (∀ r, l.taken r = 0) ∧ l.ctl = []

/-- The invariant of the ask-once family over machine A from a free start. -/
def InoutInvFree (base : Nat) (u : CSys) : Prop :=
  InoutRefInvFree u.ref ∧
  ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 ∨ (u.ctl 0).pc = base + 2 ∨
    (u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = base ∧ CtlZeroInvFree (u.ctl c)) ∧
  InoutCtlInvFree (u.ctl 0) ∧
  ((u.ctl 0).pc = base → u.ref.askedBy = [] ∧ u.ref.asked = [] ∧
    (u.ctl 0).msg 1 = none ∧ (u.ctl 0).taken 1 = 0) ∧
  (base + 1 ≤ (u.ctl 0).pc → ∃ q, u.ref.asked = [q] ∧ u.ref.askedBy = [(0, q)] ∧
    (u.ctl 0).reg 0 = q) ∧
  (u.ctl 0).taken 1 ≤ u.ref.received.length ∧
  (∀ m, (u.ctl 0).msg 1 = some m → (0, m) ∈ u.ref.received) ∧
  (((u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4) →
    (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload)

/-- The free-start reference invariant at a catalogue-conformant start (no durable
    region, every domain `0`). -/
theorem inoutRefInvFree_init {s : State} (hs : AdmissibleStart s)
    (hdom : ∀ c, s.dom c = 0) (hdurn : s.durRegion = none) :
    InoutRefInvFree s := by
  obtain ⟨hcells, hword, _, hended, _, _, _, _, _, _, hasked, _, hdurableS, hdirty, hreceived,
    hprompted, haskedBy, _, _, _, hstarted, _, _, _, hstartDom, _, _, _, _, _, _, _, _, _, _,
    _, _, hdevPending.1⟩ := hs
  have hinDur : ∀ l, s.inDurable l = false := fun l => by
    simp only [State.inDurable, hdurn]
  refine ⟨fun c => congrFun hstarted c, fun c => congrFun hended c, hdom, fun c => ?_,
    fun l => congrFun hcells l, fun l => ?_, fun l => ?_, hdurn, hdirty,
    Or.inl ⟨hasked, haskedBy⟩, ?_, ?_, hdevPending.1⟩
  · rw [congrFun hstartDom c]
    exact hdom c
  · rw [congrFun hword l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · rw [congrFun hdurableS l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · intro p hp
    rw [hprompted] at hp
    cases hp
  · intro p hp
    rw [hreceived] at hp
    cases hp

/-- A free admissible start at an ask-once text keeps the free-start invariant. -/
theorem inoutInvFree_init {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {s : State} {ctl : Ctx → Ctl}
    (hs : AdmissibleStart s) (hdom : s.dom = M.initDom txt)
    (hdurn : s.durRegion = none) (hctl : AdmissibleCtl (M.code txt) ctl) :
    InoutInvFree base ⟨s, ctl, fun _ => 0, []⟩ := by
  have hdom0 : ∀ c, s.dom c = 0 := fun c => (congrFun hdom c).trans (F.domainsF c)
  have hzero : ∀ c, CtlZeroInvFree (ctl c) := fun c =>
    ⟨fun r => (hctl c).2.1 r |>.1, fun r => (hctl c).2.1 r |>.2.2.2.1,
      fun r => (hctl c).2.1 r |>.2.2.2.2.1, fun r => (hctl c).2.1 r |>.2.1,
      fun r => (hctl c).2.1 r |>.2.2.1, fun r => (hctl c).2.1 r |>.2.2.2.2.2, (hctl c).2.2⟩
  have hsA := hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hasked0, _, _, _, _, _, haskedBy0, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
  have hmsg1 : (ctl 0).msg 1 = none := (hctl 0).2.1 1 |>.2.2.2.2.1
  have hmsg1inv : ∀ m, (ctl 0).msg 1 = some m → m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro m hm
    rw [hmsg1] at hm
    cases hm
  refine ⟨inoutRefInvFree_init hsA hdom0 hdurn, Or.inl ((hctl 0).1.trans (F.entryEq 0)),
    fun c _ => ⟨(hctl c).1.trans (F.entryEq c), hzero c⟩,
    ⟨fun r => (hctl 0).2.1 r |>.1, fun r => (hctl 0).2.1 r |>.2.2.2.1,
      fun r => (hctl 0).2.1 r |>.2.1, fun r => (hctl 0).2.1 r |>.2.2.1, (hctl 0).2.2,
      fun r _ => (hctl 0).2.1 r |>.2.2.2.2.1,
      hmsg1inv,
      fun r _ => (hctl 0).2.1 r |>.2.2.2.2.2⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact ⟨haskedBy0, hasked0, hmsg1, (hctl 0).2.1 1 |>.2.2.2.2.2⟩
  · intro hle
    have hpc : (ctl 0).pc = base := (hctl 0).1.trans (F.entryEq 0)
    change base + 1 ≤ (ctl 0).pc at hle
    omega
  · show (ctl 0).taken 1 ≤ s.received.length
    rw [(hctl 0).2.1 1 |>.2.2.2.2.2]
    exact Nat.zero_le _
  · intro m hm
    rw [hmsg1] at hm
    cases hm
  · intro hbad
    have hpc : (ctl 0).pc = base := (hctl 0).1.trans (F.entryEq 0)
    rcases hbad with hbad | hbad <;> change (ctl 0).pc = _ at hbad <;> rw [hpc] at hbad <;> omega

/-- The context of a step from a free-start invariant state which has started is `0`. -/
theorem inout_ctx_eq_zero_free {base : Nat} {u : CSys} (hu : InoutInvFree base u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- A tick keeps the free-start reference invariant. -/
theorem inoutRefInvFree_tick {s : State} (hs : InoutRefInvFree s) (c : Ctx) (d : Nat)
    (rd : Bool) : InoutRefInvFree (Step.apply s (.tick c d rd)) := hs

/-- A transient run keeps the free-start reference invariant. -/
theorem inoutRefInvFree_spec {s : State} (hs : InoutRefInvFree s) (c : Ctx) (pc n cell w : Nat)
    (sc : List TChoice) (ds : Nat) :
    InoutRefInvFree (Step.apply s (.spec c pc n cell w sc ds)) := hs

/-- An ask of any question by context `0` from the unasked state asks it in this start. -/
theorem inoutRefInvFree_ask {s : State} {q : Nat} (hs : InoutRefInvFree s)
    (hasked : s.asked = [] ∧ s.askedBy = []) :
    InoutRefInvFree (Step.apply s (.ask 0 q)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, Or.inr ⟨q, ?_, ?_⟩, ?_, h12, h13⟩
  · show s.asked ++ [q] = [q]
    rw [hasked.1]
    rfl
  · show s.askedBy ++ [(0, q)] = [(0, q)]
    rw [hasked.2]
    rfl
  · intro p hp
    have hp' := h11 p hp
    rw [hasked.2] at hp'
    cases hp'.2.2.2

/-- A receive at label `0` with a word payload keeps the free-start reference invariant. -/
theorem inoutRefInvFree_recv {s : State} (hs : InoutRefInvFree s) {m : Msg}
    (hl : m.label = 0) (hp : m.payload < 2 ^ 64) :
    InoutRefInvFree (Step.apply s (.recv 0 m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_, h13⟩
  · show (∀ p ∈ (if (0, m.qid) ∈ s.askedBy then s.prompted ++ [(0, m)] else s.prompted),
      p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64 ∧ (0, p.2.qid) ∈ s.askedBy)
    by_cases hmem : (0, m.qid) ∈ s.askedBy
    · simp only [hmem, ↓reduceIte]
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | rfl
      · exact h11 p hp
      · exact ⟨rfl, hl, hp, hmem⟩
    · simp only [hmem, ↓reduceIte]
      exact h11
  · intro p hp
    change p ∈ s.received ++ [(0, m)] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl
    · exact h12 p hp
    · exact ⟨rfl, hl, hp⟩

/-- A crash keeps the free-start reference invariant. -/
theorem inoutRefInvFree_crash {s : State} (hs : InoutRefInvFree s) :
    InoutRefInvFree (Step.apply s .crash) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, -⟩ := hs
  refine ⟨fun c => rfl, fun c => rfl, fun c => h4 c, h4, ?_, fun l => h7 l, h7, h8, rfl,
    Or.inl ⟨rfl, rfl⟩, ?_, ?_, rfl⟩
  · intro l
    show (s.cells l).map (fun cell => { cell with state := CellState.freed }) = none
    rw [h5 l]
    rfl
  · intro p hp
    cases hp
  · intro p hp
    cases hp

/-- A write-back keeps the free-start reference invariant. -/
theorem inoutRefInvFree_writeBack {s : State} (hs : InoutRefInvFree s) (l : Loc) :
    InoutRefInvFree (Step.apply s (.writeBack l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, ?_, h10, h11, h12, h13⟩
  · intro x
    show upd s.durable l (s.word l) x = 0
    by_cases hx : x = l
    · rw [hx, updAtSelf]
      exact h6 l
    · rw [updAtOther _ _ hx]
      exact h7 x
  · show s.dirty.filter (fun p => !decide (p.1 = l)) = []
    rw [h9]
    rfl

/-- A drain keeps the free-start reference invariant: no device write is pending. -/
theorem inoutRefInvFree_drainDev {s : State} (hs : InoutRefInvFree s) (l : Loc) :
    InoutRefInvFree (Step.apply s (.drainDev l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, ?_, h10, h11, h12, ?_⟩
  · intro x
    show (if x = l then ((s.devPending.find? fun p => p.2.2.loc = l).elim (s.word x)
      (fun p => p.2.2.value)) else s.word x) = 0
    split
    · rw [h13]
      simp only [List.find?_nil, Option.elim_none]
      exact h6 x
    · exact h6 x
  · show (s.devPending.find? fun p => p.2.2.loc = l).elim s.dirty
      (fun p => (l, p.2.2.value) :: s.dirty) = []
    rw [h13]
    simp only [List.find?_nil, Option.elim_none]
    exact h9
  · show s.devPending.filter (fun p => p.2.2.loc ≠ l) = []
    rw [h13]
    rfl

/-- An outside step at an ask-once text from a free-start invariant state is a receive of
    context `0` at label `0`, a crash, a write-back, or a drain. -/
theorem outsideStep_inout_class_free {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) {s : State}
    (hs : InoutRefInvFree s) {r : Step}
    (hOut : OutsideStep (M.decl txt) h h.confined h.faults h.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    (∃ l, r = .writeBack l) ∨ ∃ l, r = .drainDev l := by
  cases r <;> simp only [OutsideStep, F.outsideF, hf, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · have hst := hOut.1
      rw [hs.1] at hst
      simp only [decide_eq_true_eq] at hst
      exact hst
    · have hl := hOut.2.1
      rw [F.qlabelF] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

/-- A reference step of a run of the ask-once family from a free start. -/
def AllowedStepInoutFree (r : Step) : Prop :=
  (∃ q, r = .ask 0 q) ∨ (∃ q v, r = .send 0 ⟨q, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d _rd, r = .tick 0 d _rd) ∨ (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨ (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  (∃ cell w, r = .noise cell w) ∨ ∃ l, r = .drainDev l

/-- An event of a step of the ask-once family from a free start. -/
def InoutEvFormFree (base : Nat) (u : CSys) (e : Option CEv) : Prop :=
  (∃ q d cell w, e = some (.act 0 (some (.ask 0 q)) true d cell w false) ∧
    (u.ctl 0).pc = base) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w true) ∧
    (u.ctl 0).pc = base + 1) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 2) ∨
  (∃ q v d cell w, e = some (.act 0 (some (.send 0 ⟨q, 0, v⟩ 0 false none)) true d cell w
      false) ∧ (u.ctl 0).pc = base + 3 ∧ v < 2 ^ 64) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 4) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧
    (pc = base ∨ pc = base + 1 ∨ pc = base + 2 ∨ pc = base + 3 ∨ pc = base + 4)) ∨
  (∃ cell w, e = some (.noise cell w)) ∨ ∃ l, e = some (.env (.drainDev l))

/-- The steps a classified free-start event emits are allowed steps. -/
theorem allowed_emit_inout_free {base : Nat} {u : CSys} {e : Option CEv}
    (he : @InoutEvFormFree base u e) :
    ∀ st ∈ CEv.emit e, AllowedStepInoutFree st := by
  intro st hst
  rcases he with (⟨q, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨q, v, d, cell, w, rfl, -, hv⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, true, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨q, v, rfl, hv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨pc, n, cell, w, sc, ds, rfl⟩)))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨cell, w, rfl⟩))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨l, rfl⟩))))))))

/-- Closing the branches of a free-start invariant control changes no field but the
    (empty) branch list. -/
theorem ctlInvFree_atJoin {base : Nat} {l : Ctl} (hl : InoutCtlInvFree l) (code : Code) :
    InoutCtlInvFree (l.atJoin code) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl
  have haj := ctl_atJoin_fields h5 code
  refine ⟨fun r => by rw [haj.2.2.1 r]; exact h1 r,
    fun r => by rw [haj.2.2.2.1 r]; exact h2 r, fun r => h3 r, fun r => h4 r,
    haj.2.2.2.2.2.2,
    fun r hr => by rw [haj.2.2.2.2.2.1 r]; exact h6 r hr,
    fun m hm => h7 m (by rw [← haj.2.2.2.2.2.1 1]; exact hm),
    fun r hr => h8 r hr⟩

/-- A control returned by `Ctl.init` keeps the free-start zero invariant. -/
theorem ctlZeroInvFree_init {code : Code} {c : Ctx} : CtlZeroInvFree (Ctl.init code c) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- No context has ended in a free-start invariant state with context `0` started. -/
theorem not_codeFinal_inout_free {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {u : CSys} (hu : InoutInvFree base u) :
    ¬ CodeFinal (M.decl txt) u := by
  intro hfin
  have hstarted0 : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hended := hfin 0 hstarted0 (F.outsideF 0)
  rw [hu.1.2.1 0] at hended
  cases hended

end Gabbro.Core.Goal.M1.Inout
