module

public import Core.Trusted.Proofs.K3.M1.Inout.Code
public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A invariant for the ask-once family: context `0` alone started, at one of the
  five body addresses, asking question `0` once and echoing each newest answer. The
  reference state holds no cell and no word, the asked lists, the received answers
  (label `0`, word payloads) and the prompted answers (question `0` only). In the
  control, only register `2` may be nonzero (the last payload read), only message
  register `1` may hold an answer (one received this start), the taken count of
  register `1` does not pass the received list, and at the send and jump addresses
  register `2` is the payload of the held answer.
-/

/-- The reference invariant of the ask-once family. -/
def InoutRefInv (s : State) : Prop :=
  (∀ c, s.started c = decide (c = 0)) ∧ (∀ c, s.ended c = false) ∧
  (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  (∀ l, s.cells l = none) ∧ (∀ l, s.word l = 0) ∧ (∀ l, s.durable l = 0) ∧
  s.durRegion = none ∧ s.dirty = [] ∧
  ((s.asked = [] ∧ s.askedBy = []) ∨ (s.asked = [0] ∧ s.askedBy = [(0, 0)])) ∧
  (∀ p ∈ s.prompted, p.1 = 0 ∧ p.2.qid = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  (∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  s.devPending = []

/-- The control invariant of context `0` in the ask-once family. -/
def InoutCtlInv (l : Ctl) : Prop :=
  (∀ r, r ≠ 2 → l.reg r = 0) ∧ l.reg 2 < 2 ^ 64 ∧ (∀ r, l.lab r = 0) ∧
  (∀ r, l.rel r = false) ∧ (∀ r, l.cap r = noCap) ∧ (∀ r, l.capLab r = 0) ∧
  (∀ r, l.msgLab r = 0) ∧ l.ctl = [] ∧ (∀ r, r ≠ 1 → l.msg r = none) ∧
  (∀ m, l.msg 1 = some m → m.qid = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∧
  ∀ r, r ≠ 1 → l.taken r = 0

/-- The all-zero control of a context that never started, at its entry. -/
def CtlZeroInv (l : Ctl) : Prop :=
  (∀ r, l.reg r = 0) ∧ (∀ r, l.lab r = 0) ∧ (∀ r, l.rel r = false) ∧
  (∀ r, l.cap r = noCap) ∧ (∀ r, l.msg r = none) ∧ (∀ r, l.capLab r = 0) ∧
  (∀ r, l.msgLab r = 0) ∧ (∀ r, l.taken r = 0) ∧ l.ctl = []

/-- The invariant of the ask-once family over machine A. -/
def InoutInv (base : Nat) (u : CSys) : Prop :=
  InoutRefInv u.ref ∧
  ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 ∨ (u.ctl 0).pc = base + 2 ∨
    (u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = base ∧ CtlZeroInv (u.ctl c)) ∧
  InoutCtlInv (u.ctl 0) ∧
  ((u.ctl 0).pc = base → u.ref.askedBy = [] ∧ u.ref.asked = [] ∧
    (u.ctl 0).msg 1 = none ∧ (u.ctl 0).taken 1 = 0 ∧ (u.ctl 0).reg 2 = 0) ∧
  (base + 1 ≤ (u.ctl 0).pc → u.ref.askedBy = [(0, 0)] ∧ u.ref.asked = [0]) ∧
  (u.ctl 0).taken 1 ≤ u.ref.received.length ∧
  (∀ m, (u.ctl 0).msg 1 = some m → (0, m) ∈ u.ref.received) ∧
  (((u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4) →
    (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload)

/-- The reference invariant at the start of an ask-once text (no durable region). -/
theorem inoutRefInv_init {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) : InoutRefInv (M.start txt) := by
  refine ⟨fun c => rfl, fun c => rfl, fun c => F.domainsF c, fun c => F.domainsF c,
    fun l => rfl, fun l => rfl, fun l => rfl, F.durableF, rfl, Or.inl ⟨rfl, rfl⟩,
    ?_, ?_, rfl⟩
  · intro p hp
    cases hp
  · intro p hp
    cases hp

/-- A control returned by `Ctl.init` keeps the all-zero invariant. -/
theorem ctlZeroInv_init {code : Code} {c : Ctx} : CtlZeroInv (Ctl.init code c) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl⟩

/-- The start state of an ask-once text keeps the invariant. -/
theorem inoutInv_init {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) : InoutInv base (M.init txt) := by
  have hpcinit : ((M.init txt).ctl 0).pc = base :=
    F.entryEq 0
  refine ⟨inoutRefInv_init F, Or.inl hpcinit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c _
    refine ⟨?_, ctlZeroInv_init⟩
    show (Ctl.init (M.code txt) c).pc = base
    simp only [Ctl.init, F.entryEq c]
  · refine ⟨fun r _ => rfl, pow_pos (show (0 : Nat) < 2 by omega) 64, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, rfl, fun r _ => rfl, ?_, fun r _ => rfl⟩
    intro m hm
    change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
    simp only [Ctl.init] at hm
    cases hm
  · intro _
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro hle
    omega
  · exact Nat.zero_le _
  · intro m hm
    change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
    simp only [Ctl.init] at hm
    cases hm
  · intro h
    rcases h with h | h <;> omega

/-- The context of a step from an invariant state which has started is `0`. -/
theorem inout_ctx_eq_zero {base : Nat} {u : CSys} (hu : InoutInv base u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- A tick keeps the reference invariant. -/
theorem inoutRefInv_tick {s : State} (hs : InoutRefInv s) (c : Ctx) (d : Nat) (rd : Bool) :
    InoutRefInv (Step.apply s (.tick c d rd)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- A transient run keeps the reference invariant. -/
theorem inoutRefInv_spec {s : State} (hs : InoutRefInv s) (c : Ctx) (pc n cell w : Nat)
    (sc : List TChoice) (ds : Nat) :
    InoutRefInv (Step.apply s (.spec c pc n cell w sc ds)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- An ask of question `0` by context `0` from the unasked state asks it in this start. -/
theorem inoutRefInv_ask {s : State} (hs : InoutRefInv s)
    (hasked : s.asked = [] ∧ s.askedBy = []) :
    InoutRefInv (Step.apply s (.ask 0 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, Or.inr ⟨?_, ?_⟩, h11, h12, h13⟩
  · show s.asked ++ [0] = [0]
    rw [hasked.1]
    rfl
  · show s.askedBy ++ [(0, 0)] = [(0, 0)]
    rw [hasked.2]
    rfl

/-- A receive of context `0` at label `0` with a word payload keeps the reference
    invariant: the answer is recorded, and prompted only for question `0` after it
    was asked. -/
theorem inoutRefInv_recv {s : State} (hs : InoutRefInv s) {m : Msg} (hl : m.label = 0)
    (hp : m.payload < 2 ^ 64) :
    InoutRefInv (Step.apply s (.recv 0 m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_, h13⟩
  · show (∀ p ∈ (if (0, m.qid) ∈ s.askedBy then s.prompted ++ [(0, m)] else s.prompted),
      p.1 = 0 ∧ p.2.qid = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64)
    by_cases hmem : (0, m.qid) ∈ s.askedBy
    · simp only [hmem, ↓reduceIte]
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | rfl
      · exact h11 p hp
      · have hq : m.qid = 0 := by
          rcases h10 with ⟨-, hby⟩ | ⟨-, hby⟩
          · rw [hby] at hmem
            cases hmem
          · rw [hby] at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            exact hmem.2
        exact ⟨rfl, hq, hl, hp⟩
    · simp only [hmem, ↓reduceIte]
      exact h11
  · intro p hp
    change p ∈ s.received ++ [(0, m)] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl
    · exact h12 p hp
    · exact ⟨rfl, hl, hp⟩

/-- A crash keeps the reference invariant: it restarts context `0` in its start domain,
    with no cell, the durable words (all `0`) as words, and no question or answer. -/
theorem inoutRefInv_crash {s : State} (hs : InoutRefInv s) :
    InoutRefInv (Step.apply s .crash) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, -, -⟩ := hs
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

/-- A write-back keeps the reference invariant: the word written back is `0`. -/
theorem inoutRefInv_writeBack {s : State} (hs : InoutRefInv s) (l : Loc) :
    InoutRefInv (Step.apply s (.writeBack l)) := by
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

/-- A drain keeps the reference invariant: no device write is pending, so the word is unchanged
    and the pending list stays empty. -/
theorem inoutRefInv_drainDev {s : State} (hs : InoutRefInv s) (l : Loc) :
    InoutRefInv (Step.apply s (.drainDev l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, ?_, h10, h11, h12, ?_⟩
  · intro x
    show (if x = l then ((s.devPending.find? fun p => p.2.loc = l).elim (s.word x)
      (fun p => p.2.value)) else s.word x) = 0
    split
    · rw [h13]
      simp only [List.find?_nil, Option.elim_none]
      exact h6 x
    · exact h6 x
  · show (s.devPending.find? fun p => p.2.loc = l).elim s.dirty
      (fun p => (l, p.2.value) :: s.dirty) = []
    rw [h13]
    simp only [List.find?_nil, Option.elim_none]
    exact h9
  · show s.devPending.filter (fun p => p.2.loc ≠ l) = []
    rw [h13]
    rfl

/-- A partial reset keeps the reference invariant. -/
theorem inoutRefInv_resetDev {s : State} (hs : InoutRefInv s) (d : Ctx) :
    InoutRefInv (Step.apply s (.resetDev d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, h8, ?_, h10, h11, h12.1, rfl⟩
  · intro l
    show (if (List.range (l + 1)).any (fun b => match s.cells b with
        | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
        | none => false) then 0 else s.word l) = 0
    split
    · rfl
    · exact h6 l
  · intro l
    show (if (List.range (l + 1)).any (fun b => match s.cells b with
        | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
        | none => false) then 0 else s.durable l) = 0
    split
    · rfl
    · exact h7 l
  · have hd : (Step.apply s (.resetDev d)).dirty =
        s.dirty.filter (fun p => !((List.range (p.1 + 1)).any fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ p.1 < b + cell.size)
          | none => false)) := rfl
    rw [hd, h9]
    rfl

/-- Applying a send step changes no reference state. -/
theorem apply_send_eq_inout (s : State) (c : Ctx) (m : Msg) (ch : Nat) (rel : Bool)
    (a : Option Msg) : Step.apply s (.send c m ch rel a) = s := rfl

/-- An outside step at an ask-once text is a receive of context `0` at label `0`, a
    crash, a write-back, or a drain. -/
theorem outsideStep_inout_class {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hstable : h.stableHw = true)
    {s : State}
    (hs : InoutRefInv s) {r : Step}
    (hOut : OutsideStep (M.decl txt) h h.confined h.faults h.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    (∃ l, r = .writeBack l) ∨ (∃ l, r = .drainDev l) ∨ ∃ d, r = .resetDev d := by
  cases r <;> simp only [OutsideStep, F.outsideF, hf, hstable, Bool.false_eq_true, Bool.true_eq_false, false_or, false_and] at hOut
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
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))

/-- A reference step of a run of the ask-once family: the ask of context `0`, a send
    at label `0` with a word payload, its tick or touch, a receive of context `0` at
    label `0` with a word payload, a crash, a write-back, a transient run, or noise. -/
def AllowedStepInout (r : Step) : Prop :=
  r = .ask 0 0 ∨ (∃ v, r = .send 0 ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d _rd, r = .tick 0 d _rd) ∨ (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨ (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  (∃ cell w, r = .noise cell w) ∨ (∃ l, r = .drainDev l) ∨ (∃ d, r = .resetDev d) ∨
  ∃ c d, r = .clockJump c d

/-- An event of a step of the ask-once family. -/
def InoutEvForm (base : Nat) (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 (some (.ask 0 0)) true d cell w false) ∧
    (u.ctl 0).pc = base) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w true) ∧
    (u.ctl 0).pc = base + 1) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 2) ∨
  (∃ v d cell w, e = some (.act 0 (some (.send 0 ⟨0, 0, v⟩ 0 false none)) true d cell w
      false) ∧ (u.ctl 0).pc = base + 3 ∧ v < 2 ^ 64) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 4) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧
    (pc = base ∨ pc = base + 1 ∨ pc = base + 2 ∨ pc = base + 3 ∨ pc = base + 4)) ∨
  (∃ cell w, e = some (.noise cell w)) ∨ (∃ l, e = some (.env (.drainDev l))) ∨
  (∃ d, e = some (.env (.resetDev d))) ∨ ∃ c d, e = some (.clockJump c d)

/-- The steps a classified event emits are allowed steps. -/
theorem allowed_emit_inout {base : Nat} {u : CSys} {e : Option CEv}
    (he : @InoutEvForm base u e) :
    ∀ st ∈ CEv.emit e, AllowedStepInout st := by
  intro st hst
  rcases he with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨v, d, cell, w, rfl, -, hv⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ |
    ⟨d, rfl⟩ | ⟨c, d, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, true, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨v, rfl, hv⟩)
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
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl 
      ⟨cell, w, rfl⟩)))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
      (Or.inl ⟨l, rfl⟩))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨d, rfl⟩))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨c, d, rfl⟩)))))))))))

/-- Closing the branches of an invariant control changes no field but the (empty)
    branch list. -/
theorem ctlInv_atJoin {base : Nat} {l : Ctl} (hl : InoutCtlInv l) (code : Code) :
    InoutCtlInv (l.atJoin code) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hl
  have haj := ctl_atJoin_fields h8 code
  refine ⟨fun r hr => by rw [haj.2.1 r]; exact h1 r hr,
    by rw [haj.2.1 2]; exact h2, fun r => by rw [haj.2.2.1 r]; exact h3 r,
    fun r => by rw [haj.2.2.2.1 r]; exact h4 r,
    fun r => by rw [haj.2.2.2.2.1 r]; exact h5 r, h6, h7, haj.2.2.2.2.2.2,
    fun r hr => by rw [haj.2.2.2.2.2.1 r]; exact h9 r hr,
    fun m hm => h10 m (by rw [← haj.2.2.2.2.2.1 1]; exact hm),
    fun r hr => h11 r hr⟩

/-- An answer `newestReceived` returns was received, for the question asked. -/
theorem newestReceived_some_mem {s : State} {c : Ctx} {q : Nat} {m : Msg}
    (h : newestReceived s c q = some m) : (c, m) ∈ s.received ∧ m.qid = q := by
  obtain ⟨p, hget, hpm⟩ := Option.map_eq_some_iff.mp h
  have hmem : p ∈ (s.received.filter (fun p => decide (p.1 = c ∧ p.2.qid = q))).getLast? := by
    rw [hget]
    simp only [Option.mem_some]
  have hlast := List.mem_of_getLast? hmem
  rw [List.mem_filter] at hlast
  obtain ⟨hrec, hdec⟩ := hlast
  simp only [decide_eq_true_eq] at hdec
  refine ⟨?_, ?_⟩
  · rw [← hpm]
    have hpEq : p = (c, p.2) := by
      cases p with
      | mk a b =>
        simp only [Prod.mk.injEq]
        exact ⟨hdec.1, True.intro⟩
    rw [← hpEq]
    exact hrec
  · rw [← hpm]
    exact hdec.2

/-- No context has ended in an invariant state with context `0` started, so no run is
    final there. -/
theorem not_codeFinal_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {u : CSys} (hu : InoutInv base u) :
    ¬ CodeFinal (M.decl txt) u := by
  intro hfin
  have hstarted0 : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hended := hfin 0 hstarted0 (F.outsideF 0)
  rw [hu.1.2.1 0] at hended
  cases hended

end Gabbro.Core.Goal.M1.Inout
