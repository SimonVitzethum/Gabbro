module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.Decl
public import Core.Trusted.Proofs.K3.M1.Conc.Session.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The generalised session facts, machine-A invariant and event form (assignment
  K3-W5 r4): one parameter `outFirst` says whether the body at address `1`
  first sends (`p_sessC`) or first asks (`p_sessA`, `p_sessB`); addresses
  `2 .. 5` (`take`, `msgPayload`, `send`, `jump`) and every declaration default
  are shared. The reference invariant differs only in the asked form: with the
  send first nothing is ever asked, with the ask first question `0` is asked
  once in each start. The output-first instances are `SessOutInv` and
  `SessOutEvForm`; the classification over this parameter is in `GenActA.lean`.
-/

/-- The facts about a code model at a session text, generalised over whether
    the body first sends or first asks: the five body instructions (the first
    by the parameter), every other field at its empty-script default. -/
structure SessGenFacts (outFirst : Bool) (base : Nat) (M : CodeModel) (txt : String) : Prop where
  codeEq : M.code txt = elaborateText txt
  entryEq : ∀ c, (M.code txt).entry c = 4
  instrFirst : (M.code txt).instr base =
    if outFirst then some (.send 0 2 0 0 false none) else some (.ask 0)
  instrTake : (M.code txt).instr base + 1 = some (.take 1 0)
  instrMsg : (M.code txt).instr base + 2 = some (.msgPayload 2 1)
  instrSend : (M.code txt).instr base + 3 = some (.send 0 2 0 0 false none)
  instrJump : (M.code txt).instr base + 4 = some (.jump (base + 1))
  instrCases : ∀ pc i, (M.code txt).instr pc = some i →
    (pc = base ∧ i = (if outFirst then .send 0 2 0 0 false none else .ask 0)) ∨
      (pc = base + 1 ∧ i = .take 1 0) ∨ (pc = base + 2 ∧ i = .msgPayload 2 1) ∨
      (pc = base + 3 ∧ i = .send 0 2 0 0 false none) ∨ (pc = base + 4 ∧ i = .jump (base + 1))
  instrNoneAbove : ∀ pc, base + 5 ≤ pc → (M.code txt).instr pc = none
  instrNoneBelow : ∀ pc, pc < base → (M.code txt).instr pc = none
  outsideF : ∀ c, (M.decl txt).outside c = false
  qlabelF : ∀ q, (M.decl txt).qlabel q = 0
  protocolF : ∀ ch, (M.decl txt).protocol ch = none
  reachF : ∀ c, (M.decl txt).reach c = none
  budgetF : ∀ d, (M.decl txt).budget d = none
  memLimitF : ∀ d, (M.decl txt).memLimit d = none
  holdLimitF : ∀ l, (M.decl txt).holdLimit l = none
  recoverF : ∀ w, (M.decl txt).recover w = true
  constDurationF : (M.decl txt).constDuration = none
  deterministicF : (M.decl txt).deterministic = false
  faultsF : (M.decl txt).faults = none
  randomF : ∀ q, (M.decl txt).random q = []
  endsF : (M.decl txt).ends = []
  terminatesF : ∀ c, (M.decl txt).terminates c = false
  expectedF : ∀ c, (M.decl txt).expected c = none
  privacyF : ∀ q, (M.decl txt).privacy q = none
  guessF : ∀ q, (M.decl txt).guess q = none
  shareF : ∀ d, (M.decl txt).share d = none
  clearanceF : ∀ c, (M.decl txt).clearance c = 0
  levelF : ∀ d, (M.decl txt).level d = 0
  releaseF : ∀ c ch, (M.decl txt).release c ch = false
  switchesF : ∀ d e, (M.decl txt).switches d e = decide (d = e)
  deviceF : ∀ c, (M.decl txt).device c = false
  domainsF : ∀ c, M.initDom txt c = 0
  durableF : durableOfText txt = none

/-- The generalised facts at `p_sessC` (send first) from its `SessFactsOut`. -/
theorem sessGenFacts_p_sessC {M : CodeModel} (hE : M.elaborate = elaborateText) :
    SessGenFacts true pSessCD.length M p_sessC := by
  have F := sessFactsOut_p_sessC hE
  refine ⟨F.codeEq, F.entryEq, F.instrSend0, F.instrTake, F.instrMsg, F.instrSend,
    F.instrJump, ?_, F.instrNoneAbove, F.instrNoneBelow, F.outsideF, F.qlabelF,
    F.protocolF, F.reachF, F.budgetF, F.memLimitF, F.holdLimitF, F.recoverF,
    F.constDurationF, F.deterministicF, F.faultsF, F.randomF, F.endsF, F.terminatesF,
    F.expectedF, F.privacyF, F.guessF, F.shareF, F.clearanceF, F.levelF, F.releaseF,
    F.switchesF, F.deviceF, F.domainsF, F.durableF⟩
  intro pc i hi
  rcases F.instrCases pc i hi with h | h | h | h | h
  · exact Or.inl ⟨h.1, by simp only [h.2, ↓reduceIte]⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- The generalised facts at `p_sessA` (ask first) from its `SessFacts`. -/
theorem sessGenFacts_p_sessA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    SessGenFacts false Session.pSessAD.length M p_sessA := by
  have F := Session.sessFacts_p_sessA hE
  refine ⟨F.codeEq, F.entryEq, F.instrAsk, F.instrTake, F.instrMsg, F.instrSend,
    F.instrJump, ?_, F.instrNoneAbove, F.instrNoneBelow, F.outsideF, F.qlabelF,
    F.protocolF, F.reachF, F.budgetF, F.memLimitF, F.holdLimitF, F.recoverF,
    F.constDurationF, F.deterministicF, F.faultsF, F.randomF, F.endsF, F.terminatesF,
    F.expectedF, F.privacyF, F.guessF, F.shareF, F.clearanceF, F.levelF, F.releaseF,
    F.switchesF, F.deviceF, F.domainsF, F.durableF⟩
  intro pc i hi
  rcases F.instrCases pc i hi with h | h | h | h | h
  · exact Or.inl ⟨h.1, by rw [h.2]; rfl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- The reference invariant of the session body, generalised over the parameter:
    the asked form is empty with the send first, and empty or the single ask of
    question `0` with the ask first. -/
def SessGenRefInv (outFirst : Bool) (s : State) : Prop :=
  (∀ c, s.started c = decide (c = 0)) ∧ (∀ c, s.ended c = false) ∧
  (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  (∀ l, s.cells l = none) ∧ (∀ l, s.word l = 0) ∧ (∀ l, s.durable l = 0) ∧
  s.durRegion = none ∧ s.dirty = [] ∧
  ((s.asked = [] ∧ s.askedBy = []) ∨
    (outFirst = false ∧ s.asked = [0] ∧ s.askedBy = [(0, 0)])) ∧
  (∀ p ∈ s.prompted, p.1 = 0 ∧ p.2.qid = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  (∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  s.devPending = [] ∧ s.devCache = []

/-- The invariant of the session body over machine A, generalised over the
    parameter: context `0` alone started, at one of the five body addresses,
    message register `1` holding only an answer, register `2` the payload of
    the held answer at the send and jump addresses (and at the head with the
    send first, where it is `0` with no answer held). -/
def SessGenInv (outFirst : Bool) (base : Nat) (u : CSys) : Prop :=
  SessGenRefInv outFirst u.ref ∧
  ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 ∨ (u.ctl 0).pc = base + 2 ∨
    (u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = base ∧ Session.SessCtlZeroInv (u.ctl c)) ∧
  Session.SessCtlInv (u.ctl 0) ∧
  ((u.ctl 0).pc = base → u.ref.askedBy = [] ∧ u.ref.asked = [] ∧
    (u.ctl 0).msg 1 = none ∧ (u.ctl 0).taken 1 = 0 ∧ (u.ctl 0).reg 2 = 0) ∧
  (base + 1 ≤ (u.ctl 0).pc → (u.ref.askedBy = [] ∧ u.ref.asked = []) ∨
    (outFirst = false ∧ u.ref.askedBy = [(0, 0)] ∧ u.ref.asked = [0])) ∧
  (u.ctl 0).taken 1 ≤ u.ref.received.length ∧
  (∀ m, (u.ctl 0).msg 1 = some m → (0, m) ∈ u.ref.received) ∧
  ((((u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4) ∨ (outFirst = true ∧ (u.ctl 0).pc = base)) →
    (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload)

/-- The invariant of the output-first session body over machine A. -/
def SessOutInv (base : Nat) (u : CSys) : Prop := SessGenInv true base u

/-- An event of a step of the session body, generalised over the parameter:
    the ask or the first send at the head address `1` by the parameter, then
    the take, payload read, send and jump of the loop, an environment receive,
    crash or write-back, a transient run, or noise. -/
def SessGenEvForm (outFirst : Bool) (base : Nat) (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 (some (.ask 0 0)) true d cell w false) ∧
    (u.ctl 0).pc = base ∧ outFirst = false) ∨
  (∃ v d cell w, e = some (.act 0 (some (.send 0 ⟨0, 0, v⟩ 0 false none)) true d cell w
      false) ∧ (u.ctl 0).pc = base ∧ outFirst = true ∧ v < 2 ^ 64) ∨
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
    ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 ∨ (u.ctl 0).pc = base + 2 ∨
      (u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4)) ∨
  ∃ cell w, e = some (.noise cell w)

/-- The event form of the output-first session body. -/
def SessOutEvForm (base : Nat) (u : CSys) (e : Option CEv) : Prop := SessGenEvForm true base u e

/-- The reference invariant at the start of a generalised session text. -/
theorem sessGenRefInv_init {M : CodeModel} {txt : String} {outFirst : Bool} {base : Nat}
    (F : SessGenFacts outFirst base M txt) : SessGenRefInv outFirst (M.start txt) := by
  refine ⟨fun c => rfl, fun c => rfl, fun c => F.domainsF c, fun c => F.domainsF c,
    fun l => rfl, fun l => rfl, fun l => rfl, F.durableF, rfl, Or.inl ⟨rfl, rfl⟩,
    ?_, ?_, rfl, rfl⟩
  · intro p hp
    cases hp
  · intro p hp
    cases hp

/-- The start state of a generalised session text keeps the invariant. -/
theorem sessGenInv_init {M : CodeModel} {txt : String} {outFirst : Bool} {base : Nat}
    (F : SessGenFacts outFirst base M txt) : SessGenInv outFirst base (M.init txt) := by
  have hpcinit : ((M.init txt).ctl 0).pc = base :=
    F.entryEq 0
  refine ⟨sessGenRefInv_init F, Or.inl hpcinit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c _
    refine ⟨?_, Session.sessCtlZeroInv_init⟩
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
    rcases h with (h | h) | ⟨-, h⟩
    · omega
    · omega
    · rfl

/-- The context of a step from a generalised invariant state which has started
    is `0`. -/
theorem sessGen_ctx_eq_zero {outFirst : Bool} {base : Nat} {u : CSys} (hu : SessGenInv outFirst base u)
    {c : Ctx} (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- A tick keeps the generalised reference invariant. -/
theorem sessGenRefInv_tick {outFirst : Bool} {s : State} (hs : SessGenRefInv outFirst s)
    (c : Ctx) (d : Nat) (rd : Bool) :
    SessGenRefInv outFirst (Step.apply s (.tick c d rd)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- A transient run keeps the generalised reference invariant. -/
theorem sessGenRefInv_spec {outFirst : Bool} {s : State}
    (hs : SessGenRefInv outFirst s) (c : Ctx) (pc n cell w : Nat)
    (sc : List TChoice) (ds : Nat) :
    SessGenRefInv outFirst (Step.apply s (.spec c pc n cell w sc ds)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- An ask of question `0` by context `0` from the unasked state asks it in this
    start (the ask-first parameter). -/
theorem sessGenRefInv_ask {s : State} (hs : SessGenRefInv false s)
    (hasked : s.asked = [] ∧ s.askedBy = []) :
    SessGenRefInv false (Step.apply s (.ask 0 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11, h12, h13, h14⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, Or.inr ⟨rfl, ?_, ?_⟩, h11, h12, h13, h14⟩
  · show s.asked ++ [0] = [0]
    rw [hasked.1]
    rfl
  · show s.askedBy ++ [(0, 0)] = [(0, 0)]
    rw [hasked.2]
    rfl

/-- A receive of context `0` at label `0` with a word payload keeps the
    generalised reference invariant: the answer is recorded, and prompted only
    for question `0` after it was asked (which happens only with the ask
    first). -/
theorem sessGenRefInv_recv {outFirst : Bool} {s : State}
    (hs : SessGenRefInv outFirst s) {m : Msg} (hl : m.label = 0)
    (hp : m.payload < 2 ^ 64) :
    SessGenRefInv outFirst (Step.apply s (.recv 0 m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_, h13, h14⟩
  · show (∀ p ∈ (if (0, m.qid) ∈ s.askedBy then s.prompted ++ [(0, m)] else s.prompted),
      p.1 = 0 ∧ p.2.qid = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64)
    by_cases hmem : (0, m.qid) ∈ s.askedBy
    · simp only [hmem, ↓reduceIte]
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | rfl
      · exact h11 p hp
      · have hq : m.qid = 0 := by
          rcases h10 with ⟨-, hby⟩ | ⟨-, -, hby⟩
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

/-- A crash keeps the generalised reference invariant: it restarts context `0`
    in its start domain, with no cell, the durable words (all `0`) as words,
    and no question or answer. -/
theorem sessGenRefInv_crash {outFirst : Bool} {s : State}
    (hs : SessGenRefInv outFirst s) :
    SessGenRefInv outFirst (Step.apply s .crash) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, -⟩ := hs
  refine ⟨fun c => rfl, fun c => rfl, fun c => h4 c, h4, ?_, fun l => h7 l, h7, h8, rfl,
    Or.inl ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl⟩
  · intro l
    show (s.cells l).map (fun cell => { cell with state := CellState.freed }) = none
    rw [h5 l]
    rfl
  · intro p hp
    cases hp
  · intro p hp
    cases hp

/-- A write-back keeps the generalised reference invariant: the word written
    back is `0`. -/
theorem sessGenRefInv_writeBack {outFirst : Bool} {s : State}
    (hs : SessGenRefInv outFirst s) (l : Loc) :
    SessGenRefInv outFirst (Step.apply s (.writeBack l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, ?_, h10, h11, h12, h13, h14⟩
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

/-- No context has ended in a generalised invariant state with context `0`
    started, so no run is final there. -/
theorem not_codeFinal_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {u : CSys} (hu : SessGenInv outFirst base u) :
    ¬ CodeFinal (M.decl txt) u := by
  intro hfin
  have hstarted0 : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hended := hfin 0 hstarted0 (F.outsideF 0)
  rw [hu.1.2.1 0] at hended
  cases hended

/-- An outside step at a generalised session text is a receive of context `0`
    at label `0`, a crash, or a write-back. -/
theorem outsideStep_sessGen_class {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) {s : State}
    (hs : SessGenRefInv outFirst s) {r : Step}
    (hOut : OutsideStep (M.decl txt) h h.confined h.faults h.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    ∃ l, r = .writeBack l := by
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
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · obtain ⟨-, c1, v1, hp, -⟩ := hOut
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp
    cases hp

/-- The steps a generalised classified event emits are allowed steps of the
    session body (the shared `Session.AllowedStepSess`). -/
theorem allowed_emit_sessGen {outFirst : Bool} {base : Nat} {u : CSys} {e : Option CEv}
    (he : SessGenEvForm outFirst base u e) :
    ∀ st ∈ CEv.emit e, Session.AllowedStepSess st := by
  intro st hst
  rcases he with (⟨d, cell, w, rfl, -, -⟩ | ⟨v, d, cell, w, rfl, -, -, hv⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨v, d, cell, w, rfl, -, hv⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨v, rfl, hv⟩)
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
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨cell, w, rfl⟩)))))))

end Gabbro.Core.Goal.M1.Session2
