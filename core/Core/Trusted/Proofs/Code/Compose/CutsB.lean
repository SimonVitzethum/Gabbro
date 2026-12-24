module

public import Core.Trusted.Proofs.Axiomatic.LegsRefutableB

/-
  The clean cuts of a link on B (`CleanCutB`) and the complete sessions (`SessionDoneB`): without any crash the session
  clause of `SystemKeptB` speaks of everything each end sees, sends that never arrive included; clean cuts exist after
  crashes of both ends and, where one end lives on, after every crash of the other that followed a complete session,
  again and again; a complete session occurs; a cut a delivered message crosses is none, nor is a crash in the middle of
  a session or of a sender whose last message was lost.
  Sessions no crash touched (`SessionWholeB`), as on A: every session is one where nothing crashes, so there the waiting
  clauses of `SystemKeptB` forbid every wait they would forbid without that premise; a crash that a clean cut followed
  leaves the session whole; a crash of one end in its middle does not.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Where no end of an authentic link crashes, everything each end sees on it from its first event on, up to any later
    event (and so up to a send that never arrives, and past it), walks the session of the link. -/
theorem systemKeptB_noCrash {E : Nat → Execution → Prop} {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw}
    {n : Nat} {w : Wiring} (h : SystemKeptB E codes decls hws n w) {xs : Nat → Execution} {dlv : DlvB}
    (hsys : SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlv) {l : Link}
    (hl : l ∈ w) (ha : (hws l.a).authenticLink = true) (hb : (hws l.b).authenticLink = true) {q : Nat}
    {ts : List (Nat × Bool × Nat × Nat)} (hse : (decls l.a).session l.ch₁ = some (q, false, ts))
    (hc : ∀ k ∈ [l.a, l.b], ∀ i, isCrash ((xs k).event i) = false) (k : Nat) (hk : k ∈ [l.a, l.b]) (m : Nat) :
    (walksSession ts 0 ((List.range m).filterMap (endStep l xs dlv k))).isSome := by
  have hpeer : ∀ c, isCrash ((xs (linkSide l k).2.2.1).event c) = false := by
    intro c
    unfold linkSide
    split
    · exact hc l.b (List.mem_cons_of_mem _ List.mem_cons_self) c
    · exact hc l.a List.mem_cons_self c
  exact (h.1 xs dlv hsys).1 l hl ha hb q ts hse k hk 0 0 m (cleanCutB_zero decls l xs dlv k)
    fun m' _ => ⟨fun _ => hc k hk m', fun _ c _ _ _ _ => hpeer c⟩

/-- Declarations of the session `ts` on channel `7`. -/
def cutDecls (ts : List (Nat × Bool × Nat × Nat)) (_ : Nat) : Decl :=
  { probDecl [] with session := fun ch => if ch = 7 then some (3, false, ts) else none }

theorem cutDecls_session {ts ts' : List (Nat × Bool × Nat × Nat)} {q : Nat}
    (h : (cutDecls ts oneLink.a).session oneLink.ch₁ = some (q, false, ts')) : ts' = ts := by
  change some (3, false, ts) = some (q, false, ts') at h
  cases h
  rfl

/-- The endless session "ask, answer". -/
def askSession : List (Nat × Bool × Nat × Nat) := [(0, false, 1, 1), (1, true, 1, 0)]

/-- Nothing after the end of a list of events is a crash. -/
theorem isCrash_late {evs : List Ev} {i : Nat} (h : evs.length ≤ i) : isCrash (evs[i]?) = false := by
  rw [List.getElem?_eq_none h]
  rfl

/-- Both ends crash; then program `1` sends question `1` on the link and program `0` receives it. -/
def cutExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.crash, .recv 0 ⟨3, 0, 0⟩] fun _ => 0
  else Execution.ofList [.crash, .send 0 ⟨1, 0, 0⟩ 8 false none] fun _ => 0

/-- The send of program `1` arrives at the second event of program `0`. -/
def cutDlv (k i j : Nat) : Bool := decide (k = 1 ∧ i = 1 ∧ j = 1)

theorem cutDlv_eq {k i j : Nat} (h : cutDlv k i j = true) : k = 1 ∧ i = 1 ∧ j = 1 := by
  simp only [cutDlv, decide_eq_true_eq] at h
  exact h

theorem cutExecs_crash {k i : Nat} (h : isCrash ((cutExecs k).event i) = true) : i = 0 := by
  unfold cutExecs at h
  split at h
  all_goals
    match i, h with
    | 0, _ => rfl
    | 1, h => cases h
    | i + 2, h => exact Bool.noConfusion (h.symm.trans (isCrash_late (Nat.le_add_left 2 i)))

/-- Satisfiable: the crashes of both ends are a clean cut, the message after them is the first of a new session, and the
    session of one message is complete. -/
theorem sessionDoneB_bothCrash_erfuellbar : CleanCutB (cutDecls [(0, true, 1, 0)]) oneLink cutExecs cutDlv 0 0 0 ∧
    isCrash ((cutExecs 0).event 0) = true ∧ isCrash ((cutExecs 1).event 0) = true ∧
    SessionDoneB (cutDecls [(0, true, 1, 0)]) oneLink cutExecs cutDlv 0 := by
  have hz := cleanCutB_zero (cutDecls [(0, true, 1, 0)]) oneLink cutExecs cutDlv 0
  refine ⟨hz, rfl, rfl, 1, 0, .again hz ⟨by omega, show 1 ≤ 2 by omega, fun m h1 h2 => by omega, 3, [(0, true, 1, 0)],
    rfl, rfl⟩ (Nat.le_refl 0) rfl fun i' j' h => ?_, fun i' j' h => ?_, show 1 ≤ 2 by omega, Nat.le_refl _,
    fun m h1 h2 => ?_, 3, [(0, true, 1, 0)], rfl, rfl⟩
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    all_goals
      have h := cutDlv_eq h
      omega
  · cases h with
    | fresh hi _ _ =>
      rcases hi with hi | hi
      · omega
      · have := cutExecs_crash hi
        omega
    | again _ hs _ hj hu =>
      have h2 : i' ≤ 2 := hs.2.1
      have h0 := cutExecs_crash hj
      have h1 := hu 1 1 (Or.inr ⟨rfl, rfl⟩)
      omega
    | peer _ _ hi _ _ =>
      have := cutExecs_crash hi
      omega
  · have h2' : m < 2 := h2
    omega

/-- Program `0` asks; program `1` receives the question and goes on with the events `r`. -/
def askedExecs (r : List Ev) (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] fun _ => 0
  else Execution.ofList (.recv 0 ⟨4, 0, 0⟩ :: r) fun _ => 0

/-- Where program `0` only asked and nothing of what program `1` did then arrived, the start is the only clean cut: not
    a crash of program `1` before it answers, nor one after its answer was lost, since program `0` still waits. -/
theorem askedExecs_lastCut {r : List Ev} {i j : Nat}
    (h : CleanCutB (cutDecls askSession) oneLink (askedExecs r) linkedDlv 0 i j) : i = 0 ∧ j = 0 := by
  have hc : ∀ i, isCrash ((askedExecs r 0).event i) = false := fun i => by
    match i with
    | 0 => rfl
    | i + 1 =>
      exact isCrash_late (evs := [Ev.send 0 ⟨1, 0, 0⟩ 7 false none]) (Nat.le_add_left 1 i)
  have hx : ∀ {i j}, UncrossedB oneLink (askedExecs r) linkedDlv 0 i j → (0 < i ↔ 0 < j) :=
    fun hu => hu 0 0 (Or.inl ⟨rfl, rfl⟩)
  induction h with
  | fresh hi _ hu =>
    have h1 := hx hu
    rcases hi with hi | hi
    · omega
    · exact Bool.noConfusion (hi.symm.trans (hc _))
  | @again i₀ j₀ i j _ hs _ hj hu ih =>
    obtain ⟨rfl, rfl⟩ := ih
    obtain ⟨-, h1, -, q, ts, hse, hw⟩ := hs
    have h1 : i ≤ 1 := h1
    have h2 := hx hu
    rcases Nat.eq_zero_or_pos j with rfl | h3
    · cases (show false = true from hj)
    · obtain rfl : i = 1 := by omega
      rw [cutDecls_session hse] at hw
      cases (show some 1 = some 0 from hw)
  | peer _ _ hi _ _ => exact Bool.noConfusion (hi.symm.trans (hc _))

/-- A session whose question got no answer is not complete: waiting for ever in its middle is not excused. -/
theorem sessionDoneB_midway_refutable :
    ¬ SessionDoneB (cutDecls askSession) oneLink (askedExecs []) linkedDlv 0 := by
  rintro ⟨i, j, h, -, -, -, -, q, ts, hse, hw⟩
  obtain ⟨rfl, rfl⟩ := askedExecs_lastCut h
  rw [cutDecls_session hse] at hw
  cases (show some 1 = some 0 from hw)

/-- Program `0` asks, takes the answer and crashes, twice, while program `1` answers and lives on. -/
def reconnectExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none, .recv 0 ⟨3, 0, 0⟩, .crash,
    .send 0 ⟨1, 0, 0⟩ 7 false none, .recv 0 ⟨3, 0, 0⟩, .crash] fun _ => 0
  else Execution.ofList [.recv 0 ⟨4, 0, 0⟩, .send 0 ⟨1, 0, 0⟩ 8 false none, .recv 0 ⟨4, 0, 0⟩,
    .send 0 ⟨1, 0, 0⟩ 8 false none] fun _ => 0

/-- Every message of the two rounds arrives. -/
def reconnectDlv (k i j : Nat) : Bool :=
  decide ((k = 0 ∧ (i = 0 ∧ j = 0 ∨ i = 3 ∧ j = 2)) ∨ (k = 1 ∧ (i = 1 ∧ j = 1 ∨ i = 3 ∧ j = 4)))

theorem reconnectDlv_eq {k i j : Nat} (h : reconnectDlv k i j = true) :
    (k = 0 ∧ (i = 0 ∧ j = 0 ∨ i = 3 ∧ j = 2)) ∨ (k = 1 ∧ (i = 1 ∧ j = 1 ∨ i = 3 ∧ j = 4)) := by
  simp only [reconnectDlv, decide_eq_true_eq] at h
  exact h

theorem reconnectExecs_noCrash (i : Nat) : isCrash ((reconnectExecs 1).event i) = false := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | i + 4 =>
    exact isCrash_late (evs := [.recv 0 ⟨4, 0, 0⟩, .send 0 ⟨1, 0, 0⟩ 8 false none, .recv 0 ⟨4, 0, 0⟩,
      .send 0 ⟨1, 0, 0⟩ 8 false none]) (Nat.le_add_left 4 i)

/-- Satisfiable, and repeatable: the crash of a client after a complete session, while its server stays up, is a clean
    cut, and so is its crash after the next complete session; so the session is whole from there on. -/
theorem cleanCutB_reconnect_erfuellbar :
    CleanCutB (cutDecls askSession) oneLink reconnectExecs reconnectDlv 0 2 2 ∧
      CleanCutB (cutDecls askSession) oneLink reconnectExecs reconnectDlv 0 5 4 := by
  have h2 : CleanCutB (cutDecls askSession) oneLink reconnectExecs reconnectDlv 0 2 2 :=
    .peer (cleanCutB_zero _ _ _ _ _) (by omega) rfl ⟨by omega, show 2 ≤ 4 by omega,
      fun m _ _ => reconnectExecs_noCrash m, 3, askSession, rfl, rfl⟩ fun i' j' h => by
        rcases h with ⟨h, -⟩ | ⟨h, -⟩
        all_goals
          have h := reconnectDlv_eq h
          omega
  refine ⟨h2, .peer h2 (by omega) rfl ⟨by omega, show 4 ≤ 4 by omega,
    fun m _ _ => reconnectExecs_noCrash m, 3, askSession, rfl, rfl⟩ fun i' j' h => ?_⟩
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  all_goals
    have h := reconnectDlv_eq h
    omega

/-- Program `0` asks and crashes; program `1` receives the question and answers. -/
def goneExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none, .crash] fun _ => 0
  else Execution.ofList [.recv 0 ⟨4, 0, 0⟩, .send 0 ⟨1, 0, 0⟩ 8 false none] fun _ => 0

/-- A crash of the sender of a lost last message is no clean cut: its peer still waits for the message. A crash of the
    peer that never took it is one: the sender waits for nothing and lives on. -/
theorem cleanCutB_lostLast :
    (∀ i, ¬ CleanCutB (cutDecls askSession) oneLink (askedExecs [.send 0 ⟨1, 0, 0⟩ 8 false none, .crash]) linkedDlv 0
      i 2) ∧ CleanCutB (cutDecls askSession) oneLink goneExecs linkedDlv 0 1 2 := by
  refine ⟨fun i h => absurd (askedExecs_lastCut h).2 (by omega), .peer (cleanCutB_zero _ _ _ _ _) (by omega) rfl
    ⟨by omega, show 2 ≤ 2 by omega, fun m h1 h2 => ?_, 3, askSession, rfl, rfl⟩ fun i' j' h => ?_⟩
  · obtain rfl : m = 1 := by omega
    rfl
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    all_goals
      have h := linkedDlv_eq h
      omega

/-- Program `0` sends and crashes; program `1` crashes and then receives the message. -/
def staleExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none, .crash] fun _ => 0
  else Execution.ofList [.crash, .recv 0 ⟨4, 0, 0⟩] fun _ => 0

/-- No message crosses a clean cut. -/
theorem CleanCutB.uncrossed {decls : Nat → Decl} {l : Link} {xs : Nat → Execution} {dlv : DlvB} {k i j : Nat}
    (h : CleanCutB decls l xs dlv k i j) : UncrossedB l xs dlv k i j := by
  cases h with
  | fresh _ _ h => exact h
  | again _ _ _ _ h => exact h
  | peer _ _ _ _ h => exact h

/-- Satisfiable: a crash of the callee while the request to it is in flight leaves the session whole: the request, sent
    after the caller's side of the cut, arrives after the callee's (as A's `sessionWhole_inFlight_erfuellbar`). -/
theorem sessionWholeB_inFlight_erfuellbar (decls : Nat → Decl) : SessionWholeB decls oneLink
    (fun k => if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] fun _ => 0
      else Execution.ofList [.crash, .recv 0 ⟨4, 0, 0⟩] fun _ => 0) fun k i j => decide (k = 0 ∧ i = 0 ∧ j = 1) := by
  refine ⟨0, 0, cleanCutB_zero _ _ _ _ _, fun i hi => isCrash_late hi, fun j hj => ?_⟩
  match j, hj with
  | 1, _ => rfl
  | j + 2, _ => exact isCrash_late (Nat.le_add_left 2 j)

/-- The crashes of both ends are no clean cut when a message sent before the one arrived after the other. -/
theorem cleanCutB_stale_refutable (decls : Nat → Decl) :
    ¬ CleanCutB decls oneLink staleExecs (fun k i j => decide (k = 0 ∧ i = 0 ∧ j = 1)) 0 1 0 := by
  intro h
  exact absurd ((h.uncrossed 0 1 (Or.inl ⟨rfl, rfl⟩)).1 Nat.zero_lt_one) (Nat.not_lt_zero 1)

/-- Where no end of a link crashes, its session is whole. -/
theorem sessionWholeB_noCrash {decls : Nat → Decl} {l : Link} {xs : Nat → Execution} {dlv : DlvB}
    (ha : ∀ i, isCrash ((xs l.a).event i) = false) (hb : ∀ i, isCrash ((xs l.b).event i) = false) :
    SessionWholeB decls l xs dlv :=
  ⟨0, 0, cleanCutB_zero decls l xs dlv l.a, fun i _ => ha i, fun j _ => hb j⟩

/-- In a fair chain without a crash no group waits for ever, whatever its links: the clause is the one without the
    premises about sessions and clean cuts. -/
theorem systemKeptB_noCrash_waits {E : Nat → Execution → Prop} {codes : Nat → Code} {decls : Nat → Decl}
    {hws : Nat → Hw} {n : Nat} {w : Wiring} (h : SystemKeptB E codes decls hws n w) {xs : Nat → Nat → Execution}
    {dlvs : Nat → DlvB}
    (hch : SysChainB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlvs)
    (hf : SystemFairB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlvs
      (fun k => (decls k).delivers) fun k => (hws k).lineDelivered)
    (hc : ∀ t k i, isCrash ((xs t k).event i) = false) :
    ¬ ∃ (t₀ : Nat) (g : List (Nat × Ctx)), g ≠ [] ∧
      (∀ t k i x, (∃ p ∈ g, p.1 = x.prog ∧ p.2 = x.dst) → ExpectedSendB w codes hws xs t₀ t k i x →
        ∃ t' j, dlvs t' k i j = true) ∧ ∀ p ∈ g, p.1 < n ∧
      ((∃ p' ∈ g, (∀ t i msg, t₀ ≤ t → (xs t₀ p.1).size ≤ i → (xs t p.1).event i = some (.recv p.2 msg) →
          ¬ w.Feeds p'.1 p.1 p.2 msg.qid) ∧
        ∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnB w (codes p.1) (hws p.1) p.1 p'.1 (xs t' p.1) p.2) ∨
      (∃ l ∈ w, ∃ x ∈ Wiring.out [l] p.1, (∀ t i msg, t₀ ≤ t → (xs t₀ p.1).size ≤ i →
          (xs t p.1).event i = some (.recv p.2 msg) → ¬ Wiring.Feeds [l] x.prog p.1 p.2 msg.qid) ∧
        (∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnB [l] (codes p.1) (hws p.1) p.1 x.prog (xs t' p.1) p.2) ∧
        (∀ t, t₀ ≤ t → ¬ (xs t x.prog).NotEnded x.dst) ∧
        ¬ ∃ t₁, ∀ t, t₁ ≤ t → SessionDoneB decls l (xs t) (dlvs t) p.1)) := by
  rintro ⟨t₀, g, hg, he, hp⟩
  have hne : ∀ t k i, (xs t k).event i ≠ some .crash ∧ (xs t k).event i ≠ some .crashWarm := fun t k i =>
    ⟨fun h1 => Bool.noConfusion ((congrArg isCrash h1).symm.trans (hc t k i)),
      fun h1 => Bool.noConfusion ((congrArg isCrash h1).symm.trans (hc t k i))⟩
  have hw : ∀ l t, SessionWholeB decls l (xs t) (dlvs t) := fun l t => sessionWholeB_noCrash (hc t l.a) (hc t l.b)
  refine h.2.2 xs dlvs hch hf ⟨t₀, g, hg, fun t _ p _ i _ => hne t p.1 i, fun t k i x hj hx _ =>
    ⟨fun s i' _ _ => hne s k i', he t k i x hj hx⟩, fun p hpg => ⟨(hp p hpg).1, ?_⟩⟩
  rcases (hp p hpg).2 with ⟨p', hp', hr, hst⟩ | ⟨l, hl, x, hx, hr, hst, hen, hd⟩
  · exact Or.inl ⟨p', hp', hr, hst, fun l _ t _ _ => hw l t⟩
  · exact Or.inr ⟨l, hl, x, hx, hr, hst, fun t ht => ⟨hen t ht, hw l t⟩, hd⟩

/-- Where nothing crashed, every group that waits can be extended until a member advances, whatever its links. -/
theorem systemKeptB_noCrash_extends {E : Nat → Execution → Prop} {codes : Nat → Code} {decls : Nat → Decl}
    {hws : Nat → Hw} {n : Nat} {w : Wiring} (h : SystemKeptB E codes decls hws n w) {xs : Nat → Execution}
    {dlv : DlvB} (hsys : SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlv)
    (hc : ∀ k i, isCrash ((xs k).event i) = false) {g : List (Nat × Ctx)} (hg : g ≠ [])
    (hwait : ∀ p ∈ g, p.1 < n ∧ ∃ p' ∈ g, WaitsOnB w (codes p.1) (hws p.1) p.1 p'.1 (xs p.1) p.2) :
    ∃ ys dlv', SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w ys dlv' ∧
      (∀ k i, k < n → (xs k).size ≤ i → (ys k).event i ≠ some .crash ∧ (ys k).event i ≠ some .crashWarm ∧
        ((sendWire w ys k i).isSome → ∃ j, dlv' k i j = true)) ∧
      (∀ k, k < n → (xs k).Extends (ys k)) ∧ (∀ k i j, dlv k i j = true → dlv' k i j = true) ∧
      ∃ p ∈ g, ∃ i, (xs p.1).size ≤ i ∧ (ys p.1).AdvancesIn (decls p.1).outside p.2 i := by
  obtain ⟨ys, dlv', h1, h2, h3, h4, -, h5⟩ := (h.1 xs dlv hsys).2 g hg hwait
    fun l _ _ _ _ _ _ => sessionWholeB_noCrash (hc l.a) (hc l.b)
  exact ⟨ys, dlv', h1, h2, h3, h4, h5⟩

/-- Satisfiable, and an earlier crash excuses nothing: after the crashes of both ends the session is whole. -/
theorem sessionWholeB_bothCrash_erfuellbar (decls : Nat → Decl) : isCrash ((cutExecs 0).event 0) = true ∧
    isCrash ((cutExecs 1).event 0) = true ∧ SessionWholeB decls oneLink cutExecs cutDlv := by
  refine ⟨rfl, rfl, 0, 0, cleanCutB_zero _ _ _ _ _, fun i hi => ?_, fun i hi => ?_⟩
  all_goals
    by_contra h
    have := cutExecs_crash (Bool.eq_true_of_not_eq_false h)
    omega

/-- A crash of the callee before it replied breaks the session while the caller goes on: this wait is excused. -/
theorem sessionWholeB_crashMidway_refutable :
    ¬ SessionWholeB (cutDecls askSession) oneLink (askedExecs [.crash]) linkedDlv := by
  rintro ⟨i, j, hcut, -, hb⟩
  obtain ⟨rfl, rfl⟩ := askedExecs_lastCut hcut
  cases (show true = false from hb 1 Nat.zero_lt_one)

end Gabbro.Core.Axiomatic
