module

public import Core.Trusted.Proofs.Code.Compose.NonVacuous

/-
  The clean cuts of a link on A (`CleanCut`) and the complete sessions (`SessionDone`): without any crash the session
  clause of `SystemKept` speaks of the whole trace of every link; clean cuts exist after crashes of both ends, where one
  end lives on, after every crash of the other that followed a complete session, again and again, and after a crash of
  the callee while the request to it was in flight; a complete session occurs. A cut a delivered message crosses, a
  session that stands in the middle, and a crash of a sender whose last message was lost are none.
  Sessions no crash touched (`SessionWhole`): every session is one in a run without crashes, so there the waiting
  clauses of `SystemKept` forbid every wait they would forbid without that premise; a crash long ago that a clean cut
  followed leaves the session whole; a crash of one end in its middle does not, until the other end starts anew.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The start of a system run is a clean cut of every link. -/
theorem cleanCut_start (decls : Nat → Decl) (l : Link) (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv) (t : Nat) : CleanCut decls l state label t fun _ => 0 :=
  .fresh (fun _ => ⟨Nat.zero_le t, Or.inl rfl⟩) fun _ i j _ _ =>
    ⟨fun h => absurd h (Nat.not_lt_zero i), fun h => absurd h (Nat.not_lt_zero j)⟩

/-- The ends of a link are its two programs. -/
theorem linkEnd_noCrash {l : Link} {e : Nat → Option CEv} (h : ¬ CrashLabel (e l.a) ∧ ¬ CrashLabel (e l.b)) (d : Bool) :
    ¬ CrashLabel (e (linkEnd l d).1) := by
  cases d
  · exact h.1
  · exact h.2

/-- As long as no end of an authentic link crashes, the messages of the whole run up to there walk its session. -/
theorem systemKept_noCrash {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw} {n : Nat} {w : Wiring}
    {u₀ : Nat → CSys} (h : SystemKept codes decls hws n w u₀) {state : Nat → (Nat → CSys) × Buffer}
    {label : Nat → Nat → Option CEv} (h0 : state 0 = (u₀, []))
    (hs : ∀ t, SysStep codes decls hws n w (state t) (label t) (state (t + 1))) {l : Link} (hl : l ∈ w)
    (ha : (hws l.a).authenticLink = true) (hb : (hws l.b).authenticLink = true) {q : Nat}
    {ts : List (Nat × Bool × Nat × Nat)} (hse : (decls l.a).session l.ch₁ = some (q, false, ts)) {t : Nat}
    (hc : ∀ s, s < t → ¬ CrashLabel (label s l.a) ∧ ¬ CrashLabel (label s l.b)) :
    (walksSession ts 0 (linkStretch l label (fun _ => 0) t)).isSome :=
  (h state label h0 hs).2.1 l hl ha hb q ts _ t hse (cleanCut_start decls l state label t)
    fun d s _ hst => linkEnd_noCrash (hc s hst) d

/-- The link of the examples: channel, question and context `0` at both ends. -/
def cutLink : Link := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

/-- A send of question `0` on channel `0`. -/
def cutSend : Option CEv := some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true 0 0 0 false)

/-- The messages of the examples as they stand in the buffer: from `k` to `j`. -/
def cutEntry (k j : Nat) : Nat × Nat × Ctx × Msg := (k, j, 0, ⟨0, 0, 0⟩)

/-- The arrival of a message of the examples. -/
def cutRecv : Option CEv := some (.env (.recv 0 ⟨0, 0, 0⟩))

/-- A run of buffers, with the programs standing still. -/
def bufRun (u : Nat → CSys) (b : Nat → Buffer) (t : Nat) : (Nat → CSys) × Buffer := (u, b t)

/-- The endless session "ask, answer". -/
def loopSession : List (Nat × Bool × Nat × Nat) := [(0, false, 0, 1), (1, true, 0, 0)]

/-- Declarations of the endless session "ask, answer" on channel `0`. -/
def loopDecl (side : Bool) : Decl :=
  { probDecl [] with session := fun ch => if ch = 0 then some (0, side, loopSession) else none }

/-- The declarations of the two programs of the examples. -/
def loopDecls (k : Nat) : Decl := loopDecl (k == 1)

theorem loopDecls_session {q : Nat} {ts : List (Nat × Bool × Nat × Nat)}
    (h : (loopDecls cutLink.a).session cutLink.ch₁ = some (q, false, ts)) : ts = loopSession := by
  change some (0, false, loopSession) = some (q, false, ts) at h
  cases h
  rfl

/-- No message crosses a clean cut. -/
theorem CleanCut.uncrossed {decls : Nat → Decl} {l : Link} {state : Nat → (Nat → CSys) × Buffer}
    {label : Nat → Nat → Option CEv} {t : Nat} {c : Bool → Nat} (h : CleanCut decls l state label t c) :
    Uncrossed l state label t c := by
  cases h with
  | fresh _ h => exact h
  | again _ _ _ _ _ h => exact h

/-- Without a crash the start is the only clean cut. -/
theorem cleanCut_noCrash {decls : Nat → Decl} {l : Link} {state : Nat → (Nat → CSys) × Buffer}
    {label : Nat → Nat → Option CEv} (h : ∀ d s, ¬ CrashLabel (label s (linkEnd l d).1)) {t : Nat} {c : Bool → Nat}
    (hcut : CleanCut decls l state label t c) (d : Bool) : c d = 0 := by
  cases hcut with
  | fresh hc _ =>
    rcases (hc d).2 with h0 | ⟨s, -, hs⟩
    · exact h0
    · exact absurd hs (h d s)
  | again _ _ _ _ hs _ => exact absurd hs (h _ _)

/-- Without an arrival at step `s` an end sees there its own sends. -/
theorem endStretch_succ {l : Link} {state : Nat → (Nat → CSys) × Buffer} {label : Nat → Nat → Option CEv} {d : Bool}
    (n : Nat) : endStretch l state label d 0 (n + 1) = endStretch l state label d 0 n ++
      ((linkStep l (label n)).filter (·.1 == d) ++
        (arrivalOf l state label d n).toList.flatMap fun s' => (linkStep l (label s')).filter (·.1 != d)) := by
  unfold endStretch
  rw [List.drop_zero, List.drop_zero, List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- Program `0` asks, program `1` takes the question and answers, and program `0` takes the answer. -/
def roundLabel (t k : Nat) : Option CEv :=
  if k = 0 then if t = 0 then cutSend else if t = 3 then cutRecv else none
  else if t = 1 then cutRecv else if t = 2 then cutSend else none

/-- The messages in flight there. -/
def roundBuf (t : Nat) : Buffer := if t = 1 then [cutEntry 0 1] else if t = 3 then [cutEntry 1 0] else []

theorem roundLabel_noCrash (d : Bool) (s : Nat) : ¬ CrashLabel (roundLabel s (linkEnd cutLink d).1) := by
  rintro (h | h)
  all_goals
    unfold roundLabel cutSend cutRecv at h
    repeat' split at h
    all_goals cases h

/-- Program `0` sees one round and nothing more. -/
theorem round_seen (u : Nat → CSys) (n : Nat) :
    endStretch cutLink (bufRun u roundBuf) roundLabel false 0 (4 + n) = [(false, 0), (true, 0)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : roundLabel (4 + n) = fun _ => none := funext fun k => by
      unfold roundLabel
      rw [if_neg (show ¬ 4 + n = 0 by omega), if_neg (show ¬ 4 + n = 3 by omega),
        if_neg (show ¬ 4 + n = 1 by omega), if_neg (show ¬ 4 + n = 2 by omega), ite_self]
    have ha : arrivalOf cutLink (bufRun u roundBuf) roundLabel false (4 + n) = none := by
      unfold arrivalOf
      rw [h]
    rw [← Nat.add_assoc, endStretch_succ, ih, ha, h]
    rfl

/-- Satisfiable: a round of the session is complete as the end that asked sees it. -/
theorem sessionDone_erfuellbar (u : Nat → CSys) :
    SessionDone loopDecls cutLink (bufRun u roundBuf) roundLabel false := by
  refine ⟨4, fun t ht => ⟨fun _ => 0, cleanCut_start _ _ _ _ t,
    fun c' hc => Nat.le_of_eq (cleanCut_noCrash roundLabel_noCrash hc false), Nat.zero_le t,
    fun s _ _ => roundLabel_noCrash false s, 0, loopSession, rfl, ?_⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [round_seen]
  rfl

/-- Both ends crash and nothing else happens. -/
def crashesLabel (t k : Nat) : Option CEv := if t = k then some (.env .crash) else none

/-- Satisfiable: the crashes of both ends are a clean cut, and the session is whole from there on. -/
theorem sessionWhole_afterCrash_erfuellbar (u : Nat → CSys) {t : Nat} (ht : 2 ≤ t) :
    CrashLabel (crashesLabel 0 0) ∧ CrashLabel (crashesLabel 1 1) ∧
      SessionWhole loopDecls cutLink (bufRun u fun _ => []) crashesLabel t := by
  have hn : ∀ d j, arrivalOf cutLink (bufRun u fun _ => []) crashesLabel d j = none := by
    intro d j
    unfold arrivalOf crashesLabel
    split
    · next h => split at h <;> cases h
    · rfl
  refine ⟨Or.inl rfl, Or.inl rfl, fun d => if d then 2 else 1, .fresh (fun d => ?_) (fun d i j _ h => ?_),
    fun d s hs _ h => ?_⟩
  · cases d
    · exact ⟨show 1 ≤ t by omega, Or.inr ⟨0, rfl, Or.inl rfl⟩⟩
    · exact ⟨ht, Or.inr ⟨1, rfl, Or.inl rfl⟩⟩
  · rw [hn] at h
    cases h
  · have h1 : s = (linkEnd cutLink d).1 := by
      unfold crashesLabel at h
      by_contra hne
      rw [if_neg hne] at h
      rcases h with h | h <;> cases h
    cases d
    · have h1 : s = 0 := h1
      have hs : 1 ≤ s := hs
      omega
    · have h1 : s = 1 := h1
      have hs : 2 ≤ s := hs
      omega

/-- Program `0` asks, takes the answer and crashes, twice, while program `1` answers and lives on. -/
def reconnectLabel (t k : Nat) : Option CEv :=
  if k = 0 then
    if t = 0 ∨ t = 5 then cutSend else if t = 3 ∨ t = 8 then cutRecv
    else if t = 4 ∨ t = 9 then some (.env .crash) else none
  else if t = 1 ∨ t = 6 then cutRecv else if t = 2 ∨ t = 7 then cutSend else none

/-- The messages in flight there. -/
def reconnectBuf (t : Nat) : Buffer :=
  if t = 1 ∨ t = 6 then [cutEntry 0 1] else if t = 3 ∨ t = 8 then [cutEntry 1 0] else []

theorem reconnectLabel_noCrash (t : Nat) : ¬ CrashLabel (reconnectLabel t 1) := by
  rintro (h | h)
  all_goals
    unfold reconnectLabel cutSend cutRecv at h
    repeat' split at h
    all_goals first
      | omega
      | cases h

theorem reconnect_arrivals (u : Nat → CSys) {d : Bool} {i j : Nat} (hj : j < 10)
    (h : arrivalOf cutLink (bufRun u reconnectBuf) reconnectLabel d j = some i) :
    j = i + 1 ∧ (i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 7) := by
  have he : arrivalOf cutLink (bufRun u reconnectBuf) reconnectLabel d j =
      if d then (if j = 1 then some 0 else if j = 6 then some 5 else none)
      else if j = 3 then some 2 else if j = 8 then some 7 else none := by
    have h10 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases h10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases d <;> rfl
  rw [he] at h
  repeat' split at h
  all_goals
    cases h
    try omega

/-- Satisfiable, and repeatable: a client that restarts after a complete session, while its server stays up, stands at a
    clean cut with it, and so it does after the next complete session and crash. -/
theorem cleanCut_reconnect_erfuellbar (u : Nat → CSys) :
    CleanCut loopDecls cutLink (bufRun u reconnectBuf) reconnectLabel 5 (fun _ => 5) ∧
      CleanCut loopDecls cutLink (bufRun u reconnectBuf) reconnectLabel 10 fun _ => 10 := by
  have h5 : ∀ t, 5 ≤ t → t ≤ 10 → CleanCut loopDecls cutLink (bufRun u reconnectBuf) reconnectLabel t fun _ => 5 := by
    intro t h1 h2
    refine .again (d := true) (s := 4) (cleanCut_start _ _ _ _ t) (fun _ => ⟨Nat.zero_le 5, h1⟩)
      ⟨Nat.zero_le 5, fun s _ _ => reconnectLabel_noCrash s, 0, loopSession, rfl, rfl⟩ rfl (Or.inl rfl)
      fun d i j hj h => ?_
    have := reconnect_arrivals u (by omega) h
    change i < 5 ↔ j < 5
    omega
  refine ⟨h5 5 (by omega) (by omega), .again (d := true) (s := 9) (h5 10 (by omega) (by omega))
    (fun _ => ⟨show 5 ≤ 10 by omega, Nat.le_refl 10⟩)
    ⟨show 5 ≤ 10 by omega, fun s _ _ => reconnectLabel_noCrash s, 0, loopSession, rfl, rfl⟩ rfl (Or.inl rfl)
    fun d i j hj h => ?_⟩
  have := reconnect_arrivals u hj h
  change i < 10 ↔ j < 10
  omega

/-- Program `0` asks, program `1` crashes while the question is in flight, and takes it after its restart. -/
def inFlightLabel (t k : Nat) : Option CEv :=
  if t = 0 ∧ k = 0 then cutSend else if t = 1 ∧ k = 1 then some (.env .crash)
  else if t = 2 ∧ k = 1 then cutRecv else none

/-- The question is in flight across the crash. -/
def inFlightBuf (t : Nat) : Buffer := if t = 1 ∨ t = 2 then [cutEntry 0 1] else []

/-- Satisfiable: a crash of the callee while the request to it is in flight leaves the session whole at every later
    time, before the request arrives and after: the restarted callee owes the answer, as on B and S. -/
theorem sessionWhole_inFlight_erfuellbar (u : Nat → CSys) {t : Nat} (ht : 2 ≤ t) :
    SessionWhole loopDecls cutLink (bufRun u inFlightBuf) inFlightLabel t := by
  have hc : ∀ {d s}, CrashLabel (inFlightLabel s (linkEnd cutLink d).1) → s = 1 ∧ d = true := by
    intro d s h
    rcases h with h | h
    all_goals
      unfold inFlightLabel cutSend cutRecv at h
      repeat' split at h
      all_goals first
        | cases h; done
        | cases d
          · next h1 => exact absurd h1.2 (show ¬ (0 : Nat) = 1 by omega)
          · next h1 => exact ⟨h1.1, rfl⟩
  refine ⟨fun d => if d then 2 else 0, .fresh (fun d => ?_) (fun d i j _ h => ?_), fun d s hs _ h => ?_⟩
  · cases d
    · exact ⟨Nat.zero_le t, Or.inl rfl⟩
    · exact ⟨ht, Or.inr ⟨1, rfl, Or.inl rfl⟩⟩
  · have hj : j = 2 ∧ d = true := by
      by_contra hne
      have hr : ∀ c m, inFlightLabel j (linkEnd cutLink d).1 ≠ some (.env (.recv c m)) := by
        intro c m hx
        unfold inFlightLabel cutSend at hx
        repeat' split at hx
        all_goals first
          | cases hx; done
          | cases d
            · next h1 => exact absurd h1.2 (show ¬ (0 : Nat) = 1 by omega)
            · next h1 => exact hne ⟨h1.1, rfl⟩
      unfold arrivalOf at h
      split at h
      · next hx => exact hr _ _ hx
      · cases h
    obtain ⟨rfl, rfl⟩ := hj
    cases (show some 0 = some i from h)
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 2)⟩
  · obtain ⟨rfl, rfl⟩ := hc h
    exact absurd (show 2 ≤ 1 from hs) (by omega)

/-- Program `0` asks and nothing else happens. -/
def askedLabel (t k : Nat) : Option CEv := if t = 0 ∧ k = 0 then cutSend else none

/-- What program `1` does is no send of program `0`. -/
theorem linkStep_ownSends {e e' : Nat → Option CEv} (h : e 0 = e' 0) (h' : e' 1 = none) :
    (linkStep cutLink e).filter (·.1 == false) = linkStep cutLink e' := by
  unfold linkStep
  rw [show e cutLink.a = e' cutLink.a from h, show e' cutLink.b = none from h', List.filter_append]
  congr 1
  · split
    · split
      · rfl
      · rfl
    · rfl
  · split
    · split
      · rfl
      · rfl
    · rfl

/-- Where program `0` only asked, at the start, it has seen its question and nothing more. -/
theorem asked_seen {state : Nat → (Nat → CSys) × Buffer} {label : Nat → Nat → Option CEv}
    (h : ∀ t, label t 0 = askedLabel t 0) (n : Nat) :
    endStretch cutLink state label false 0 (n + 1) = [(false, 0)] := by
  have hr : ∀ j, arrivalOf cutLink state label false j = none := by
    intro j
    unfold arrivalOf
    rw [show label j (linkEnd cutLink false).1 = askedLabel j 0 from h j]
    unfold askedLabel
    split
    · next hx => split at hx <;> cases hx
    · rfl
  have h1 : ∀ t, askedLabel t 1 = none := fun t => if_neg fun h => by omega
  induction n with
  | zero =>
    rw [endStretch_succ, hr, linkStep_ownSends (h 0) (h1 0)]
    rfl
  | succ n ih =>
    rw [endStretch_succ, ih, hr, linkStep_ownSends (h (n + 1)) (h1 _),
      show askedLabel (n + 1) = fun _ => none from funext fun k => if_neg fun h => by omega]
    rfl

theorem askedLabel_noCrash (t : Nat) : ¬ CrashLabel (askedLabel t 0) := by
  rintro (h | h)
  all_goals
    unfold askedLabel at h
    split at h <;> cases h

/-- Where program `0` only asked, at the start, lives on, and its question arrived before any crash of program `1`, the
    start is the only clean cut, whatever program `1` does: not its crash before it answers, nor its crash after its
    answer was lost, since program `0` still waits. -/
theorem asked_lastCut {state : Nat → (Nat → CSys) × Buffer} {label : Nat → Nat → Option CEv}
    (h : ∀ t, label t 0 = askedLabel t 0) (ha : arrivalOf cutLink state label true 1 = some 0)
    (hs : ∀ s, CrashLabel (label s 1) → 1 < s) {t : Nat} (ht : 1 < t) {c : Bool → Nat}
    (hcut : CleanCut loopDecls cutLink state label t c) : c false = 0 ∧ c true = 0 := by
  have hc : ∀ t, ¬ CrashLabel (label t 0) := fun t hx => askedLabel_noCrash t (by rw [← h t]; exact hx)
  have hx : 0 < c false ↔ 1 < c true := hcut.uncrossed true 0 1 ht ha
  induction hcut with
  | @fresh c hf _ =>
    have h0 : c false = 0 := by
      rcases (hf false).2 with h0 | ⟨s, -, hs⟩
      · exact h0
      · exact absurd hs (hc s)
    rcases (hf true).2 with h1 | ⟨s, h1, h2⟩
    · exact ⟨h0, h1⟩
    · have := hs s h2
      omega
  | @again c₀ c d s h0 _ hd h1 h2 _ ih =>
    cases d with
    | true => exact absurd h2 (hc s)
    | false =>
      have h1 : c true = s + 1 := h1
      have := hs s h2
      have h3 := (ih (h0.uncrossed true 0 1 ht ha)).1
      obtain ⟨-, -, q, ts, hse, hw⟩ := hd
      obtain ⟨n, h4⟩ := Nat.exists_eq_succ_of_ne_zero (show c false ≠ 0 by omega)
      rw [loopDecls_session hse, h3, h4, asked_seen h] at hw
      cases (show some 1 = some 0 from hw)

/-- A session whose question was never answered is not complete: waiting for ever in its middle is not excused. -/
theorem sessionDone_midway_refutable (state : Nat → (Nat → CSys) × Buffer) :
    ¬ SessionDone loopDecls cutLink state askedLabel false := by
  rintro ⟨t₁, h⟩
  obtain ⟨c, hcut, -, -, -, q, ts, hse, hw⟩ := h (t₁ + 1) (Nat.le_succ t₁)
  have hn : ∀ d s, ¬ CrashLabel (askedLabel s (linkEnd cutLink d).1) := by
    rintro d s (h | h)
    all_goals
      unfold askedLabel at h
      split at h <;> cases h
  rw [loopDecls_session hse, cleanCut_noCrash hn hcut false, asked_seen fun _ => rfl] at hw
  cases (show some 1 = some 0 from hw)

/-- Program `0` asks, program `1` takes the question and answers, the answer is lost, and program `c` crashes. -/
def lostLabel (c t k : Nat) : Option CEv :=
  if t = 0 ∧ k = 0 then cutSend else if t = 1 ∧ k = 1 then cutRecv
  else if t = 2 ∧ k = 1 then cutSend else if t = 4 ∧ k = c then some (.env .crash) else none

theorem lostLabel_crash {c s : Nat} (h : CrashLabel (lostLabel c s 1)) : s = 4 ∧ 1 = c := by
  rcases h with h | h
  all_goals
    unfold lostLabel cutSend cutRecv at h
    repeat' split at h
    all_goals first
      | assumption
      | cases h

/-- A crash of the sender of a lost last message is no clean cut, then or ever later: its peer still waits for the
    message. A crash of the peer that never took it is one: the sender waits for nothing and lives on. -/
theorem cleanCut_lostLast (u : Nat → CSys) :
    (∀ t c, 1 < t → CleanCut loopDecls cutLink (bufRun u roundBuf) (lostLabel 1) t c → c true ≠ 5) ∧
      CleanCut loopDecls cutLink (bufRun u roundBuf) (lostLabel 0) 5 fun _ => 5 := by
  refine ⟨fun t c ht hcut => ?_, .again (d := true) (s := 4) (cleanCut_start _ _ _ _ 5)
    (fun _ => ⟨Nat.zero_le 5, Nat.le_refl 5⟩) ⟨Nat.zero_le 5, fun s _ _ h => ?_, 0, loopSession, rfl, rfl⟩ rfl
    (Or.inl rfl) fun d i j hj h => ?_⟩
  · have := (asked_lastCut (fun t => ?_) rfl (fun s hs => ?_) ht hcut).2
    · omega
    · unfold lostLabel askedLabel
      rw [if_neg (show ¬ (t = 1 ∧ 0 = 1) by omega), if_neg (show ¬ (t = 2 ∧ 0 = 1) by omega),
        if_neg (show ¬ (t = 4 ∧ 0 = 1) by omega)]
    · have := lostLabel_crash hs
      omega
  · have := (lostLabel_crash h).2
    omega
  · have he : arrivalOf cutLink (bufRun u roundBuf) (lostLabel 0) d j = if d then (if j = 1 then some 0 else none)
        else none := by
      have h5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases h5 with rfl | rfl | rfl | rfl | rfl
      all_goals cases d <;> rfl
    rw [he] at h
    change i < 5 ↔ j < 5
    repeat' split at h
    all_goals
      cases h
      try omega

/-- As long as no end of a link crashes, its session is whole. -/
theorem sessionWhole_noCrash {decls : Nat → Decl} {l : Link} {state : Nat → (Nat → CSys) × Buffer}
    {label : Nat → Nat → Option CEv} {t : Nat}
    (hc : ∀ s, s < t → ¬ CrashLabel (label s l.a) ∧ ¬ CrashLabel (label s l.b)) : SessionWhole decls l state label t :=
  ⟨fun _ => 0, cleanCut_start decls l state label t, fun d s _ hst => linkEnd_noCrash (hc s hst) d⟩

/-- In a fair system run without a crash no group waits for ever, whatever its links: the clause is the one without the
    premises about sessions and clean cuts. -/
theorem systemKept_noCrash_waits {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw} {n : Nat} {w : Wiring}
    {u₀ : Nat → CSys} (h : SystemKept codes decls hws n w u₀) {state : Nat → (Nat → CSys) × Buffer}
    {label : Nat → Nat → Option CEv} (h0 : state 0 = (u₀, []))
    (hs : ∀ t, SysStep codes decls hws n w (state t) (label t) (state (t + 1)))
    (hf : SystemFair codes decls hws n w state label) (hc : ∀ s k, ¬ CrashLabel (label s k)) :
    ¬ ∃ (t₀ : Nat) (g : List (Nat × Ctx)), g ≠ [] ∧
      (∀ t k j c m, (∃ p ∈ g, p.1 = j ∧ p.2 = c) → ExpectedSend w codes state label t₀ t k j c m →
        ∀ s, t + 1 ≤ s →
          (state (s + 1)).2.count (k, j, c, m) ≤
            (state (t + 1)).2.count (k, j, c, m) - 1 - (state t).2.count (k, j, c, m) →
          (∀ s', t + 1 ≤ s' → s' < s →
            (state (t + 1)).2.count (k, j, c, m) - 1 - (state t).2.count (k, j, c, m) <
              (state (s' + 1)).2.count (k, j, c, m)) →
          ∃ m', label s j = some (.env (.recv c m')) ∧ m'.qid = m.qid ∧
            m'.payload = m.payload ∧ (state (s + 1)).2 = (state s).2.erase (k, j, c, m)) ∧
      ∀ p ∈ g,
        (∃ p' ∈ g, StuckOn w (codes p.1) p.1 p'.1 (fun t => (state t).1) label t₀ p.2) ∨
        (∃ l ∈ w, ∃ x ∈ Wiring.out [l] p.1, StuckOn [l] (codes p.1) p.1 x.prog (fun t => (state t).1) label t₀ p.2 ∧
          (∀ t, t₀ ≤ t → ((state t).1 x.prog).ref.ended x.dst = true) ∧
          ¬ SessionDone decls l state label (p.1 == l.b)) := by
  rintro ⟨t₀, g, hg, he, hp⟩
  have hw : ∀ l t, SessionWhole decls l state label t := fun l t =>
    sessionWhole_noCrash fun s _ => ⟨hc s l.a, hc s l.b⟩
  refine (h state label h0 hs).2.2.1 hf ⟨t₀, g, hg, fun s _ p _ => hc s p.1, fun t k j c m hj hx _ =>
    ⟨fun s _ => hc s k, he t k j c m hj hx⟩, fun p hpg => ?_⟩
  rcases hp p hpg with ⟨p', hp', hst⟩ | ⟨l, hl, x, hx, hst, hen, hd⟩
  · exact Or.inl ⟨p', hp', hst, fun l _ t _ _ => hw l t⟩
  · exact Or.inr ⟨l, hl, x, hx, hst, fun t ht => ⟨hen t ht, hw l t⟩, hd⟩

/-- Where no program crashed up to step `m`, every group that waits there can be extended until a member synchronises,
    whatever its links. -/
theorem systemKept_noCrash_extends {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw} {n : Nat} {w : Wiring}
    {u₀ : Nat → CSys} (h : SystemKept codes decls hws n w u₀) {state : Nat → (Nat → CSys) × Buffer}
    {label : Nat → Nat → Option CEv} (h0 : state 0 = (u₀, []))
    (hs : ∀ t, SysStep codes decls hws n w (state t) (label t) (state (t + 1))) {m : Nat}
    (hc : ∀ s k, s < m → ¬ CrashLabel (label s k)) {g : List (Nat × Ctx)} (hg : g ≠ [])
    (hwait : ∀ p ∈ g, p.1 < n ∧ ∃ p' ∈ g, WaitsOn w (codes p.1) p.1 p'.1 ((state m).1 p.1) p.2) :
    ∃ (state' : Nat → (Nat → CSys) × Buffer) (label' : Nat → Nat → Option CEv) (m' : Nat), m ≤ m' ∧
      (∀ t, t ≤ m → state' t = state t) ∧ (∀ t, t < m → label' t = label t) ∧
      (∀ t, t < m' → SysStep codes decls hws n w (state' t) (label' t) (state' (t + 1))) ∧
      (∀ s, m ≤ s → s < m' → ¬ Broken w n state' label' s) ∧
      ∃ p ∈ g, ∃ t st v d cell w' rd, m ≤ t ∧ t < m' ∧ label' t p.1 = some (.act p.2 (some st) v d cell w' rd) ∧
        st.synchronizes (fun d => (decls p.1).outside d && !(decls p.1).device d) = true ∧
          st.givesFresh ((state' t).1 p.1).ref := by
  obtain ⟨state', label', m', h1, h2, h3, h4, h5, -, h6⟩ := (h state label h0 hs).2.2.2 m g hg hwait
    fun l _ _ _ _ _ _ => sessionWhole_noCrash fun s hsm => ⟨hc s l.a hsm, hc s l.b hsm⟩
  exact ⟨state', label', m', h1, h2, h3, h4, h5, h6⟩

/-- Program `0` asks, program `1` receives the question and crashes. -/
def halfLabel (t k : Nat) : Option CEv :=
  if t = 0 ∧ k = 0 then cutSend else if t = 1 ∧ k = 1 then cutRecv
  else if t = 2 ∧ k = 1 then some (.env .crash) else none

/-- A crash of the callee after it took the question and before it replied breaks the session for good while the caller
    goes on: the caller waits for a reply no one owes, and this wait is excused. -/
theorem sessionWhole_crashMidway_refutable (u : Nat → CSys) {t : Nat} (ht : 3 ≤ t) :
    ¬ SessionWhole loopDecls cutLink (bufRun u fun t => if t = 1 then [cutEntry 0 1] else []) halfLabel t := by
  rintro ⟨c, hcut, hnc⟩
  have h0 := (asked_lastCut (fun t => by
    unfold halfLabel askedLabel
    rw [if_neg (show ¬ (t = 1 ∧ 0 = 1) by omega), if_neg (show ¬ (t = 2 ∧ 0 = 1) by omega)]) rfl (fun s hs => by
    rcases hs with h | h
    all_goals
      unfold halfLabel cutSend cutRecv at h
      repeat' split at h
      all_goals first
        | omega
        | cases h) (by omega) hcut).2
  exact hnc true 2 (by omega) (by omega) (Or.inl rfl)

end Gabbro.Core.Ref
