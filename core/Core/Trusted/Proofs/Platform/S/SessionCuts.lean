module

public import Core.Trusted.Platform.S.System
public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  The clean cuts of a link on S (`CleanCut`) and the complete sessions (`SessionDone`): without any crash the session
  clause of `SystemKept` speaks of everything each end sees; a complete session occurs; where one end lives on, every
  crash of the other that followed a complete session is a clean cut, again and again; a cut a delivered message crosses
  is none, nor is a crash in the middle of a session or of a sender whose last message was lost. Sessions no crash
  touched (`SessionWhole`): every session is one where nothing crashes, so there the waiting clauses forbid every wait
  they would forbid without that premise; one after a crash that a clean cut followed is; one whose end crashed in its
  middle is not.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The two starts are a clean cut of every link: nothing lies before them. -/
theorem cleanCut_zero (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat)
    (e : Nat × Nat × Nat × Nat) : CleanCut imgs trs dlv e 0 0 :=
  .fresh (Or.inl rfl) (Or.inl rfl) fun i' j' _ =>
    ⟨fun h => absurd h (Nat.not_lt_zero i'), fun h => absurd h (Nat.not_lt_zero j')⟩

/-- Where neither end of an authentic link crashes, everything an end sees on it up to any step walks its session. -/
theorem systemKept_noCrash {imgs : Nat → SImage} {oss : Nat → Os} {hws : Nat → SHw} {n : Nat} {w : List SLink}
    (h : SystemKept imgs oss hws n w) (hd : ∀ l ∈ w, DualLink imgs l) (hu : SourceUnique w) {trs : Nat → STrace}
    {dlv : Nat → Nat → Option Nat} (hr : SysRun imgs oss hws n w trs dlv) {l : SLink} (hl : l ∈ w)
    (ha : (hws l.a).authenticLink = true) (hb : (hws l.b).authenticLink = true) {e : Nat × Nat × Nat × Nat}
    (he : e ∈ l.ends) {q : Nat} {side : Bool} {ts : List (Nat × Bool × Nat × Nat)}
    (hse : (imgs e.1).decl.session e.2.1 = some (q, side, ts)) (h1 : ∀ i, crashAt (trs e.1) i = false)
    (h2 : ∀ i, crashAt (trs e.2.2.1) i = false) (m : Nat) :
    ∃ z, SessionWalks ts 0 (endStretch imgs trs dlv e side 0 m) z :=
  (h.1 ⟨hd, hu⟩ trs dlv hr).1 l hl ha hb e he q side ts hse 0 0 m (cleanCut_zero imgs trs dlv e)
    fun m' _ => ⟨fun _ => h1 m', fun _ c _ _ _ _ => h2 c⟩

/-- The endless session "ask, answer". -/
def askSession : List (Nat × Bool × Nat × Nat) := [(0, false, 0, 1), (1, true, 0, 0)]

/-- Nothing after the end of a trace is a crash. -/
theorem crashAt_late {tr : STrace} {i : Nat} (h : tr.length ≤ i) : crashAt tr i = false := by
  unfold crashAt
  rw [List.getElem?_eq_none h]

/-- An image whose call `1` sends on channel `7` and whose call `2` asks on it, with the session "ask, answer". -/
def askImg (side : Bool) : SImage :=
  { witImg with
    decl := { witImg.decl with
      session := fun ch => if ch = 7 then some (7, side, askSession) else none }
    io := { witImg.io with
      output := fun n _ => if n = 1 then some (7, 0, 0) else none,
      input := fun n _ => if n = 2 then some 7 else none } }

/-- Program `0` sends and receives, program `1` receives and answers. -/
def askTrace (k : Nat) : STrace :=
  if k = 0 then [(witState 0, .call 0 1 [] 0 []), (witState 0, .call 0 2 [] 0 [])]
  else [(witState 0, .call 0 2 [] 0 []), (witState 0, .call 0 1 [] 0 [])]

theorem askTrace_noCrash (k i : Nat) : crashAt (askTrace k) i = false := by
  unfold askTrace
  split
  all_goals
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => exact crashAt_late (Nat.le_add_left 2 i)

/-- The walk of one round: ask, answer. -/
theorem askWalk : SessionWalks askSession 0 [(false, 0), (true, 0)] 0 :=
  .step List.mem_cons_self (.step (List.mem_cons_of_mem _ List.mem_cons_self) (.nil 0))

/-- Satisfiable: one round of the session is complete as its first end sees it. -/
theorem sessionDone_erfuellbar : SessionDone (fun k => askImg (k == 1)) askTrace
    (fun k i => if k = i then some i else none) (0, 7, 1, 7) := by
  refine ⟨0, 0, cleanCut_zero _ _ _ _, fun i' j' h => ?_, Nat.zero_le _, Nat.le_refl _,
    fun m _ _ => askTrace_noCrash 0 m, 7, false, askSession, rfl, askWalk⟩
  cases h with
  | fresh hi _ _ =>
    rcases hi with hi | hi
    · exact Nat.le_of_eq hi
    · exact Bool.noConfusion (hi.symm.trans (askTrace_noCrash 0 i'))
  | again _ _ _ hj _ => exact Bool.noConfusion (hj.symm.trans (askTrace_noCrash 1 j'))
  | peer _ _ hi _ _ => exact Bool.noConfusion (hi.symm.trans (askTrace_noCrash 0 i'))

/-- Program `0` asks, takes the answer and crashes, twice, while program `1` answers and lives on. -/
def reconnectTrace (k : Nat) : STrace :=
  if k = 0 then [(witState 0, .call 0 1 [] 0 []), (witState 0, .call 0 2 [] 0 []), (witState 0, .crash),
    (witState 0, .call 0 1 [] 0 []), (witState 0, .call 0 2 [] 0 []), (witState 0, .crash)]
  else [(witState 0, .call 0 2 [] 0 []), (witState 0, .call 0 1 [] 0 []), (witState 0, .call 0 2 [] 0 []),
    (witState 0, .call 0 1 [] 0 [])]

/-- Every message of the two rounds arrives. -/
def reconnectDlv (k i : Nat) : Option Nat :=
  if k = 0 ∧ i = 0 then some 0 else if k = 0 ∧ i = 3 then some 2 else if k = 1 ∧ i = 1 then some 1
  else if k = 1 ∧ i = 3 then some 4 else none

theorem reconnectDlv_eq {k i j : Nat} (h : reconnectDlv k i = some j) :
    (k = 0 ∧ (i = 0 ∧ j = 0 ∨ i = 3 ∧ j = 2)) ∨ (k = 1 ∧ (i = 1 ∧ j = 1 ∨ i = 3 ∧ j = 4)) := by
  unfold reconnectDlv at h
  repeat' split at h
  all_goals
    cases h
    try omega

theorem reconnectTrace_noCrash (i : Nat) : crashAt (reconnectTrace 1) i = false := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | i + 4 => exact crashAt_late (Nat.le_add_left 4 i)

/-- Satisfiable, and repeatable: the crash of a client after a complete session, while its server stays up, is a clean
    cut, and so is its crash after the next complete session. -/
theorem cleanCut_reconnect_erfuellbar :
    CleanCut (fun k => askImg (k == 1)) reconnectTrace reconnectDlv (0, 7, 1, 7) 2 2 ∧
      CleanCut (fun k => askImg (k == 1)) reconnectTrace reconnectDlv (0, 7, 1, 7) 5 4 := by
  have h2 : CleanCut (fun k => askImg (k == 1)) reconnectTrace reconnectDlv (0, 7, 1, 7) 2 2 :=
    .peer (cleanCut_zero _ _ _ _) (by omega) rfl ⟨by omega, show 2 ≤ 4 by omega,
      fun m _ _ => reconnectTrace_noCrash m, 7, true, askSession, rfl, askWalk⟩ fun i' j' h => by
        rcases h with ⟨h, -⟩ | ⟨h, -⟩
        all_goals
          have h := reconnectDlv_eq h
          omega
  refine ⟨h2, .peer h2 (by omega) rfl ⟨by omega, show 4 ≤ 4 by omega,
    fun m _ _ => reconnectTrace_noCrash m, 7, true, askSession, rfl, askWalk⟩ fun i' j' h => ?_⟩
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  all_goals
    have h := reconnectDlv_eq h
    omega

/-- Program `0` asks; program `1` receives the question and goes on with the steps `r`. -/
def askedTrace (r : STrace) (k : Nat) : STrace :=
  if k = 0 then [(witState 0, .call 0 1 [] 0 [])] else (witState 0, .call 0 2 [] 0 []) :: r

/-- Only the question arrives. -/
def askedDlv (k i : Nat) : Option Nat := if k = 0 ∧ i = 0 then some 0 else none

/-- Where program `0` only asked and nothing of what program `1` did then arrived, the start is the only clean cut: not
    a crash of program `1` before it answers, nor one after its answer was lost, since program `0` still waits. -/
theorem askedTrace_lastCut {r : STrace} {i j : Nat}
    (h : CleanCut (fun k => askImg (k == 1)) (askedTrace r) askedDlv (0, 7, 1, 7) i j) : i = 0 ∧ j = 0 := by
  have hc : ∀ i, crashAt (askedTrace r 0) i = false := fun i => by
    match i with
    | 0 => rfl
    | i + 1 => exact crashAt_late (Nat.le_add_left 1 i)
  have hx : ∀ {i j}, Uncrossed (fun k => askImg (k == 1)) (askedTrace r) askedDlv (0, 7, 1, 7) i j →
      (0 < i ↔ 0 < j) := fun hu => hu 0 0 (Or.inl ⟨rfl, rfl⟩)
  induction h with
  | fresh hi _ hu =>
    have h1 := hx hu
    rcases hi with hi | hi
    · omega
    · exact Bool.noConfusion (hi.symm.trans (hc _))
  | @again i₀ j₀ i j _ hs _ hj hu ih =>
    obtain ⟨rfl, rfl⟩ := ih
    obtain ⟨-, h1, -, q, side, ts, hse, hw⟩ := hs
    have h1 : i ≤ 1 := h1
    have h2 := hx hu
    rcases Nat.eq_zero_or_pos j with rfl | h3
    · cases (show false = true from hj)
    · obtain rfl : i = 1 := by omega
      change some (7, false, askSession) = some (q, side, ts) at hse
      cases hse
      change SessionWalks askSession 0 [(false, 0)] 0 at hw
      cases hw with
      | step hm hr =>
        cases hr
        cases hm with
        | tail _ hm => cases hm with
          | tail _ hm => cases hm
  | peer _ _ hi _ _ => exact Bool.noConfusion (hi.symm.trans (hc _))

/-- A crash of the sender of a lost last message is no clean cut: its peer still waits for the message. A crash of the
    peer that never took it is one: the sender waits for nothing and lives on. -/
theorem cleanCut_lostLast :
    (∀ i, ¬ CleanCut (fun k => askImg (k == 1)) (askedTrace [(witState 0, .call 0 1 [] 0 []), (witState 0, .crash)])
      askedDlv (0, 7, 1, 7) i 2) ∧
    CleanCut (fun k => askImg (k == 1)) (fun k => if k = 0 then [(witState 0, .call 0 1 [] 0 []), (witState 0, .crash)]
      else [(witState 0, .call 0 2 [] 0 []), (witState 0, .call 0 1 [] 0 [])]) askedDlv (0, 7, 1, 7) 1 2 := by
  refine ⟨fun i h => absurd (askedTrace_lastCut h).2 (by omega), .peer (cleanCut_zero _ _ _ _) (by omega) rfl
    ⟨by omega, show 2 ≤ 2 by omega, fun m h1 h2 => ?_, 7, true, askSession, rfl, askWalk⟩ fun i' j' h => ?_⟩
  · obtain rfl : m = 1 := by omega
    rfl
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    all_goals
      unfold askedDlv at h
      split at h
      · cases h
        omega
      · cases h

/-- No message crosses a clean cut. -/
theorem CleanCut.uncrossed {imgs : Nat → SImage} {trs : Nat → STrace} {dlv : Nat → Nat → Option Nat}
    {e : Nat × Nat × Nat × Nat} {i j : Nat} (h : CleanCut imgs trs dlv e i j) : Uncrossed imgs trs dlv e i j := by
  cases h with
  | fresh _ _ h => exact h
  | again _ _ _ _ h => exact h
  | peer _ _ _ _ h => exact h

/-- The crashes of both ends are no clean cut when a message sent before the one arrived after the other. -/
theorem cleanCut_stale_refutable :
    ¬ CleanCut (fun k => askImg (k == 1))
      (fun k => if k = 0 then [(witState 0, .call 0 1 [] 0 []), (witState 0, .crash)]
        else [(witState 0, .crash), (witState 0, .call 0 2 [] 0 [])])
      (fun k i => if k = 0 ∧ i = 0 then some 1 else none) (0, 7, 1, 7) 1 0 := by
  intro h
  exact absurd ((h.uncrossed 0 1 (Or.inl ⟨rfl, rfl⟩)).1 Nat.zero_lt_one) (Nat.not_lt_zero 1)

/-- Where no end of a link crashes, its session is whole. -/
theorem sessionWhole_noCrash {imgs : Nat → SImage} {trs : Nat → STrace} {dlv : Nat → Nat → Option Nat}
    (hc : ∀ k i, crashAt (trs k) i = false) (e : Nat × Nat × Nat × Nat) : SessionWhole imgs trs dlv e :=
  ⟨0, 0, cleanCut_zero imgs trs dlv e, fun i _ => hc e.1 i, fun j _ => hc e.2.2.1 j⟩

/-- In a system run without a crash every waiting group can be extended until a member advances, whatever its links. -/
theorem systemKept_noCrash_extends {imgs : Nat → SImage} {oss : Nat → Os} {hws : Nat → SHw} {n : Nat} {w : List SLink}
    (h : SystemKept imgs oss hws n w) (hd : ∀ l ∈ w, DualLink imgs l) (hu : SourceUnique w)
    (hb : CallersBelow imgs w) {trs : Nat → STrace} {dlv : Nat → Nat → Option Nat}
    (hr : SysRun imgs oss hws n w trs dlv) (hc : ∀ k i, crashAt (trs k) i = false) {g : List (Nat × Nat)} (hg : g ≠ [])
    (hw : ∀ p ∈ g, p.1 < n ∧ (PendingAtEndS imgs oss hws trs p.1 p.2 ∨
      ∃ p' ∈ g, WaitsOnS imgs oss hws w trs dlv p.1 p'.1 p.2))
    (hp : ∃ p ∈ g, ¬ PendingAtEndS imgs oss hws trs p.1 p.2) :
    ∃ trs' dlv', SysExtends imgs oss hws n w trs dlv trs' dlv' ∧ (∀ k', k' < n → ∀ i, crashAt (trs' k') i = false) ∧
      ∃ p ∈ g, ∃ i, (trs p.1).length ≤ i ∧ AdvancesAt (imgs p.1) (oss p.1) (hws p.1) (trs' p.1) i p.2 := by
  obtain ⟨trs', dlv', hx, ha⟩ := (h.1 ⟨hd, hu⟩ trs dlv hr).2.2.2 hb g hg ⟨hw, hp⟩
    fun lk _ p _ p' _ _ => Or.inr fun e _ => sessionWhole_noCrash hc e
  refine ⟨trs', dlv', hx, fun k' hk i => ?_, ha⟩
  obtain ⟨⟨r, hr'⟩, hrest⟩ := hx.2.2 k' hk
  rcases Nat.lt_or_ge i (trs k').length with hi | hi
  · have hget : (trs' k')[i]? = (trs k')[i]? := by
      rw [← hr', List.getElem?_append_left hi]
    have hold := hc k' i
    unfold crashAt at hold ⊢
    rw [hget]
    exact hold
  · exact (hrest i (SState.start (oss k')) hi).1

/-- On a fair chain without a crash no group waits for ever, whatever its links: the clause is the one without the
    premises about sessions and clean cuts. -/
theorem systemKept_noCrash_waits {imgs : Nat → SImage} {oss : Nat → Os} {hws : Nat → SHw} {n : Nat} {w : List SLink}
    (h : SystemKept imgs oss hws n w) (hb : CallersBelow imgs w) {trs : Nat → Nat → STrace}
    {dlvs : Nat → Nat → Nat → Option Nat} (hch : SysChainS imgs oss hws n w trs dlvs)
    (hf : FairSysS imgs oss hws n w trs dlvs) (hc : ∀ t k i, crashAt (trs t k) i = false) :
    ¬ ∃ (t₀ : Nat) (g : List (Nat × Nat)), g ≠ [] ∧
      (∀ t l e i v kt, (e.2.2.1, kt) ∈ g → ExpectedSendS imgs oss hws w trs t₀ t i l e v kt →
        ∃ t', (dlvs t' e.1 i).isSome) ∧ ∀ p ∈ g, p.1 < n ∧
      ((∃ p' ∈ g, (∀ t j q v, t₀ ≤ t → (trs t₀ p.1).length ≤ j → Receives (imgs p.1) (trs t p.1) j p.2 q v →
          ¬ ∃ lk ∈ w, ∃ e ∈ lk.ends, e.1 = p.1 ∧ e.2.1 = q ∧ e.2.2.1 = p'.1) ∧
        ∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnS imgs oss hws w (trs t') (dlvs t') p.1 p'.1 p.2) ∨
      (∃ lk ∈ w, ∃ e ∈ lk.ends, e.1 = p.1 ∧ (∀ t j v, t₀ ≤ t → (trs t₀ p.1).length ≤ j →
          ¬ Receives (imgs p.1) (trs t p.1) j p.2 e.2.1 v) ∧
        (∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnS imgs oss hws [lk] (trs t') (dlvs t') p.1 e.2.2.1 p.2) ∧
        (¬ ∃ t₁, ∀ t, t₁ ≤ t → SessionDone imgs (trs t) (dlvs t) e) ∧
        ∀ t, t₀ ≤ t → ∀ s, SRun (imgs e.2.2.1) (oss e.2.2.1) (hws e.2.2.1) (SState.start (oss e.2.2.1))
          (trs t e.2.2.1) s →
            (∃ th u, s.threads th = some u ∧ (imgs e.2.2.1).decl.ctxOf u.entry = some (lk.dstOf e)) ∧
            ∀ th u, s.threads th = some u → (imgs e.2.2.1).decl.ctxOf u.entry = some (lk.dstOf e) →
              u.done = true)) := by
  rintro ⟨t₀, g, hg, he, hp⟩
  refine h.2 hb trs dlvs hch hf ⟨t₀, g, hg, fun s _ p _ i _ => hc s p.1 i, fun t l e i v kt hm hx _ =>
    ⟨fun s i' _ _ => hc s e.1 i', he t l e i v kt hm hx⟩, fun p hpg => ⟨(hp p hpg).1, ?_⟩⟩
  rcases (hp p hpg).2 with ⟨p', hp', hr, hst⟩ | ⟨lk, hl, e, hel, h1, hr, hst, hd, hen⟩
  · exact Or.inl ⟨p', hp', hr, hst, fun lk _ t _ _ e _ => sessionWhole_noCrash (hc t) e⟩
  · exact Or.inr ⟨lk, hl, e, hel, h1, hr, hst, hd, fun t ht => ⟨sessionWhole_noCrash (hc t) e, hen t ht⟩⟩

/-- A signal that ends the wait of a thread is an input with the answer `-EINTR` and no received message: a thread that
    only signals wake waits for ever. -/
theorem receives_signal_refutable {img : SImage} {tr : STrace} {j k : Nat} {s : SState} (h : tr[j]? = some (s, .intr k))
    (q v : Nat) : ¬ Receives img tr j k q v :=
  fun ⟨_, _, hn⟩ => hn s h

/-- Satisfiable: a crash of the callee while the request to it is in flight leaves the session whole (as on A). -/
theorem sessionWhole_inFlight_erfuellbar (imgs : Nat → SImage) :
    SessionWhole imgs (fun k => if k = 0 then [(witState 0, .call 0 1 [] 0 [])]
      else [(witState 0, .crash), (witState 0, .call 0 2 [] 0 [])])
      (fun k i => if k = 0 ∧ i = 0 then some 1 else none) (0, 7, 1, 7) := by
  refine ⟨0, 0, cleanCut_zero _ _ _ _, fun i hi => crashAt_late hi, fun j hj => ?_⟩
  match j, hj with
  | 1, _ => rfl
  | j + 2, _ => exact crashAt_late (Nat.le_add_left 2 j)

/-- Satisfiable, and an earlier crash excuses nothing: after the crashes of both ends the session is whole. -/
theorem sessionWhole_bothCrash_erfuellbar : crashAt [(witState 0, SEv.crash)] 0 = true ∧
    SessionWhole (fun k => askImg (k == 1)) (fun _ => [(witState 0, .crash)]) (fun _ _ => none) (0, 7, 1, 7) := by
  have hn : ∀ i, 0 < i → crashAt [(witState 0, SEv.crash)] i = false := by
    intro i hi
    match i, hi with
    | i + 1, _ =>
      unfold crashAt
      rw [List.getElem?_cons_succ, List.getElem?_nil]
  exact ⟨rfl, 0, 0, cleanCut_zero _ _ _ _, hn, hn⟩

/-- A crash of the callee after it received the question breaks the session while the caller goes on. -/
theorem sessionWhole_crashMidway_refutable :
    ¬ SessionWhole (fun k => askImg (k == 1)) (askedTrace [(witState 0, .crash)]) askedDlv (0, 7, 1, 7) := by
  rintro ⟨i, j, hcut, -, hb⟩
  obtain ⟨rfl, rfl⟩ := askedTrace_lastCut hcut
  cases (show true = false from hb 1 Nat.zero_lt_one)

end Gabbro.Core.S
