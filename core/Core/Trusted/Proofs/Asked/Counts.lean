module

public import Core.Trusted.Proofs.Asked
public import Core.Trusted.Proofs.Shown
public import Core.Trusted.Proofs.AB.OnceCountsA
public import Core.Trusted.Runs.CodeTransient

/-
  How the counts of asks and answers go along a run, on both machines: a closed question stays closed until the
  context asks it again, a crash starts both counts anew, no answer to a random question is surplus, and an answer to
  a question the context never asked is no authority.
-/

@[expose] public section

namespace Gabbro.Core

namespace Ref

open Gabbro.Core.AB

variable {s : State} {r : Step} {c : Ctx} {q : Nat} {code : Code} {decl : Decl} {hw : Hw}

/-- The answers to `q` that context `c` received in this start. -/
def answersOf (s : State) (c : Ctx) (q : Nat) : Nat := s.received.countP fun p => p.1 == c && p.2.qid == q

/-- A crash and a warm restart begin both counts anew. -/
theorem counts_reset (h : r = .crash ∨ r = .crashWarm) :
    answersOf (r.apply s) c q = 0 ∧ (r.apply s).askedBy.count (c, q) = 0 := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- A closed question stays closed over every step but an ask of it. -/
theorem closed_apply (h : ¬ openAsk s c q) (hr : ∀ snap : Snap, r ≠ .restore snap) (ha : r ≠ .ask c q) :
    ¬ openAsk (r.apply s) c q := by
  by_cases hc : r = .crash ∨ r = .crashWarm
  · obtain ⟨h1, h2⟩ := counts_reset (s := s) (c := c) (q := q) hc
    intro ho
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq ho h2)
  · have hp : askPred c q r = false := by
      cases r <;> first | rfl | skip
      rename_i c' q'
      refine Bool.eq_false_iff.mpr fun h => ha ?_
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
    unfold openAsk
    rw [askedBy_count_apply (not_or.mp hc) hr, received_countP_apply (not_or.mp hc) hr, hp]
    exact fun ho => h (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ho)

/-- An instruction does no step of the outside. -/
theorem Exec.inside {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    (h : Exec hw s c l d tl i (some r) l') :
    (r ≠ .crash ∧ r ≠ .crashWarm) ∧ (∀ snap : Snap, r ≠ .restore snap) ∧ ∀ c' q', recvPred c' q' r = false := by
  cases h <;> exact ⟨⟨nofun, nofun⟩, nofun, fun _ _ => rfl⟩

/-- A step that hands over no answer keeps the answers within the asks. -/
theorem answers_le_apply (h : answersOf s c q ≤ s.askedBy.count (c, q)) (hr : ∀ snap : Snap, r ≠ .restore snap)
    (hn : recvPred c q r = true → answersOf s c q < s.askedBy.count (c, q)) :
    answersOf (r.apply s) c q ≤ (r.apply s).askedBy.count (c, q) := by
  by_cases hc : r = .crash ∨ r = .crashWarm
  · obtain ⟨h1, h2⟩ := counts_reset (s := s) (c := c) (q := q) hc
    rw [h1]
    exact Nat.zero_le _
  · unfold answersOf at *
    rw [askedBy_count_apply (not_or.mp hc) hr, received_countP_apply (not_or.mp hc) hr]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    cases hp : recvPred c q r with
    | false => exact h
    | true => exact hn hp

/-- Under row 17 an answer to a random question finds the question open. -/
theorem OutsideStep.random {conf : Ctx → Bool} {fa cr : Bool} (h : OutsideStep decl hw conf fa cr s r)
    (hf : hw.freshRandom = true) (hq : decl.random q ≠ []) (hp : recvPred c q r = true) :
    answersOf s c q < s.askedBy.count (c, q) := by
  cases r with
  | recv c' m =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hp
    obtain rfl := beq_iff_eq.mp h1
    obtain rfl := beq_iff_eq.mp h2
    have h3 := h.2.2.2 hq hf
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at h3
    refine Nat.lt_of_lt_of_eq h3 (List.countP_congr fun p _ => ?_)
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, Prod.ext_iff]
  | _ => cases hp

/-- No answer to a random question is surplus, at every step of a run of A. -/
theorem CStep.answers_le {u v : CSys} {l : Option CEv} (hs : CStep code decl hw u l v) (hf : hw.freshRandom = true)
    (hn : hw.noRestore = true) (hq : decl.random q ≠ []) (h : answersOf u.ref c q ≤ u.ref.askedBy.count (c, q)) :
    answersOf v.ref c q ≤ v.ref.askedBy.count (c, q) := by
  cases hs with
  | @act c' i o l' _ _ _ _ _ hx =>
    refine answers_le_apply ?_ nofun nofun
    cases o with
    | none => exact h
    | some r =>
      obtain ⟨-, h1, h2⟩ := hx.inside
      exact answers_le_apply h h1 fun h3 => by rw [h2] at h3; cases h3
  | env ho _ =>
    refine answers_le_apply h ?_ (ho.random hf hq)
    rintro snap rfl
    exact ho
  | spec => exact answers_le_apply h nofun nofun
  | restore h1 => cases hn.symm.trans h1
  | _ => exact h

/-- No answer to a random question is surplus, in every run of A from a start without questions and answers. -/
theorem random_answers {s₀ u : CSys} {es : List (Option CEv)} (hr : ReachesBy (CStep code decl hw) s₀ es u)
    (hf : hw.freshRandom = true) (hn : hw.noRestore = true) (hq : decl.random q ≠ []) (h0 : s₀.ref.received = []) :
    answersOf u.ref c q ≤ u.ref.askedBy.count (c, q) := by
  have h1 : answersOf s₀.ref c q ≤ s₀.ref.askedBy.count (c, q) := by
    rw [answersOf, h0]
    exact Nat.zero_le _
  clear h0
  induction hr with
  | refl => exact h1
  | cons _ hs _ ih => exact ih (hs.answers_le hf hn hq h1)

/-- The answers that may serve as an authority answer questions their context asked in this start. -/
def Prompts (s : State) : Prop := ∀ c m, (c, m) ∈ s.prompted → (c, m.qid) ∈ s.askedBy

theorem Prompts.apply (h : Prompts s) (hr : ∀ snap : Snap, r ≠ .restore snap) : Prompts (r.apply s) := by
  cases r with
  | recv c m =>
    intro c' m' h1
    have h2 : (c', m') ∈ (if (c, m.qid) ∈ s.askedBy then s.prompted ++ [(c, m)] else s.prompted) := h1
    split at h2
    · rename_i h3
      rcases List.mem_append.mp h2 with h4 | h4
      · exact h _ _ h4
      · cases List.mem_singleton.mp h4
        exact h3
    · exact h _ _ h2
  | ask c q => exact fun c' m' h1 => List.mem_append_left _ (h c' m' h1)
  | restore snap => exact absurd rfl (hr snap)
  | crash => exact fun _ _ h1 => nomatch h1
  | crashWarm => exact fun _ _ h1 => nomatch h1
  | _ => exact h

/-- An answer to a question its context has not asked in this start is no authority for an effect. -/
theorem Prompts.uncited (h : Prompts s) {m : Msg} (hq : (c, m.qid) ∉ s.askedBy) :
    (∀ m' ch rel, ¬ askProvenanceAt s (.send c m' ch rel (some m))) ∧
    (∀ d cap l, ¬ askProvenanceAt s (.grant c d cap (some m) l)) ∧
    (∀ cap ev d, ¬ askProvenanceAt s (.access c cap ev (some m) d)) ∧
    ∀ key n p d, ¬ askProvenanceAt s (.crypto c key n p (some m) d) :=
  ⟨fun _ _ _ h1 => hq (h _ _ h1), fun _ _ _ h1 => hq (h _ _ h1), fun _ _ _ h1 => hq (h _ _ h1),
    fun _ _ _ _ h1 => hq (h _ _ h1)⟩

end Ref

namespace Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {n m c q : Nat}

/-- A crash and a warm restart begin both counts anew. -/
theorem counts_restart (h : x.WellFormed) (hd : x.event n = some .crash ∨ x.event n = some .crashWarm) :
    x.askCount (n + 1) c q = 0 ∧ x.recvCount (n + 1) c q = 0 := by
  rw [askCount_eq, recvCount_eq]
  exact ⟨picked_crash ⟨rfl, rfl⟩ hd fun k hk => h.crashIn n k hd hk,
    picked_crash ⟨rfl, rfl⟩ hd fun k hk => h.crashIn n k hd hk⟩

/-- A closed question stays closed over every event but an ask of it. -/
theorem closed_succ (h : x.WellFormed) (hc : ¬ x.OpenAsk n c q) (ha : x.event n ≠ some (.ask c q)) :
    ¬ x.OpenAsk (n + 1) c q := by
  unfold Execution.OpenAsk at *
  by_cases hd : x.event n = some .crash ∨ x.event n = some .crashWarm
  · rw [(counts_restart h hd).1]
    exact Nat.not_lt_zero _
  · rw [askCount_eq, recvCount_eq] at *
    rw [picked_succ (h.hbForward n) hd, picked_succ (h.hbForward n) hd, if_neg fun h1 => ha (evAsks_iff.mp h1)]
    exact fun ho => hc (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ho)

theorem closed_upto (h : x.WellFormed) (hl : n ≤ m) (ha : ∀ k, n ≤ k → k < m → x.event k ≠ some (.ask c q))
    (hc : ¬ x.OpenAsk n c q) : ¬ x.OpenAsk m c q := by
  induction m with
  | zero => rwa [Nat.le_zero.mp hl] at hc
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hl with h1 | rfl
    · have h2 := Nat.le_of_lt_succ h1
      exact closed_succ h (ih h2 fun k h3 h4 => ha k h3 (Nat.lt_succ_of_lt h4)) (ha m h2 (Nat.lt_succ_self m))
    · exact hc

/-- No answer to a random question is surplus, at every index of an execution of B, where every one finds its question
    open (row 17 in `CodeModel.execsBFrom`). -/
theorem random_received (h : x.WellFormed)
    (hr : ∀ i m, x.event i = some (.recv c m) → m.qid = q → x.recvCount i c q < x.askCount i c q) :
    x.recvCount n c q ≤ x.askCount n c q := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases hd : x.event n = some .crash ∨ x.event n = some .crashWarm
    · rw [(counts_restart h hd).2]
      exact Nat.zero_le _
    · have h1 := hr n
      rw [askCount_eq, recvCount_eq] at *
      rw [picked_succ (h.hbForward n) hd, picked_succ (h.hbForward n) hd]
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      split
      · rename_i h2
        obtain ⟨m, h3, h4⟩ := evAnswers_iff.mp h2
        exact h1 m h3 h4
      · exact ih

/-- An answer an effect cites answers a question its context asked before the answer, in the same start. -/
theorem AskProvenance.cited (h : AskProvenance x) {i a : Nat} {e : Ev} {msg : Message} (he : x.event i = some e)
    (hc : e.cites = some a) (ha : x.event a = some (.recv c msg)) :
    ∃ k, x.event k = some (.ask c msg.qid) ∧ Hb x k a ∧ ¬ x.CrashBetween k a :=
  let ⟨_, _, k, h1, h2, h3, _⟩ := h i e a c msg he hc ha
  ⟨k, h1, h2, h3⟩

end Axiomatic

end Gabbro.Core
