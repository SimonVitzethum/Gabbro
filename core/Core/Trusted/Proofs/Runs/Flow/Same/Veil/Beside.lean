module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Bound

/-
  Two states of A that an observer at `ℓ` cannot tell apart: they differ in the payloads of answers above it alone. A
  step beside a step, equal but for such payloads and for what is sent on a channel above the observer, keeps them so.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A message without the payload an observer at `ℓ` must not learn. -/
def Msg.hide (ℓ : Nat) (m : Msg) : Msg := if Flows m.label ℓ then m else { m with payload := 0 }

theorem Msg.hide_qid (ℓ : Nat) (m : Msg) : (m.hide ℓ).qid = m.qid := by
  unfold Msg.hide
  split <;> rfl

theorem Msg.hide_label (ℓ : Nat) (m : Msg) : (m.hide ℓ).label = m.label := by
  unfold Msg.hide
  split <;> rfl

/-- Two messages with one image have the question and the label in common, and the payload where the observer may
    learn it. -/
theorem Msg.of_hide {ℓ : Nat} {m m' : Msg} (h : m'.hide ℓ = m.hide ℓ) :
    m'.qid = m.qid ∧ m'.label = m.label ∧ (Flows m.label ℓ → m'.payload = m.payload) := by
  have h1 := (Msg.hide_label ℓ m').symm.trans ((congrArg Msg.label h).trans (Msg.hide_label ℓ m))
  refine ⟨(Msg.hide_qid ℓ m').symm.trans ((congrArg Msg.qid h).trans (Msg.hide_qid ℓ m)), h1, fun h2 => ?_⟩
  unfold Msg.hide at h
  rw [if_pos h2, if_pos (h1 ▸ h2)] at h
  exact congrArg Msg.payload h

/-- An answer with its receiver, without what an observer at `ℓ` must not learn. -/
def hideAt (ℓ : Nat) (p : Ctx × Msg) : Ctx × Msg := (p.1, p.2.hide ℓ)

/-- Two states that differ in payloads above `ℓ` alone. -/
structure State.Beside (ℓ : Nat) (s s' : State) : Prop where
  same : s' = { s with received := s'.received, prompted := s'.prompted, regOf := s'.regOf }
  received : s'.received.map (hideAt ℓ) = s.received.map (hideAt ℓ)
  prompted : s'.prompted.map (hideAt ℓ) = s.prompted.map (hideAt ℓ)

theorem State.Beside.refl {ℓ : Nat} {s : State} : s.Beside ℓ s := ⟨by cases s; rfl, by rfl, by rfl⟩

theorem State.Beside.symm {ℓ : Nat} {s s' : State} (h : s.Beside ℓ s') : s'.Beside ℓ s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2.symm, h3.symm⟩
  rw [h1]

/-- A step without the payload of an answer above `ℓ` and of what goes out on a channel above `ℓ`. -/
def Step.hide (chan : Nat → Nat) (ℓ : Nat) : Step → Step
  | .send c m ch rel a => .send c (if Flows (chan ch) ℓ then m else { m with payload := 0 }) ch rel a
  | .recv c m => .recv c (m.hide ℓ)
  | r => r

variable {ℓ : Nat} {chan : Nat → Nat} {s s' : State} {r r' : Step}

/-- What stands beside a send is a send, and beside an answer an answer; every other step stands beside itself. -/
theorem Step.of_hide (h : r'.hide chan ℓ = r.hide chan ℓ) : r' = r ∨
    (∃ c m m' ch rel a, r = .send c m ch rel a ∧ r' = .send c m' ch rel a ∧ m'.qid = m.qid ∧ m'.label = m.label ∧
      (Flows (chan ch) ℓ → m' = m)) ∨
    ∃ c m m', r = .recv c m ∧ r' = .recv c m' ∧ m'.hide ℓ = m.hide ℓ := by
  cases r with
  | send c m ch rel a =>
    refine .inr (.inl ?_)
    cases r' with
    | send c' m' ch' rel' a' =>
      injection h with h1 h2 h3 h4 h5
      subst h1; subst h3; subst h4; subst h5
      by_cases hc : Flows (chan ch') ℓ
      · rw [if_pos hc, if_pos hc] at h2
        subst h2
        exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · rw [if_neg hc, if_neg hc] at h2
        exact ⟨_, _, _, _, _, _, rfl, rfl, (Msg.mk.inj h2).1, (Msg.mk.inj h2).2.1,
          fun h => (hc h).elim⟩
    | _ => cases h
  | recv c m =>
    refine .inr (.inr ?_)
    cases r' with
    | recv c' m' =>
      injection h with h1 h2
      subst h1
      exact ⟨_, _, _, rfl, rfl, h2⟩
    | _ => cases h
  | _ =>
    refine .inl ?_
    cases r' <;> first | exact h | cases h

/-- The same steps keep two states beside each other. -/
theorem State.Beside.apply_same (h : s.Beside ℓ s') (r : Step) (hr : ∀ c m, r ≠ .recv c m) :
    (r.apply s).Beside ℓ (r.apply s') := by
  obtain ⟨h1, h2, h3⟩ := h
  generalize s'.received = R at h1 h2
  generalize s'.prompted = P at h1 h3
  generalize s'.regOf = O at h1
  subst h1
  cases r with
  | recv c m => exact (hr c m rfl).elim
  | crash => exact ⟨rfl, rfl, rfl⟩
  | crashWarm => exact ⟨rfl, rfl, rfl⟩
  | restore snap => exact ⟨rfl, rfl, rfl⟩
  | _ => first
    | exact ⟨rfl, h2, h3⟩
    | (unfold Step.apply; dsimp only; split <;> exact ⟨rfl, h2, h3⟩)

/-- An answer beside an answer does too. -/
theorem State.Beside.recv (h : s.Beside ℓ s') (c : Ctx) {m m' : Msg} (hm : m'.hide ℓ = m.hide ℓ) :
    ((Step.recv c m).apply s).Beside ℓ ((Step.recv c m').apply s') := by
  obtain ⟨h1, h2, h3⟩ := h
  have hq := (Msg.of_hide hm).1
  have he : hideAt ℓ (c, m') = hideAt ℓ (c, m) := congrArg (Prod.mk c) hm
  generalize s'.received = R at h1 h2
  generalize s'.prompted = P at h1 h3
  generalize s'.regOf = O at h1
  subst h1
  refine ⟨rfl, ?_, ?_⟩
  · show (R ++ [(c, m')]).map _ = (s.received ++ [(c, m)]).map _
    rw [List.map_append, List.map_append, h2, List.map_singleton, List.map_singleton, he]
  · show (if (c, m'.qid) ∈ s.askedBy then P ++ [(c, m')] else P).map _ =
      (if (c, m.qid) ∈ s.askedBy then s.prompted ++ [(c, m)] else s.prompted).map _
    rw [hq]
    split
    · rw [List.map_append, List.map_append, h3, List.map_singleton, List.map_singleton, he]
    · exact h3

/-- **Steps beside each other keep two states beside each other.** -/
theorem State.Beside.apply (h : s.Beside ℓ s') (hr : r'.hide chan ℓ = r.hide chan ℓ) :
    (r.apply s).Beside ℓ (r'.apply s') := by
  rcases Step.of_hide hr with rfl | ⟨c, m, m', ch, rel, a, rfl, rfl, hq, hl, -⟩ | ⟨c, m, m', rfl, rfl, hm⟩
  · by_cases hc : ∃ c m, r' = .recv c m
    · obtain ⟨c, m, rfl⟩ := hc
      exact h.recv c rfl
    · exact h.apply_same r' fun c m h1 => hc ⟨c, m, h1⟩
  · have h1 := h.apply_same (.send c m ch rel a) nofun
    exact h1
  · exact h.recv c hm

/-- As many answers of each context and question arrived in both. -/
theorem State.Beside.count (h : s.Beside ℓ s') (p : Ctx → Nat → Bool) :
    s'.received.countP (fun x => p x.1 x.2.qid) = s.received.countP fun x => p x.1 x.2.qid := by
  have h1 : ∀ R : List (Ctx × Msg), R.countP (fun x => p x.1 x.2.qid) =
      (R.map (hideAt ℓ)).countP fun x => p x.1 x.2.qid := fun R => by
    rw [List.countP_map]
    refine congrArg (List.countP · R) (funext fun x => ?_)
    show p x.1 x.2.qid = p x.1 (x.2.hide ℓ).qid
    rw [Msg.hide_qid]
  rw [h1, h.received, ← h1]

theorem State.Beside.length (h : s.Beside ℓ s') : s'.received.length = s.received.length := by
  have h1 := congrArg List.length h.received
  rwa [List.length_map, List.length_map] at h1

/-- What a take shows is the same but for a payload above `ℓ`. -/
theorem State.Beside.shown (h : s.Beside ℓ s') (c : Ctx) (q : Nat) :
    (shownAnswer s' c q).map (Msg.hide ℓ) = (shownAnswer s c q).map (Msg.hide ℓ) := by
  have h0 : s'.askedBy = s.askedBy := by rw [h.same]
  have ho : openAsk s' c q ↔ openAsk s c q := by
    unfold openAsk
    rw [h.count fun a b => a == c && b == q, h0]
  have hn : ∀ s : State, (newestReceived s c q).map (Msg.hide ℓ) =
      ((((s.received.map (hideAt ℓ)).filter fun p => decide (p.1 = c ∧ p.2.qid = q)).getLast?).map Prod.snd) := by
    intro s
    unfold newestReceived
    rw [List.filter_map, List.getLast?_map, Option.map_map, Option.map_map]
    refine congrArg (fun f => ((s.received.filter f).getLast?).map _) (funext fun x => ?_)
    show decide (x.1 = c ∧ x.2.qid = q) = decide (x.1 = c ∧ (x.2.hide ℓ).qid = q)
    rw [Msg.hide_qid]
  unfold shownAnswer
  by_cases h1 : openAsk s c q
  · rw [if_pos h1, if_pos (ho.mpr h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (ho.mp h2), hn, hn, h.received]

end Gabbro.Core.Ref
