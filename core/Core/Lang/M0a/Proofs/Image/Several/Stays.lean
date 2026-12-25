module

public import Core.Lang.M0a.Proofs.Image.Several.Goes

/-
  What one thread knows stays true while the others move: the bytes it owns and what they hold (`Act.owns`,
  `Act.keeps`), and where it stands in each queue (`Act.stands`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- Where a thread stands at a lock: out of the queue, or in it: it waits with its number, it has seen that its turn has
    come, or it holds the lock. -/
inductive Stand where
  | out
  | waits (v : Nat)
  | turn
  | holds

/-- Thread `k` stands so in the queue `g` of the lock that counts in the word `w` who left, before the step `n`. -/
def Stands (tr : STrace) (img : SImage) (n w : Nat) (g : Ring) (k : Nat) : Stand → Prop
  | .out => k ∉ g.line
  | .waits v => (g.held = true → ¬ g.First k) ∧
      ∃ l₁ l₂, g.line = l₁ ++ k :: l₂ ∧ v = (g.front + l₁.length) % 2 ^ 64
  | .turn => g.First k ∧ g.held = false ∧ Seen tr img n g k w
  | .holds => g.First k ∧ g.held = true

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n nn r rip w v : Nat} {args : List Nat} {s s' : SState} {t t' : Thread} {p : Pending} {e e' : SEv}
  {st : Stand}

/-- The thread whose own step or arrival the event is. -/
def evOf : SEv → Option Nat
  | .exec k _ | .call k _ _ _ _ | .drain k _ | .flush k _ | .wait k | .intr k | .miss k | .glitch k _ _ => some k
  | _ => none

theorem evOf_actor (hn : tr[n]? = some (s, e)) (hc : Calm e) (h : tr.actor n = some k) : evOf e = some k := by
  rcases actor_some h with h | ⟨u, p, h⟩
  · rw [STrace.thread, hn] at h
    cases e <;> first | exact hc.elim | exact h | cases h
  · cases hn.symm.trans h
    rfl

theorem Seen.mono (h : Seen tr img n g k w) : Seen tr img (n + 1) g k w :=
  let ⟨j, h1, h2⟩ := h; ⟨j, Nat.lt_succ_of_lt h1, h2⟩

theorem Stands.mono (h : Stands tr img n w g k st) : Stands tr img (n + 1) w g k st := by
  cases st with
  | turn => exact ⟨h.1, h.2.1, h.2.2.mono⟩
  | _ => exact h

/-- Another thread entered. -/
theorem Stands.entered (h : Stands tr img n w g k st) (hjk : k ≠ j) (hu : g.held = true → g.line ≠ []) :
    Stands tr img (n + 1) w { g with line := g.line ++ [j] } k st := by
  cases st with
  | out =>
    intro he
    rcases List.mem_append.mp he with he | he
    · exact h he
    · exact hjk (List.mem_singleton.mp he)
  | waits v =>
    obtain ⟨h2, l₁, l₂, h3, h4⟩ := h
    refine ⟨fun h5 => ?_, l₁, l₂ ++ [j], ?_, h4⟩
    · rintro ⟨l', h6⟩
      change g.line ++ [j] = _ at h6
      cases h7 : g.line with
      | nil => exact hu h5 h7
      | cons c r =>
        rw [h7] at h6
        cases h6
        exact h2 h5 ⟨r, h7⟩
    · show g.line ++ [j] = _
      rw [h3, List.append_assoc]
      rfl
  | turn =>
    obtain ⟨⟨r, h2⟩, h3, h5⟩ := h
    exact ⟨⟨r ++ [j], congrArg (· ++ [j]) h2⟩, h3, h5.mono⟩
  | holds =>
    obtain ⟨⟨r, h2⟩, h3⟩ := h
    exact ⟨⟨r ++ [j], congrArg (· ++ [j]) h2⟩, h3⟩

/-- Another thread, the first, took the lock. -/
theorem Stands.taken (h : Stands tr img n w g k st) (hjk : k ≠ j) (hf : g.First j) (hh : g.held = false) :
    Stands tr img (n + 1) w { g with held := true } k st := by
  cases st with
  | out => exact h
  | waits v => exact ⟨fun _ h4 => hjk (first_one hf h4).symm, h.2⟩
  | turn => exact absurd (first_one hf h.1).symm hjk
  | holds => cases hh.symm.trans h.2

/-- Another thread, the first, left. -/
theorem Stands.gone (h : Stands tr img n w g k st) (hjk : k ≠ j) (hf : g.First j) {f : Option Nat} :
    Stands tr img (n + 1) w ⟨g.front + 1, g.line.tail, false, f⟩ k st := by
  obtain ⟨rest, hr⟩ := hf
  cases st with
  | out => exact fun he => h (List.mem_of_mem_tail he)
  | waits v =>
    obtain ⟨_, l₁, l₂, h3, h4⟩ := h
    cases l₁ with
    | nil =>
      rw [hr] at h3
      cases h3
      exact absurd rfl hjk
    | cons c l₁ =>
      rw [hr] at h3
      cases h3
      refine ⟨nofun, l₁, l₂, congrArg List.tail hr, h4.trans ?_⟩
      show (_ + (l₁.length + 1)) % _ = (_ + 1 + l₁.length) % _
      rw [Nat.add_assoc, Nat.add_comm 1]
  | turn => exact absurd (first_one ⟨rest, hr⟩ h.1).symm hjk
  | holds => exact absurd (first_one ⟨rest, hr⟩ h.1).symm hjk

/-- The step is one of another thread, or of none. -/
def Else (e : SEv) (k : Nat) : Prop := evOf e ≠ some k

theorem Else.thread (h : Else e k) (hn : tr[n]? = some (s, e)) (hc : Calm e) (hj : tr.thread n = some j) : k ≠ j := by
  rintro rfl
  exact h (evOf_actor hn hc (actor_thread hj))

theorem Act.calm (h : Act tr img os W n B s e s' B') (hk : e ≠ .crash) : Calm e := by
  cases h with
  | run h1 => exact h1
  | drain h1 => subst h1; trivial
  | look h1 => subst h1; trivial
  | enter h1 => subst h1; trivial
  | take h1 => exact h1
  | leave h1 => subst h1; trivial
  | start _ h1 => subst h1; rfl
  | finish h1 => subst h1; rfl
  | join h1 => exact h1
  | gain h1 => subst h1; rfl
  | crash h1 => exact absurd h1 hk
  | lose h1 => subst h1; rfl

/-- A running thread stands as before while others move. -/
theorem Act.stands (h : Act tr img os W n B s e s' B') (ho : Ordered tr img W n B) (hn : tr[n]? = some (s, e))
    (hcr : e ≠ .crash) (he : Else e k) (l' : Nat) (hs : Stands tr img n w (B.ring l') k st) :
    Stands tr img (n + 1) w (B'.ring l') k st := by
  have hc := h.calm hcr
  cases h with
  | @enter l j rip o d t he' =>
    subst he'
    by_cases hll : l' = l
    · subst hll
      rw [turn_same]
      exact hs.entered (fun h => he (congrArg some h.symm)) (ho.ring l').used
    · rw [turn_other hll]
      exact hs.mono
  | @take l j h1 h2 h3 h4 h5 h6 h7 h8 =>
    by_cases hll : l' = l
    · subst hll
      rw [turn_same]
      exact hs.taken (he.thread hn hc h5) h7 h8
    · rw [turn_other hll]
      exact hs.mono
  | @leave l j rip o d t he' h1 h2 h3 h4 h5 h6 =>
    subst he'
    by_cases hll : l' = l
    · subst hll
      rw [turn_same]
      exact hs.gone (fun h => he (congrArg some h.symm)) h6
    · rw [turn_other hll]
      exact hs.mono
  | crash h1 => exact absurd h1 hcr
  | _ => exact hs.mono

/-- The step waits for no thread. -/
def NoJoin (tr : STrace) (img : SImage) (n : Nat) : Prop := ∀ c, tr.op img n ≠ some (.join c)

/-- A thread that ended is there and does not run. -/
theorem World.over (hw' : World tr img W n B s) (h : B.done k = some i) :
    (∃ u, s.threads k = some u ∧ u.done = true) ∧ ¬ B.live k := by
  obtain ⟨_, _, _, _, _, v, _, _, _, h1, h2, _⟩ := hw'.ended k i h
  refine ⟨⟨v, h1, h2⟩, fun h3 => ?_⟩
  obtain ⟨u, h4, h5⟩ := (hw'.runs k).mp h3
  cases h1.symm.trans h4
  cases h2.symm.trans h5

/-- A running thread owns the same bytes while others move, and so does one that ended while nobody waits for it. -/
theorem Act.owns (h : Act tr img os W n B s e s' B') (ho : Ordered tr img W n B) (hw' : World tr img W n B s)
    (hn : tr[n]? = some (s, e)) (hcr : e ≠ .crash)
    (hk : B.live k ∨ (∃ i, B.done k = some i) ∧ NoJoin tr img n) (he : Else e k) (b : Nat) :
    B'.own b = some k ↔ B.own b = some k := by
  have hc := h.calm hcr
  have there : ∃ v, s.threads k = some v := by
    rcases hk with h1 | ⟨⟨i, h1⟩, _⟩
    · obtain ⟨v, h2, _⟩ := (hw'.runs k).mp h1
      exact ⟨v, h2⟩
    · obtain ⟨⟨v, h2, _⟩, _⟩ := hw'.over h1
      exact ⟨v, h2⟩
  have move : ∀ {P : Nat → Prop} {o : Option Nat}, o ≠ some k → (P b → B.own b ≠ some k) →
      (handed B.own P o b = some k ↔ B.own b = some k) := by
    intro P o h1 h2
    by_cases h3 : P b
    · rw [handed_in h3]
      exact ⟨fun h4 => absurd h4 h1, fun h4 => absurd h4 (h2 h3)⟩
    · rw [handed_out h3]
  have other : ∀ {j}, k ≠ j → some j ≠ some k := fun h1 h2 => h1 (Option.some.inj h2).symm
  cases h with
  | @take l j h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine move (other (he.thread hn hc h5)) fun h10 => ?_
    rw [((ho.ring l).free b h10 h8).1]
    exact nofun
  | @leave l j rip o d t he' h1 h2 h3 h4 h5 h6 h7 h0 =>
    subst he'
    have hjk : k ≠ j := fun h => he (congrArg some h.symm)
    exact move nofun fun h10 => by rw [h0 b h10]; exact other hjk
  | @start j t nn r args P he' h1 h2 h4 h5 h6 h7 h8 =>
    subst he'
    have hjk : k ≠ j := fun h => he (congrArg some h.symm)
    refine move (other fun h => ?_) fun h9 => by rw [h8 b h9]; exact other hjk
    subst h
    obtain ⟨_, f1⟩ := there
    cases h6.symm.trans f1
  | @join j t c i u h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine move (P := fun b => B.own b = some t) (other (he.thread hn hc h5)) fun h9 h10 => ?_
    cases h9.symm.trans h10
    rcases hk with hk | ⟨_, hk⟩
    · exact (hw'.over h7).2 hk
    · exact hk c h6
  | @gain j nn r a len args he' h1 h2 h3 h4 h5 h6 h7 h8 =>
    subst he'
    have hjk : k ≠ j := fun h => he (congrArg some h.symm)
    exact move (P := fun b => a ≤ b ∧ b < a + len) (other hjk) fun h9 h10 => by cases (h8 b h9).symm.trans h10
  | @lose j nn a len args he' h1 h2 h3 h4 h5 h6 h7 h8 =>
    subst he'
    have hjk : k ≠ j := fun h => he (congrArg some h.symm)
    exact move (P := fun b => a ≤ b ∧ b < a + len) nofun fun h9 => by rw [h8 b h9]; exact other hjk
  | crash h1 => exact absurd h1 hcr
  | _ => exact Iff.rfl

/-- **A byte stays in memory as it is** where it lies in no word of a lock, no thread that acts has buffered a store of
    it, and it is owned or a lock's. -/
theorem Act.fixes (h : Act tr img os W n B s e s' B') (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash)
    (h1 : ∀ l' w, W.Word l' w → ¬ InWord w b)
    (h2 : ∀ j p, evOf e = some j → p ∈ bufOf s j → ¬ (p.addr ≤ b ∧ b < p.addr + p.bytes.length))
    (h3 : B.own b ≠ none ∨ ∃ l, W.Of l b) : s'.mem b = s.mem b := by
  have hc := h.calm hcr
  have store : ∀ {w v}, ¬ InWord w b → write64 s.mem (8 * w) v b = s.mem b := fun h1 => if_neg fun h2 => h1 h2
  have free : Free img os s e → s'.mem b = s.mem b := fun h1 => by
    cases hs with
    | exec h1' _ _ h4 _ h6 =>
      cases h6 <;> first | rfl | exact absurd h4 (h1 _ _ _)
    | @drain j t p rest h4 h5 =>
      exact apply_apart (h2 j p rfl (by rw [bufOf_some h4, h5]; exact List.mem_cons_self))
    | @call j r t ps h4 =>
      cases (show ps = [] from hc)
      exact call_mem h4 (fun a len h3 => by cases h1.2.2.1.symm.trans h3) fun p hp => h2 j p rfl hp
    | _ => first | exact hc.elim | rfl
  have call : ∀ {j nn args r}, e = .call j nn args r [] →
      (∀ a len, os.maps nn args r = some (a, len) → ¬ (a ≤ b ∧ b < a + len)) → s'.mem b = s.mem b := by
    rintro j nn args r rfl h4
    obtain ⟨t, h3, _, rfl, rfl, rfl, _⟩ := step_call hs
    exact call_mem h3 h4 fun p hp => h2 j p rfl hp
  cases h with
  | run _ _ h3 => exact free h3
  | drain h1 => subst h1; exact free trivial
  | @look l j v rip o d t he' g1 g2 g3 =>
    subst he'
    cases hs with
    | exec h1' _ _ h4' _ h6' =>
      cases g2.symm.trans h1'
      cases g1.symm.trans h4'
      cases h6' with
      | locked =>
        show write64 s.mem (t.addr o) _ b = _
        rw [g3]
        exact store (h1 _ _ (.inr rfl))
  | enter he' g1 g2 g3 =>
    subst he'
    rw [(step_xadd hs g1 g2).2.2, g3]
    exact store (h1 _ _ (.inl rfl))
  | take _ _ h3 => exact free h3
  | leave he' g1 g2 g3 =>
    subst he'
    rw [(step_xadd hs g1 g2).2.2, g3]
    exact store (h1 _ _ (.inr rfl))
  | start P h1 h2 h3 => exact call h1 (no_maps h3)
  | finish h1 h2 h3 h4 => exact call h1 (no_maps h4)
  | join _ _ h3 => exact free h3
  | @gain j nn r a len args g1 g2 _ g4 _ _ _ g8 g9 =>
    refine call g1 fun a' len' h10 h11 => ?_
    cases g4.symm.trans h10
    exact h3.elim (fun h => h (g9 b h11)) fun ⟨l, h⟩ => g8 l b h h11
  | lose h1 h2 h3 h4 => exact call h1 (no_maps h4)
  | crash h1 => exact absurd h1 hcr

/-- What a thread owns stays in memory as it is while others move. -/
theorem Act.keeps (h : Act tr img os W n B s e s' B') (ho : Ordered tr img W n B) (hw' : World tr img W n B s)
    (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash) (he : Else e k)
    (hb : B.own b = some k) : s'.mem b = s.mem b :=
  h.fixes hs hcr (fun _ _ h2 h3 => by cases (ho.queue_free h2 h3).symm.trans hb) (fun _ _ h1 hp h4 => he (h1.trans
    (congrArg some (Option.some.inj ((hw'.buffered ho hp h4.1 h4.2).symm.trans hb))))) (.inl (by rw [hb]; exact nofun))

/-- **What a free lock keeps stays in memory as it is**, whoever moves. -/
theorem Act.rests (h : Act tr img os W n B s e s' B') (ho : Ordered tr img W n B) (hw' : World tr img W n B s)
    (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash) (hk : W.keeps l b) (hl : (B.ring l).held = false) :
    s'.mem b = s.mem b :=
  h.fixes hs hcr (fun l' w h1 => W.keeps_word l l' w b hk h1)
    (fun _ _ _ hp h4 => by cases (hw'.buffered ho hp h4.1 h4.2).symm.trans ((ho.ring l).free b hk hl).1)
    (.inr ⟨l, .inr hk⟩)

end Gabbro.Core.S.Ledger
