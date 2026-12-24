module

public import Core.Lang.M0a.Proofs.Image.Several.Goes

/-
  What one thread knows stays true while the others move: the bytes it owns and what they hold (`Act.owns`,
  `Act.keeps`), and where it stands in each queue (`Act.stands`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- Where a thread stands at a lock: the lock is not shared yet and has the free node `f`; or it is, and the thread is
    out of the queue, or in it with the node `m` behind the node `p`: it waits, it has seen that its turn has come, or
    it holds the lock. -/
inductive Stand where
  | fresh (f : Nat)
  | out
  | waits (m p : Nat)
  | turn (m p : Nat)
  | holds (m p : Nat)

/-- Thread `k` stands so in the queue `g`, before the step `n`. -/
def Stands (tr : STrace) (img : SImage) (n : Nat) (g : Ring) (k : Nat) : Stand → Prop
  | .fresh f => g.shared = false ∧ g.line = [] ∧ g.held = false ∧ g.left = none ∧ g.front = f
  | .out => g.shared = true ∧ ∀ e ∈ g.line, e.1 ≠ k
  | .waits m p => g.shared = true ∧ (g.held = true → ¬ ∃ m', g.First k m') ∧
      ∃ l₁ l₂, g.line = l₁ ++ (k, m) :: l₂ ∧ (g.front :: l₁.map Prod.snd).getLast? = some p
  | .turn m p => g.shared = true ∧ g.First k m ∧ g.held = false ∧ g.front = p ∧ Seen tr img n g k
  | .holds m p => g.shared = true ∧ g.First k m ∧ g.held = true ∧ g.front = p

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n nn r rip w v : Nat} {args : List Nat} {s s' : SState} {t t' : Thread} {p : Pending} {e e' : SEv}
  {x : Nat → Option Nat} {st : Stand}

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

theorem Seen.mono (h : Seen tr img n g k) : Seen tr img (n + 1) g k :=
  let ⟨j, h1, h2⟩ := h; ⟨j, Nat.lt_succ_of_lt h1, h2⟩

theorem Stands.mono (h : Stands tr img n g k st) : Stands tr img (n + 1) g k st := by
  cases st with
  | turn m p => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.mono⟩
  | _ => exact h

/-- Another thread entered. -/
theorem Stands.entered (h : Stands tr img n g k st) (hg : g.shared = true) (hjk : k ≠ j)
    (hu : g.held = true → g.line ≠ []) :
    Stands tr img (n + 1) { g with line := g.line ++ [(j, m)] } k st := by
  cases st with
  | fresh f => cases h.1.symm.trans hg
  | out =>
    refine ⟨hg, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact h.2 e he
    · cases List.mem_singleton.mp he
      exact fun h1 => hjk h1.symm
  | waits m' p =>
    obtain ⟨_, h2, l₁, l₂, h3, h4⟩ := h
    refine ⟨hg, fun h5 => ?_, l₁, l₂ ++ [(j, m)], ?_, h4⟩
    · rintro ⟨m'', l', h6⟩
      change g.line ++ [(j, m)] = _ at h6
      cases h7 : g.line with
      | nil => exact hu h5 h7
      | cons c r =>
        rw [h7] at h6
        cases h6
        exact h2 h5 ⟨m'', r, h7⟩
    · show g.line ++ [(j, m)] = _
      rw [h3, List.append_assoc]
      rfl
  | turn m' p =>
    obtain ⟨_, ⟨r, h2⟩, h3, h4, h5⟩ := h
    exact ⟨hg, ⟨r ++ [(j, m)], congrArg (· ++ [(j, m)]) h2⟩, h3, h4, h5.mono⟩
  | holds m' p =>
    obtain ⟨_, ⟨r, h2⟩, h3, h4⟩ := h
    exact ⟨hg, ⟨r ++ [(j, m)], congrArg (· ++ [(j, m)]) h2⟩, h3, h4⟩

/-- Another thread, the first, took the lock. -/
theorem Stands.taken (h : Stands tr img n g k st) (hg : g.shared = true) (hjk : k ≠ j) (hf : g.First j m)
    (hh : g.held = false) : Stands tr img (n + 1) { g with held := true } k st := by
  cases st with
  | fresh f => cases h.1.symm.trans hg
  | out => exact h
  | waits m' p =>
    obtain ⟨_, _, h3⟩ := h
    refine ⟨hg, fun _ => ?_, h3⟩
    rintro ⟨m'', h4⟩
    exact hjk (first_one hf h4).1.symm
  | turn m' p => exact absurd (first_one hf h.2.1).1.symm hjk
  | holds m' p => cases hh.symm.trans h.2.2.1

/-- Another thread, the first, left. -/
theorem Stands.gone (h : Stands tr img n g k st) (hg : g.shared = true) (hjk : k ≠ j) (hf : g.First j m)
    {f : Option Nat} : Stands tr img (n + 1) ⟨true, m, g.line.tail, false, f⟩ k st := by
  obtain ⟨rest, hr⟩ := hf
  cases st with
  | fresh f => cases h.1.symm.trans hg
  | out => exact ⟨rfl, fun e he => h.2 e (List.mem_of_mem_tail he)⟩
  | waits m' p =>
    obtain ⟨_, _, l₁, l₂, h3, h4⟩ := h
    cases l₁ with
    | nil =>
      rw [hr] at h3
      cases h3
      exact absurd rfl hjk
    | cons c l₁ =>
      rw [hr] at h3
      cases h3
      refine ⟨rfl, nofun, l₁, l₂, congrArg List.tail hr, ?_⟩
      change (g.front :: m :: l₁.map Prod.snd).getLast? = _ at h4
      rw [List.getLast?_cons_cons] at h4
      exact h4
  | turn m' p => exact absurd (first_one ⟨rest, hr⟩ h.2.1).1.symm hjk
  | holds m' p => exact absurd (first_one ⟨rest, hr⟩ h.2.1).1.symm hjk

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
  | share h1 => exact h1
  | start _ h1 => subst h1; rfl
  | finish h1 => subst h1; rfl
  | join h1 => exact h1
  | gain h1 => subst h1; rfl
  | crash h1 => exact absurd h1 hk
  | lose h1 => subst h1; rfl

/-- A running thread stands as before while others move. -/
theorem Act.stands (h : Act tr img os W n B s e s' B') (ho : Ordered tr img W n B x) (hn : tr[n]? = some (s, e))
    (hcr : e ≠ .crash) (hk : B.live k) (he : Else e k) (l' : Nat) (hs : Stands tr img n (B.ring l') k st) :
    Stands tr img (n + 1) (B'.ring l') k st := by
  have hc := h.calm hcr
  cases h with
  | @enter l j m rip o d t he' h1 h2 h3 h4 h5 h6 =>
    subst he'
    by_cases hll : l' = l
    · subst hll
      rw [turn_same]
      exact hs.entered h6 (fun h => he (congrArg some h.symm)) (ho.ring l' h6).used
    · rw [turn_other hll]
      exact hs.mono
  | @take l j m h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    by_cases hll : l' = l
    · subst hll
      rw [turn_same]
      exact hs.taken h9 (he.thread hn hc h5) h7 h8
    · rw [turn_other hll]
      exact hs.mono
  | @leave l j m rip o d t he' h1 h2 h3 h4 h5 h6 h7 h8 =>
    subst he'
    by_cases hll : l' = l
    · subst hll
      rw [turn_same]
      exact hs.gone h8 (fun h => he (congrArg some h.symm)) h6
    · rw [turn_other hll]
      exact hs.mono
  | @share l j h1 h2 h3 h4 h5 h6 h7 h8 => exact absurd ((h8 k).mp hk) (he.thread hn hc h6)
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
theorem Act.owns (h : Act tr img os W n B s e s' B') (ho : Ordered tr img W n B x) (hw' : World tr img W n B s)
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
  | @enter l j m rip o d t he' h1 h2 h3 h4 h5 h6 h7 h8 =>
    subst he'
    have hjk : k ≠ j := fun h => he (congrArg some h.symm)
    exact move nofun fun h9 => by rw [h8 b h9]; exact other hjk
  | @take l j m h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine move (other (he.thread hn hc h5)) fun h10 => ?_
    rw [((ho.ring l h9).free b h10 h8).1]
    exact nofun
  | @leave l j m rip o d t he' h1 h2 h3 h4 h5 h6 h7 h8 h0 =>
    subst he'
    have hjk : k ≠ j := fun h => he (congrArg some h.symm)
    have q := ho.ring l h8
    show handed (handed B.own (W.keeps l) none) (InWord (B.ring l).front) (some j) b = some k ↔ _
    by_cases h9 : InWord (B.ring l).front b
    · rw [handed_in h9, (q.node _ List.mem_cons_self).2 b h9]
      exact ⟨fun h => absurd h (other hjk), nofun⟩
    · rw [handed_out h9]
      exact move nofun fun h10 => by rw [h0 b h10]; exact other hjk
  | @share l j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    refine move (P := fun b => InWord (W.tail l) b ∨ InWord (B.ring l).front b ∨ W.keeps l b) (o := none) nofun
      fun h15 => ?_
    rw [h14 b h15]
    exact other (he.thread hn hc h6)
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

/-- What a thread owns stays in memory as it is while others move. -/
theorem Act.keeps (h : Act tr img os W n B s e s' B') (ho : Ordered tr img W n B x) (hw' : World tr img W n B s)
    (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash) (he : Else e k)
    (hb : B.own b = some k) : s'.mem b = s.mem b := by
  have hc := h.calm hcr
  have word : ∀ {l' w}, (B.ring l').shared = true → (w = W.tail l' ∨ w ∈ (B.ring l').nodes) → ¬ InWord w b :=
    fun h1 h2 h3 => by cases (ho.queue_free h1 h2 h3).symm.trans hb
  have store : ∀ {w v}, ¬ InWord w b → write64 s.mem (8 * w) v b = s.mem b := fun h1 => if_neg fun h2 => h1 h2
  have free : Free img os s e → s'.mem b = s.mem b := fun h1 => by
    cases hs with
    | exec h1' _ _ h4 _ h6 =>
      cases h6 <;> first | rfl | exact absurd h4 (h1 _ _).1 | exact absurd h4 (h1 _ _).2
    | @drain j t p rest h2 h3 =>
      refine apply_apart fun h4 => he (congrArg some ?_)
      have h5 : p ∈ bufOf s j := by rw [bufOf_some h2, h3]; exact List.mem_cons_self
      exact Option.some.inj ((hw'.buffered ho h5 h4.1 h4.2).symm.trans hb)
    | @call j r t ps h2 =>
      cases (show ps = [] from hc)
      refine call_mem h2 (fun a len h3 => by cases h1.2.2.1.symm.trans h3) fun p hp h4 => he (congrArg some ?_)
      exact Option.some.inj ((hw'.buffered ho hp h4.1 h4.2).symm.trans hb)
    | _ => first | exact hc.elim | rfl
  have call : ∀ {j nn args r}, e = .call j nn args r [] →
      (∀ a len, os.maps nn args r = some (a, len) → ¬ (a ≤ b ∧ b < a + len)) → s'.mem b = s.mem b := by
    rintro j nn args r rfl h2
    obtain ⟨t, h3, _, rfl, rfl, rfl, _⟩ := step_call hs
    refine call_mem h3 h2 fun p hp h4 => he (congrArg some ?_)
    exact Option.some.inj ((hw'.buffered ho hp h4.1 h4.2).symm.trans hb)
  cases h with
  | run _ _ h3 => exact free h3
  | drain h1 => subst h1; exact free trivial
  | @look l j p rip o d t he' h1 h2 h3 h4 h5 h6 h7 =>
    subst he'
    cases hs with
    | exec h1' _ _ h4' _ h6' =>
      cases h2.symm.trans h1'
      cases h1.symm.trans h4'
      cases h6' with
      | cmpxchgNe => rfl
      | cmpxchgEq =>
        show write64 s.mem (t.addr o) (t.reg d) b = _
        rw [h3]
        exact store (word h6 (.inr h7.node))
  | enter he' h1 h2 h3 h4 h5 h6 =>
    subst he'
    rw [(step_xchg hs h1 h2).2.2, h3]
    exact store (word h6 (.inl rfl))
  | take _ _ h3 => exact free h3
  | leave he' h1 h2 h3 h4 h5 h6 h7 h8 =>
    subst he'
    rw [(step_xchg hs h1 h2).2.2, h3]
    exact store (word h8 (.inr (First_node h6)))
  | share _ _ h3 => exact free h3
  | start P h1 h2 h3 => exact call h1 (no_maps h3)
  | finish h1 h2 h3 h4 => exact call h1 (no_maps h4)
  | join _ _ h3 => exact free h3
  | @gain j nn r a len args h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine call h1 fun a' len' h10 h11 => ?_
    cases h4.symm.trans h10
    cases (h9 b h11).symm.trans hb
  | lose h1 h2 h3 h4 => exact call h1 (no_maps h4)
  | crash h1 => exact absurd h1 hcr

end Gabbro.Core.S.Ledger
