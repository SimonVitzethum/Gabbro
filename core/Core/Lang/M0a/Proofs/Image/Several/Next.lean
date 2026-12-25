module

public import Mathlib.Data.Nat.ModEq
public import Core.Trusted.Proofs.Platform.Locked
public import Core.Lang.M0a.Proofs.Image.Several.World

/-
  How the state beside the books goes on with one step of the machine: the threads and the buffers (`World.next`), the
  words of the queues where the step is free (`World.words_free`), and what the locked instructions do to them.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n r rip w v : Nat} {s s' : SState} {t t' : Thread} {p : Pending} {e e' : SEv} {o : Mem} {d : GReg}

theorem write_word (m : Bytes) (l v : Nat) : write64 m (8 * l) v = storeWord m l v := by
  have h1 : (bytesOf v).length = 8 := by rw [bytesOf, List.length_map, List.length_range]
  funext x
  show (if 8 * l ≤ x ∧ x < 8 * l + 8 then _ else _) = if 8 * l ≤ x ∧ x < 8 * l + (bytesOf v).length then _ else _
  rw [h1]
  split
  · rename_i h
    have h2 : x - 8 * l < 8 := Nat.sub_lt_left_of_lt_add h.1 h.2
    rw [bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h2]
    exact (Nat.mod_mod _ _).symm
  · rfl

/-- The books after the step `n`, where only the buffers are new. -/
def pendAfter (tr : STrace) (img : SImage) (n : Nat) (B : Book) : Nat → List Nat := fun j => held tr img n j (B.pend j)

/-- No call of the step starts or ends a thread. -/
def Stays (os : Os) (s : SState) (e : SEv) : Prop :=
  ∀ k n args r ps, e = .call k n args r ps → os.exits n = false ∧ os.spawn s.hist n args = none

theorem Free.stays (h : Free img os s e) : Stays os s e := by
  rintro k n args r ps rfl
  exact ⟨h.1, h.2.1⟩

theorem calm_crash (hc : Calm e) (hn : tr[n]? = some (s, e)) : ∀ u, tr[n]? ≠ some (u, SEv.crash) := by
  intro u h
  cases hn.symm.trans h
  exact hc

theorem no_crash (h : ¬ CrashBetween tr a n) (h1 : ∀ u, tr[n]? ≠ some (u, SEv.crash)) :
    ¬ CrashBetween tr a (n + 1) := by
  rintro ⟨c, u, c1, c2, c3⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp c2 with c2 | rfl
  · exact h ⟨c, u, c1, c2, c3⟩
  · exact h1 u c3

theorem EndedAt.next (h : EndedAt tr n s k i) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s')
    (hc : Calm e) : EndedAt tr (n + 1) s' k i := by
  obtain ⟨h1, h2, h3, th, th', u, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨u', a1, a2, a3⟩ := calm_thread hs hc h7
  refine ⟨h1, Nat.lt_succ_of_lt h2, no_crash h3 (calm_crash hc hn), th, th', u', h4, h5, h6, a1, ?_, a2.trans h9⟩
  rcases a3 with a3 | ⟨_, _, _, _, _, _, a3⟩
  · exact a3.trans h8
  · cases a3.symm.trans h8

/-- The machine side of the books after a calm step: which steps stand in the buffers. -/
theorem World.held_next (h : World tr img W n B s) (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') (hc : Calm e) :
    ∃ a ≤ n + 1, (a = 0 ∨ ∃ u, tr[a - 1]? = some (u, SEv.crash)) ∧ ¬ CrashBetween tr (a - 1) (n + 1) ∧
      ∀ k, Held tr img a (n + 1) k (pendAfter tr img n B k) (bufOf s' k) := by
  obtain ⟨a, h1, h2, h3, h4⟩ := h.held
  exact ⟨a, Nat.le_succ_of_le h1, h2, no_crash h3 (calm_crash hc hn), fun k => (h4 k).step hmap hun hn hs hc h1⟩

theorem runs_next (h : ∀ k, B.live k ↔ ∃ t, s.threads k = some t ∧ t.done = false) (hs : SStep img.code os hw s e s')
    (hc : Calm e) (hy : Stays os s e) (k : Nat) : B.live k ↔ ∃ t, s'.threads k = some t ∧ t.done = false := by
  refine (h k).trans ⟨fun ⟨t, h1, h2⟩ => ?_, fun ⟨t', h1, h2⟩ => ?_⟩
  · obtain ⟨t', a1, _, a3 | ⟨_, _, _, _, a3, a4, _⟩⟩ := calm_thread hs hc h1
    · exact ⟨t', a1, a3.trans h2⟩
    · cases (hy _ _ _ _ _ a3).1.symm.trans a4
  · cases h3 : s.threads k with
    | none =>
      obtain ⟨_, _, _, _, _, a1, a2⟩ := calm_none hs hc h3 (by rw [h1]; exact nofun)
      rw [(hy _ _ _ _ _ a1).2] at a2
      cases a2
    | some t =>
      obtain ⟨t'', a1, _, a3 | ⟨_, _, _, _, a3, a4, _⟩⟩ := calm_thread hs hc h3
      · cases a1.symm.trans h1
        exact ⟨t, rfl, a3.symm.trans h2⟩
      · cases (hy _ _ _ _ _ a3).1.symm.trans a4

/-- The buffers of the books after a step hold no store that is new, but that of the step itself. -/
theorem buffers_after (hn : tr[n]? = some (s, e))
    (hp : (∃ k rip o d, e = .exec k rip ∧ img.code rip = some (.store o d)) → ∀ y ∈ tr.touches img n, y.atomic = false)
    {own : Nat → Option Nat} {ring : Nat → Ring} {live : Nat → Prop} {done : Nat → Option Nat} :
    Buffers tr img B ⟨own, ring, pendAfter tr img n B, live, done⟩ n := by
  intro j x hx
  change x ∈ held tr img n j (B.pend j) at hx
  rw [held, hn] at hx
  split at hx
  · rename_i u k rip h1
    cases h1
    split at hx
    · rename_i hk
      subst hk
      split at hx
      · rename_i o d h2
        rcases List.mem_append.mp hx with hx | hx
        · exact .inl hx
        · refine .inr ⟨List.mem_singleton.mp hx, ?_, hp ⟨k, rip, o, d, rfl, h2⟩⟩
          rw [STrace.thread, hn]
          rfl
      · exact .inl hx
    · exact .inl hx
  · split at hx
    · exact .inl (List.mem_of_mem_tail hx)
    · exact .inl hx
  · split at hx
    · cases hx
    · exact .inl hx
  · exact .inl hx

/-- No buffered store is atomic after a step, where the stores of the step are not. -/
theorem World.plain_next (h : World tr img W n B s) (hn : tr[n]? = some (s, e))
    (hp : (∃ k rip o d, e = .exec k rip ∧ img.code rip = some (.store o d)) →
      ∀ y ∈ tr.touches img n, y.atomic = false) :
    ∀ k, ∀ m ∈ pendAfter tr img n B k, ∀ y ∈ tr.touches img m, y.atomic = false := by
  intro k m hm
  rcases buffers_after (B := B) hn hp (own := B.own) (ring := B.ring) (live := B.live) (done := B.done) k m hm with
    h1 | ⟨rfl, _, h1⟩
  · exact h.plain k m h1
  · exact h1

/-- The state after a calm step that starts and ends no thread. -/
theorem World.next (h : World tr img W n B s) (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') (hc : Calm e) (hy : Stays os s e)
    (hp : (∃ k rip o d, e = .exec k rip ∧ img.code rip = some (.store o d)) → ∀ y ∈ tr.touches img n, y.atomic = false)
    {own : Nat → Option Nat} {ring : Nat → Ring}
    (hw' : ∀ l, Words W l (ring l) s'.mem) :
    World tr img W (n + 1) ⟨own, ring, pendAfter tr img n B, B.live, B.done⟩ s' :=
  ⟨h.held_next hmap hun hn hs hc, h.plain_next hn hp, runs_next h.runs hs hc hy,
    fun k i hk => (h.ended k i hk).next hn hs hc, hw'⟩

/-- The words of a queue are owned by nobody. -/
theorem Ordered.queue_free (h : Ordered tr img W n B) (hw' : W.Word l w) (hb : InWord w b) : B.own b = none :=
  ((h.ring l).words w b hw' hb).1

theorem World.words_of (h : World tr img W n B s) (ho : Ordered tr img W n B)
    (h1 : ∀ b, B.own b = none → s'.mem b = s.mem b) (l : Nat) :
    Words W l (B.ring l) s'.mem :=
  (h.words l).stay fun _ b hw' hb => h1 b (ho.queue_free hw' hb)

theorem World.apart (h : World tr img W n B s) (ho : Ordered tr img W n B) (hb : B.own b = none) :
    ∀ k, ∀ p ∈ bufOf s k, ¬ (p.addr ≤ b ∧ b < p.addr + p.bytes.length) := fun k p hp h1 => by
  cases hb.symm.trans (h.buffered ho hp h1.1 h1.2)

/-- A free step changes no word of a queue. -/
theorem World.words_free (h : World tr img W n B s) (ho : Ordered tr img W n B) (hs : SStep img.code os hw s e s')
    (hc : Calm e) (hf : Free img os s e) (l : Nat) : Words W l (B.ring l) s'.mem :=
  h.words_of ho (fun _ hb => calm_mem hs hc hf (h.apart ho hb)) l

/-- Who makes a calm step runs. -/
theorem World.acting (h : World tr img W n B s) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s')
    (hc : Calm e) (hk : tr.thread n = some k) : B.live k := by
  rw [STrace.thread, hn] at hk
  refine (h.runs k).mpr ?_
  cases hs with
  | exec h1 h2 => cases hk; exact ⟨_, h1, h2⟩
  | call h1 h2 => cases hk; exact ⟨_, h1, h2⟩
  | wait h1 h2 => cases hk; exact ⟨_, h1, h2⟩
  | intr h1 h2 => cases hk; exact ⟨_, h1, h2⟩
  | miss h1 h2 => cases hk; exact ⟨_, h1, h2⟩
  | flush h1 h2 => cases hk; exact ⟨_, h1, h2⟩
  | _ => first | exact hc.elim | cases hk

theorem bufOf_upd {z : SState} {th : Nat → Option Thread} (h : z.threads = fun j => if j = k then some t' else th j) :
    bufOf z k = t'.buf := bufOf_some (by rw [h]; exact if_pos rfl)

/-- What a locked addition does. -/
theorem step_xadd (hs : SStep img.code os hw s (.exec k rip) s') (hi : img.code rip = some (.locked .xadd o d))
    (ht : s.threads k = some t) : t.buf = [] ∧ bufOf s' k = [] ∧
      s'.mem = write64 s.mem (t.addr o) (read64 s.mem (t.addr o) + t.reg d) := by
  cases hs with
  | exec h1 _ _ h4 _ h6 =>
    cases ht.symm.trans h1
    cases hi.symm.trans h4
    cases h6 with
    | locked _ _ _ _ h7 => exact ⟨h7, (bufOf_upd (by rfl)).trans (Thread.locked_buf.trans h7), rfl⟩

/-- A look writes back the number it finds: the same number in its place, or that number itself. -/
theorem look_put (m : Bytes) (w : Nat) (h : v < 2 ^ 64) :
    LockOp.put .cmpxchg (read64 m (8 * w)) v v = wordOf m w := by
  show (if word (read64 m (8 * w)) = word v then v else read64 m (8 * w)) = read64 m (8 * w)
  split
  · next h1 => exact ((Nat.mod_eq_of_lt (wordOf_lt m w)).symm.trans (h1.trans (Nat.mod_eq_of_lt h))).symm
  · rfl

/-- What a look does: it changes nothing in memory. -/
theorem step_look (hs : SStep img.code os hw s (.exec k rip) s') (hi : img.code rip = some (.locked .cmpxchg o d))
    (ht : s.threads k = some t) (ha : t.addr o = 8 * w) (h1 : t.reg .rax = t.reg d) (h2 : t.reg d < 2 ^ 64) :
    t.buf = [] ∧ bufOf s' k = [] ∧ ∀ w', wordOf s'.mem w' = wordOf s.mem w' := by
  cases hs with
  | exec h1' _ _ h4 _ h6 =>
    cases ht.symm.trans h1'
    cases hi.symm.trans h4
    cases h6 with
    | locked _ _ _ _ h7 =>
      refine ⟨h7, (bufOf_upd (by rfl)).trans (Thread.locked_buf.trans h7), fun w' => ?_⟩
      show wordOf (write64 s.mem (t.addr o) (LockOp.put .cmpxchg (read64 s.mem (t.addr o)) (t.reg d) (t.reg .rax))) w'
          = _
      rw [ha, h1, write_word, look_put _ _ h2]
      by_cases hw' : w' = w
      · subst hw'
        exact wordOf_store (wordOf_lt _ _)
      · exact wordOf_other hw'

/-- A locked instruction of the trace. -/
theorem step_locks {q : LockOp} (hn : tr[n]? = some (s, .exec k rip)) (hi : img.code rip = some (.locked q o d))
    (ht : s.threads k = some t)
    (ha : t.addr o = 8 * w) : LocksAt tr img n k w := by
  refine ⟨⟨k, t.addr o, true, q.put (read64 s.mem (t.addr o)) (t.reg d) (t.reg .rax), true, true⟩, ?_, rfl, ha, rfl,
      rfl⟩
  rw [STrace.access, hn]
  show (s.threads k).bind _ = _
  rw [ht, Option.bind_some, hi]

/-- The words of a queue after one more thread entered. -/
theorem Words.enter {mem : Bytes} (h : Words W l g mem) :
    Words W l { g with line := g.line ++ [k] } (storeWord mem (W.next l) (wordOf mem (W.next l) + 1)) := by
  refine ⟨wordOf_stored.trans ?_, (wordOf_other (W.next_turn l).symm).trans h.turn⟩
  rw [h.next, Nat.mod_add_mod, List.length_append]
  rfl

/-- The words of a queue after its first left. -/
theorem Words.leave {mem : Bytes} (h : Words W l g mem) (h1 : g.line ≠ []) {c : Bool} {f : Option Nat} :
    Words W l ⟨g.front + 1, g.line.tail, c, f⟩ (storeWord mem (W.turn l) (wordOf mem (W.turn l) + 1)) := by
  refine ⟨(wordOf_other (W.next_turn l)).trans (h.next.trans ?_), wordOf_stored.trans ?_⟩
  · show _ = (g.front + 1 + g.line.tail.length) % _
    rw [List.length_tail, Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel (List.length_pos_iff.mpr h1)]
  · rw [h.turn, Nat.mod_add_mod]

/-- The words of a queue after a store to a word that is none of them. -/
theorem Words.other {mem : Bytes} (h : Words W l g mem) (h1 : ¬ W.Word l w) : Words W l g (storeWord mem w v) :=
  ⟨(wordOf_other fun h2 => h1 (.inl h2.symm)).trans h.next, (wordOf_other fun h2 => h1 (.inr h2.symm)).trans h.turn⟩

theorem Words.same {mem mem' : Bytes} (h : Words W l g mem) (h1 : ∀ w, wordOf mem' w = wordOf mem w) :
    Words W l g mem' := ⟨(h1 _).trans h.next, (h1 _).trans h.turn⟩

/-- The number of the first in the queue is the one the lock serves, and no other number in the queue is. -/
theorem Words.first {mem : Bytes} (h : Words W l g mem) (h1 : g.line.length < 2 ^ 64) {l₁ l₂ : List Nat}
    (h2 : g.line = l₁ ++ k :: l₂) (h3 : wordOf mem (W.turn l) = (g.front + l₁.length) % 2 ^ 64) : g.First k := by
  rw [h.turn] at h3
  have h4 : l₁.length < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt ?_ h1
    rw [h2, List.length_append]
    exact Nat.le_add_right _ _
  have h5 : l₁.length = 0 := by
    have h6 : 0 % 2 ^ 64 = l₁.length % 2 ^ 64 := Nat.ModEq.add_left_cancel' g.front h3
    rw [Nat.zero_mod, Nat.mod_eq_of_lt h4] at h6
    exact h6.symm
  exact ⟨l₂, h2.trans (by rw [List.eq_nil_of_length_eq_zero h5]; rfl)⟩

end Gabbro.Core.S.Ledger
