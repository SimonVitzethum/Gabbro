module

public import Core.Lang.M0a.Proofs.Image.Several.Next

/-
  What a text has to say of each step of its run on S (`Act`): only what the thread that makes the step knows, its
  registers, the bytes it owns and its place in a queue. Each such step is one the books allow (`Act.uses`), and the
  books and the state go on with it (`Act.goes`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- Thread `k` has looked at the front node of the queue with a locked access since the lock was left last. -/
def Seen (tr : STrace) (img : SImage) (n : Nat) (g : Ring) (k : Nat) : Prop :=
  ∃ j < n, LocksAt tr img j k g.front ∧ ∀ e, g.left = some e → e < j

/-- The step touches only bytes its thread owns, none of them atomically. -/
def Plain (tr : STrace) (img : SImage) (B : Book) (n : Nat) : Prop :=
  ∀ y ∈ tr.touches img n, y.outside = false ∧ y.atomic = false ∧
    ∀ b, y.addr ≤ b → b < y.addr + y.len → B.own b = some y.who

section
variable (tr : STrace) (img : SImage) (os : Os) (W : Sites)

/-- What the step `n`, the event `e` from the state `s` to `s'`, does to the books `B`. -/
inductive Act (n : Nat) (B : Book) (s : SState) (e : SEv) (s' : SState) : Book → Prop where
  /-- A step on what the thread owns. -/
  | run : Calm e → (∀ k p, e ≠ .drain k p) → Free img os s e → Plain tr img B n → NoLock tr img n →
      Act n B s e s' ⟨B.own, B.ring, pendAfter tr img n B, B.live, B.done⟩
  | drain {k : Nat} {p : Pending} : e = .drain k p →
      Act n B s e s' ⟨B.own, B.ring, pendAfter tr img n B, B.live, B.done⟩
  /-- A look at the node before the thread's own. -/
  | look {l k p rip : Nat} {o : Mem} {d : GReg} {t : Thread} : e = .exec k rip → img.code rip = some (.cmpxchg o d) →
      s.threads k = some t → t.addr o = 8 * p → t.reg .rax = 0 → t.reg d = 0 → (B.ring l).shared = true →
      (B.ring l).Behind k p → NoLock tr img n →
      Act n B s e s' ⟨B.own, B.ring, pendAfter tr img n B, B.live, B.done⟩
  /-- The exchange of the tail with a node made ready. -/
  | enter {l k m rip : Nat} {o : Mem} {d : GReg} {t : Thread} : e = .exec k rip → img.code rip = some (.xchg o d) →
      s.threads k = some t → t.addr o = 8 * W.tail l → t.reg d = 8 * m → 8 * m < 2 ^ 64 → (B.ring l).shared = true →
      W.node l m → (∀ b, InWord m b → B.own b = some k) → (∀ e ∈ (B.ring l).line, e.1 ≠ k) → wordOf s.mem m ≠ 0 →
      NoLock tr img n →
      Act n B s e s' (B.turn l { B.ring l with line := (B.ring l).line ++ [(k, m)] } (handed B.own (InWord m) none)
        (pendAfter tr img n B))
  /-- The step at which the lock is taken, after a look that found the node before free. -/
  | take {l k m : Nat} : Calm e → (∀ k p, e ≠ .drain k p) → Free img os s e → Plain tr img B n →
      tr.thread n = some k → tr.op img n = some (.acquire l (W.rank l)) → (B.ring l).First k m →
      (B.ring l).held = false → (B.ring l).shared = true → Seen tr img n (B.ring l) k →
      (∀ l' m', (B.ring l').First k m' → (B.ring l').held = true → W.rank l' < W.rank l) →
      Act n B s e s' (B.turn l { B.ring l with held := true } (handed B.own (W.keeps l) (some k))
        (pendAfter tr img n B))
  /-- The exchange that sets the holder's node to zero. -/
  | leave {l k m rip : Nat} {o : Mem} {d : GReg} {t : Thread} : e = .exec k rip → img.code rip = some (.xchg o d) →
      s.threads k = some t → t.addr o = 8 * m → t.reg d = 0 → tr.op img n = some (.release l) → (B.ring l).First k m →
      (B.ring l).held = true → (B.ring l).shared = true → (∀ b, W.keeps l b → B.own b = some k) →
      Act n B s e s' (B.turn l ⟨true, m, (B.ring l).line.tail, false, some n⟩
        (handed (handed B.own (W.keeps l) none) (InWord (B.ring l).front) (some k)) (pendAfter tr img n B))
  /-- The only thread shares a lock whose words it has written. -/
  | share {l k : Nat} : Calm e → (∀ k p, e ≠ .drain k p) → Free img os s e → Plain tr img B n → NoLock tr img n →
      tr.thread n = some k → bufOf s' k = [] → (∀ j, B.live j ↔ j = k) → (B.ring l).shared = false →
      (B.ring l).line = [] → (B.ring l).held = false → (B.ring l).left = none → W.node l (B.ring l).front →
      (∀ b, InWord (W.tail l) b ∨ InWord (B.ring l).front b ∨ W.keeps l b → B.own b = some k) →
      Words W l (B.ring l) s'.mem →
      Act n B s e s' (B.turn l { B.ring l with shared := true }
        (handed B.own (fun b => InWord (W.tail l) b ∨ InWord (B.ring l).front b ∨ W.keeps l b) none)
        (pendAfter tr img n B))
  /-- A thread with an empty buffer starts another and gives it the bytes `P`. -/
  | start {k t nn r : Nat} {args : List Nat} (P : Nat → Prop) : e = .call k nn args r [] → os.exits nn = false →
      os.maps nn args r = none → Plain tr img B n → NoLock tr img n → s.threads t = none → s'.threads t ≠ none →
      (∀ b, P b → B.own b = some k) → Keeps os nn args r →
      Act n B s e s' ⟨handed B.own P (some t), B.ring, pendAfter tr img n B, fun j => B.live j ∨ j = t, B.done⟩
  /-- A thread with an empty buffer ends, outside every queue. -/
  | finish {k nn r : Nat} {args : List Nat} : e = .call k nn args r [] → os.exits nn = true →
      os.spawn s.hist nn args = none → os.maps nn args r = none → Plain tr img B n → NoLock tr img n →
      bufOf s k = [] → (∀ l, ∀ e ∈ (B.ring l).line, e.1 ≠ k) → Keeps os nn args r →
      Act n B s e s' ⟨B.own, B.ring, pendAfter tr img n B, fun j => B.live j ∧ j ≠ k,
        fun j => if j = k then some n else B.done j⟩
  /-- A thread has waited for the end of another. -/
  | join {k t c i : Nat} {u : Thread} : Calm e → (∀ k p, e ≠ .drain k p) → Free img os s e → Plain tr img B n →
      tr.thread n = some k → tr.op img n = some (.join c) → B.done t = some i → s.threads t = some u →
      img.decl.ctxOf u.entry = some c →
      Act n B s e s' ⟨handed B.own (fun b => B.own b = some t) (some k), B.ring, pendAfter tr img n B, B.live, B.done⟩
  /-- A thread maps memory; whatever was there before came before, and nobody owns any of it. -/
  | gain {k nn r a len : Nat} {args : List Nat} : e = .call k nn args r [] → os.exits nn = false →
      os.spawn s.hist nn args = none → os.maps nn args r = some (a, len) → Plain tr img B n → NoLock tr img n →
      (∀ b, a ≤ b ∧ b < a + len → (∀ i < n + 1, Hits tr img i b → i = n ∨ SHb tr img i n) ∧
        ∀ j, ∀ s ∈ pendAfter tr img n B j, ¬ Hits tr img s b) →
      (∀ l b, (B.ring l).shared = true →
        (∃ w ∈ (B.ring l).nodes, InWord w b) ∨ InWord (W.tail l) b ∨ W.keeps l b → ¬ (a ≤ b ∧ b < a + len)) →
      (∀ b, a ≤ b ∧ b < a + len → B.own b = none) →
      Act n B s e s' ⟨handed B.own (fun b => a ≤ b ∧ b < a + len) (some k), B.ring, pendAfter tr img n B,
        B.live, B.done⟩
  | crash {B' : Book} : e = .crash → (∀ l, (B'.ring l).shared = false) → (∀ k, B'.pend k = []) →
      (∀ k, B'.done k = none) → (∀ b k, B'.own b = some k → B'.live k) → (∀ k, B'.live k ↔ k = 0) →
      Act n B s e s' B'
  /-- A thread gives memory back that it owns, none of it kept by a lock. -/
  | lose {k nn a len : Nat} {args : List Nat} : e = .call k nn args 0 [] → os.exits nn = false →
      os.spawn s.hist nn args = none → os.maps nn args 0 = none → os.unmaps nn args = some (a, len) →
      (a, len) ∉ os.loaded → Plain tr img B n → NoLock tr img n → (∀ b, a ≤ b ∧ b < a + len → B.own b = some k) →
      (∀ l b, a ≤ b ∧ b < a + len → ¬ W.keeps l b) →
      Act n B s e s' ⟨handed B.own (fun b => a ≤ b ∧ b < a + len) none, B.ring, pendAfter tr img n B, B.live, B.done⟩

end

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n r rip w v : Nat} {s s' : SState} {t t' : Thread} {p : Pending} {e e' : SEv} {o : Mem} {d : GReg}

theorem drain_only (hd : ∀ k p, e ≠ .drain k p) (hn : tr[n]? = some (s, e)) (h : tr.actor n = some k) :
    tr.thread n = some k := by
  rcases actor_some h with h | ⟨u, p, h⟩
  · exact h
  · cases hn.symm.trans h
    exact absurd rfl (hd k p)

/-- A step on what its thread owns is one the books allow, if what it does to locks is. -/
theorem uses_plain (h : World tr img W n B s) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s')
    (hc : Calm e) (hd : ∀ k p, e ≠ .drain k p) (hp : Plain tr img B n)
    (ha : ∀ l r, tr.op img n = some (.acquire l r) → r = W.rank l ∧ ∃ k m, tr.thread n = some k ∧
      (B.ring l).First k m ∧ (B.ring l).held = false ∧ (B.ring l).shared = true ∧
      (∀ e, (B.ring l).left = some e → ∃ j, e < j ∧ j < n ∧ LocksAt tr img j k (B.ring l).front) ∧
      ∀ l' m', (B.ring l').First k m' → (B.ring l').held = true → W.rank l' < W.rank l)
    (hr : ∀ l, tr.op img n ≠ some (.release l)) : Uses tr img W B n := by
  refine ⟨fun y hy => ?_, fun k hk => h.acting hn hs hc hk, fun u k p h1 => ?_, ha, fun l h1 => absurd h1 (hr l)⟩
  · obtain ⟨h1, h3, h4⟩ := hp y hy
    refine ⟨h1, h.acting hn hs hc (drain_only hd hn (touch_actor hy h1)), fun _ => h4, fun h5 => ?_⟩
    cases h3.symm.trans h5
  · cases hn.symm.trans h1
    exact absurd rfl (hd k p)

/-- A locked step on a word of a shared lock is one the books allow. -/
theorem uses_lock (h : World tr img W n B s) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') (hl : LocksAt tr img n k w) (h1 : (B.ring l).shared = true)
    (h2 : w = W.tail l ∨ (B.ring l).Behind k w ∨ (B.ring l).First k w ∧ tr.op img n = some (.release l))
    (ha : ∀ l r, tr.op img n ≠ some (.acquire l r))
    (hr : ∀ l, tr.op img n = some (.release l) → ∃ m, (B.ring l).First k m ∧ (B.ring l).held = true ∧
      (B.ring l).shared = true) : Uses tr img W B n := by
  have hk : tr.thread n = some k := locks_thread hl
  refine ⟨fun y hy => ?_, fun j hj => h.acting hn hs trivial hj, fun u j p h3 => ?_, fun l r h3 => absurd h3 (ha l r),
    fun l h3 => ?_⟩
  · obtain ⟨v, h3⟩ := locks_touch hl
    rw [h3] at hy
    cases List.mem_singleton.mp hy
    refine ⟨rfl, h.acting hn hs trivial hk, nofun, fun _ => ⟨rfl, l, w, h1, rfl, hl, h2⟩⟩
  · cases hn.symm.trans h3
  · obtain ⟨m, h4, h5, h6⟩ := hr l h3
    exact ⟨k, m, hk, h4, h5, h6⟩

theorem quits_of (hn1 : tr[n + 1]? = some (s', e')) (hk : tr.thread n = some k) (ht : s'.threads k = some t')
    (hb : bufOf s' k = []) : Quits tr n k := by
  refine ⟨hk, t', ?_, (bufOf_some ht).symm.trans hb⟩
  rw [STrace.threadAt, hn1]
  exact ht

/-- Each step a text says so is one the books allow. -/
theorem Act.uses (hcold : tr.Cold) (ho : Ordered tr img W n B fun _ => none) (h : Act tr img os W n B s e s' B')
    (hw' : World tr img W n B s) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') : Uses tr img W B n := by
  have calm : ∀ {k nn args r}, Calm (.call k nn args r []) := rfl
  cases h with
  | run h1 h2 _ h4 h5 => exact uses_plain hw' hn hs h1 h2 h4 (fun l r h6 => absurd h6 ((h5 l).1 r)) fun l => (h5 l).2
  | @drain k p he =>
    subst he
    obtain ⟨a, a1, a2, a3, a4⟩ := hw'.held
    obtain ⟨m, b1, b2, b3⟩ := (a4 k).arrives hn hs a1 a2 a3
    have hm : m ∈ B.pend k := b1 ▸ List.mem_cons_self
    have hop := op_drain (img := img) hn
    refine ⟨fun y hy => ?_, fun j hj => ?_, fun u j q h1 => ?_, fun l r h1 => ?_, fun l h1 => ?_⟩
    · rw [STrace.touches, hn] at hy
      cases List.mem_singleton.mp hy
      have hat : ¬ ∃ m a, tr.DrainOf img m n ∧ tr.access img m = some a ∧ a.atomic = true := by
        rintro ⟨m', c, c1, c2, c3⟩
        cases drain_one hcold hn b3 c1
        obtain ⟨u, rip, o, d, t, d1, d2, d3, _⟩ := b2
        have d4 : (⟨c.thread, false, c.addr, 8, c.writes, c.atomic⟩ : STouch) ∈ tr.touches img m := by
          rw [STrace.touches, d1]
          show _ ∈ (tr.access img m).toList.map _
          rw [c2]
          exact List.mem_singleton.mpr rfl
        cases c3.symm.trans (hw'.plain k m hm _ d4)
      refine ⟨rfl, (ho.pend k m hm).2.2.1, fun _ b h1 h2 => ?_, fun h1 => ?_⟩
      · exact (ho.pend k m hm).2.2.2 b (puts_hits b2 h1 h2)
      · cases h1.symm.trans (@decide_eq_false _ (Classical.propDecidable _) hat)
    · cases (thread_drain hn).symm.trans hj
    · cases hn.symm.trans h1
      exact ⟨m, hm, .sync ⟨(ho.pend k m hm).1, .inl b3⟩, fun b h1 h2 => puts_hits b2 h1 h2⟩
    · cases hop.symm.trans h1
    · cases hop.symm.trans h1
  | look he h1 h2 h3 h4 h5 h6 h7 h8 =>
    subst he
    exact uses_lock hw' hn hs (step_locks hn (.inr h1) h2 h3) h6 (.inr (.inl h7)) (fun l r => (h8 l).1 r)
      fun l h9 => absurd h9 (h8 l).2
  | enter he h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    subst he
    exact uses_lock hw' hn hs (step_locks hn (.inl h1) h2 h3) h6 (.inl rfl) (fun l r => (h11 l).1 r)
      fun l h9 => absurd h9 (h11 l).2
  | @take l k m h1 h2 _ h4 h5 h6 h7 h8 h9 h10 h11 =>
    refine uses_plain hw' hn hs h1 h2 h4 (fun l' r h12 => ?_) fun l' h12 => by cases h6.symm.trans h12
    cases h6.symm.trans h12
    obtain ⟨j, c1, c2, c3⟩ := h10
    exact ⟨rfl, k, m, h5, h7, h8, h9, fun e he => ⟨j, c3 e he, c1, c2⟩, h11⟩
  | leave he h1 h2 h3 h4 h5 h6 h7 h8 _ =>
    subst he
    refine uses_lock hw' hn hs (step_locks hn (.inl h1) h2 h3) h8 (.inr (.inr ⟨h6, h5⟩))
      (fun l r h9 => by cases h5.symm.trans h9) fun l h9 => ?_
    cases h5.symm.trans h9
    exact ⟨_, h6, h7, h8⟩
  | share h1 h2 _ h4 h5 => exact uses_plain hw' hn hs h1 h2 h4 (fun l r h6 => absurd h6 ((h5 l).1 r)) fun l => (h5 l).2
  | start P he _ _ h4 h5 =>
    subst he
    exact uses_plain hw' hn hs calm nofun h4 (fun l r h6 => absurd h6 ((h5 l).1 r)) fun l => (h5 l).2
  | finish he _ _ _ h4 h5 =>
    subst he
    exact uses_plain hw' hn hs calm nofun h4 (fun l r h6 => absurd h6 ((h5 l).1 r)) fun l => (h5 l).2
  | join h1 h2 _ h4 _ h6 =>
    exact uses_plain hw' hn hs h1 h2 h4 (fun l r h7 => by cases h6.symm.trans h7) fun l h7 => by cases h6.symm.trans h7
  | gain he _ _ _ h4 h5 =>
    subst he
    exact uses_plain hw' hn hs calm nofun h4 (fun l r h6 => absurd h6 ((h5 l).1 r)) fun l => (h5 l).2
  | lose he _ _ _ _ _ h4 h5 =>
    subst he
    exact uses_plain hw' hn hs calm nofun h4 (fun l r h6 => absurd h6 ((h5 l).1 r)) fun l => (h5 l).2
  | crash he =>
    subst he
    have hop : tr.op img n = none := by rw [STrace.op, hn]
    refine ⟨fun y hy => ?_, fun k hk => ?_, fun u k p h1 => ?_, fun l r h1 => ?_, fun l h1 => ?_⟩
    · rw [STrace.touches, hn] at hy
      change y ∈ (tr.access img n).toList.map _ at hy
      rw [STrace.access, hn] at hy
      cases hy
    · rw [STrace.thread, hn] at hk
      cases hk
    · cases hn.symm.trans h1
    · cases hop.symm.trans h1
    · cases hop.symm.trans h1

end Gabbro.Core.S.Ledger
