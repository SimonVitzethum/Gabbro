module

public import Core.Trusted.Platform.S.Trace

/-
  Happens-before on S without the order of arrivals (`BareHb`), and the counts by which a buffered store finds its
  arrival. `Conserved` shows that the order of arrivals orders no two steps but where one of them is an arrival.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Synchronisation on S without the clause on arrived stores: that clause left out, `STrace.Sync` word for word. -/
def STrace.BareSync (tr : STrace) (img : SImage) (i j : Nat) : Prop :=
  i < j ∧
  (tr.DrainOf img i j ∨
    (∃ s a b, tr.DrainOf img s i ∧ tr.access img s = some a ∧ a.atomic = true ∧ tr.access img j = some b ∧
      b.atomic = true ∧ (b.writes = false ∨ b.locked = true) ∧ b.addr = a.addr ∧ tr.ReadsMemory j b.thread b.addr ∧
      ∀ m o, i < m → m < j → o < 8 → ¬ tr.WritesMem img m (b.addr + o)) ∨
    (∃ a b, tr.access img i = some a ∧ a.locked = true ∧ tr.access img j = some b ∧ b.atomic = true ∧
      b.addr = a.addr ∧ (b.locked = true ∨ (b.writes = false ∧ tr.ReadsMemory j b.thread b.addr ∧
        ∀ m o, i < m → m < j → o < 8 → ¬ tr.WritesMem img m (b.addr + o)))) ∨
    (∃ k t th, tr.thread i = some k ∧ tr.threadAt (i + 1) k = some th ∧ th.buf = [] ∧ tr.starts i t ∧
      tr.thread j = some t ∧ ¬ CrashBetween tr i j) ∨
    (∃ t th th' c, tr.ends i t ∧ tr.threadAt i t = some th ∧ tr.threadAt (i + 1) t = some th' ∧ th'.buf = [] ∧
      img.decl.ctxOf th.entry = some c ∧
      tr.op img j = some (.join c) ∧ ¬ CrashBetween tr i j) ∨
    (∃ t kk u, tr.stopEnds j t kk u ∧ (tr.thread i = some t ∨
      (∃ s p, tr[i]? = some (s, SEv.drain t p)) ∨
      ∃ k th, tr.thread i = some k ∧ tr.threadAt (i + 1) k = some th ∧ th.buf = [] ∧ (tr.stops img i t ∨
        ∃ c base keep w, tr.op img i = some (.give c base keep w) ∧ tr.ctx img j t = some c)) ∧
      ¬ CrashBetween tr i j) ∨
    (∃ s, tr[j]? = some (s, SEv.crash) ∨ tr[j]? = some (s, SEv.crashWarm)) ∨
      (∃ s, tr[i]? = some (s, SEv.crash) ∨ tr[i]? = some (s, SEv.crashWarm)) ∨
      (∃ s k n args ps p s' k' n' args' r' ps' q, tr[i]? = some (s, SEv.call k n args 0 ps) ∧
        img.io.unmaps n args = some p ∧ tr[j]? = some (s', SEv.call k' n' args' r' ps') ∧
        img.io.maps n' args' r' = some q ∧ p.1 < q.1 + q.2 ∧ q.1 < p.1 + p.2 ∧ ¬ CrashBetween tr i j))

/-- Happens-before on S without the order of arrivals. -/
inductive BareHb (tr : STrace) (img : SImage) : Nat → Nat → Prop where
  | po {i j k : Nat} : i < j → tr.thread i = some k → tr.thread j = some k → ¬ CrashBetween tr i j →
      BareHb tr img i j
  | sync {i j : Nat} : tr.BareSync img i j → BareHb tr img i j
  | trans {i j k : Nat} : BareHb tr img i j → BareHb tr img j k → BareHb tr img i k

/-- The clause of `STrace.Sync` on arrived stores. -/
def STrace.Arrived (tr : STrace) (i j : Nat) : Prop :=
  ∃ s k p, tr[i]? = some (s, SEv.drain k p) ∧ ((∃ s' q, tr[j]? = some (s', SEv.drain k q)) ∨
    ∃ t, tr.thread j = some k ∧ tr.threadAt (j + 1) k = some t ∧ t.buf = [])

/-- The thread whose buffered store the step at `i` brings to memory. -/
def STrace.arrives (tr : STrace) (i : Nat) : Option Nat :=
  (tr[i]?).bind fun p => match p.2 with
    | .drain k _ => some k
    | _ => none

variable {tr : STrace} {img : SImage} {a b i j k m n x : Nat}

theorem sync_iff : tr.Sync img i j ↔ tr.BareSync img i j ∨ i < j ∧ tr.Arrived i j := by
  constructor
  · rintro ⟨h, h1 | h1 | h1 | h1 | h1⟩
    · exact .inl ⟨h, .inl h1⟩
    · exact .inl ⟨h, .inr (.inl h1)⟩
    · exact .inl ⟨h, .inr (.inr (.inl h1))⟩
    · exact .inr ⟨h, h1⟩
    · exact .inl ⟨h, .inr (.inr (.inr h1))⟩
  · rintro (⟨h, h1 | h1 | h1 | h1⟩ | ⟨h, h1⟩)
    · exact ⟨h, .inl h1⟩
    · exact ⟨h, .inr (.inl h1)⟩
    · exact ⟨h, .inr (.inr (.inl h1))⟩
    · exact ⟨h, .inr (.inr (.inr (.inr h1)))⟩
    · exact ⟨h, .inr (.inr (.inr (.inl h1)))⟩

/-- The order without the clause is part of the order with it. -/
theorem BareHb.full (h : BareHb tr img i j) : SHb tr img i j := by
  induction h with
  | po h1 h2 h3 h4 => exact .po h1 h2 h3 h4
  | sync h => exact .sync (sync_iff.mpr (.inl h))
  | trans _ _ h1 h2 => exact .trans h1 h2

theorem SHb.lt (h : SHb tr img i j) : i < j := by
  induction h with
  | po h _ _ _ => exact h
  | sync h => exact h.1
  | trans _ _ h1 h2 => exact Nat.lt_trans h1 h2

theorem BareHb.lt (h : BareHb tr img i j) : i < j := h.full.lt

theorem arrives_some (h : tr.arrives i = some k) : ∃ s p, tr[i]? = some (s, .drain k p) := by
  rw [STrace.arrives] at h
  obtain ⟨⟨s, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  cases e <;> cases h2
  exact ⟨_, _, h1⟩

theorem arrives_drain {s : SState} {p : Pending} (h : tr[i]? = some (s, .drain k p)) : tr.arrives i = some k := by
  rw [STrace.arrives, h]
  rfl

theorem thread_drain {s : SState} {p : Pending} (h : tr[i]? = some (s, .drain k p)) : tr.thread i = none := by
  rw [STrace.thread, h]
  rfl

theorem access_drain {s : SState} {p : Pending} (h : tr[i]? = some (s, .drain k p)) : tr.access img i = none := by
  rw [STrace.access, h]

theorem op_drain {s : SState} {p : Pending} (h : tr[i]? = some (s, .drain k p)) : tr.op img i = none := by
  rw [STrace.op, h]

/-- The sum of `f` over the steps `[a, n)`. -/
def tally (f : Nat → Nat) (a n : Nat) : Nat := ((List.range (n - a)).map fun i => f (a + i)).sum

theorem tally_succ (f : Nat → Nat) (h : a ≤ n) : tally f a (n + 1) = tally f a n + f n := by
  rw [tally, Nat.succ_sub h, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    Nat.add_sub_cancel' h]
  rfl

theorem tally_mono (f : Nat → Nat) (h : a ≤ m) (hn : m ≤ n) : tally f a m ≤ tally f a n := by
  induction hn with
  | refl => exact Nat.le_refl _
  | step hn ih => exact (tally_succ f (Nat.le_trans h hn)).symm ▸ Nat.le_trans ih (Nat.le_add_right _ _)

theorem tally_first (f : Nat → Nat) (h0 : f 0 = 0) (h : 1 ≤ n) : tally f 0 n = tally f 1 n := by
  induction h with
  | refl => rw [tally_succ f (Nat.le_refl 0), h0]; rfl
  | @step m h ih => rw [tally_succ f (Nat.zero_le m), tally_succ f h, ih]

/-- What the step at `i` puts into the buffer of `k`. -/
def STrace.puts (tr : STrace) (img : SImage) (k i : Nat) : Nat := match tr[i]? with
  | some (_, .exec k' rip) => if k' = k then (match img.code rip with
    | some (.store ..) => 1
    | _ => 0) else 0
  | some (_, .call k' _ _ _ ps) => if k' = k then (wordPendings ps).length else 0
  | _ => 0

/-- What the step at `i` brings to memory from the buffer of `k`. -/
def STrace.brings (tr : STrace) (img : SImage) (k i : Nat) : Nat := match tr[i]? with
  | some (_, .drain k' _) => if k' = k then 1 else 0
  | some (s, .call k' nn args r ps) =>
    (if k' = k ∧ img.io.drains nn args r = true then
      (s.threads k).elim 0 (·.buf.length) + (wordPendings ps).length else 0)
  | some (s, .trap k') => if k' = k then (s.threads k).elim 0 (·.buf.length) else 0
  | _ => 0

theorem storesIn_tally : tr.storesIn img k a n = tally (tr.puts img k) a n := rfl

theorem drainsIn_tally : tr.drainsIn img k a n = tally (tr.brings img k) a n := rfl

/-- The start `a` holds every step up to `x`: the run begins at `a`, or a restart lies before it, and no crash since. -/
def STrace.StartOf (tr : STrace) (a x : Nat) : Prop :=
  (a = 0 ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crash) ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crashWarm)) ∧
    ¬ CrashBetween tr (a - 1) (x + 1)

/-- Hardware with row 30 has no warm restart. -/
def STrace.Cold (tr : STrace) : Prop := ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.crashWarm)

theorem STrace.StartOf.first (hw : tr.Cold) (ha : tr.StartOf a x) (hb : tr.StartOf b x) (hx : b ≤ x) (h : a < b) :
    a = 0 ∧ b = 1 ∧ ∃ s, tr[0]? = some (s, SEv.crash) := by
  obtain ⟨s, h1⟩ : ∃ s, tr[b - 1]? = some (s, SEv.crash) := by
    rcases hb.1 with h1 | ⟨s, h1 | ⟨s', h1⟩⟩
    · omega
    · exact ⟨s, h1⟩
    · exact absurd h1 (hw _ _)
  have h2 : ¬ a - 1 < b - 1 := fun h2 => ha.2 ⟨b - 1, s, h2, by omega, h1⟩
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 1 := by omega
  exact ⟨rfl, rfl, s, h1⟩

/-- Two starts that hold a step count the same up to there. -/
theorem STrace.StartOf.same (hw : tr.Cold) (ha : tr.StartOf a x) (hb : tr.StartOf b x) (hax : a ≤ x) (hbx : b ≤ x)
    (h1 : a ≤ n) (h2 : b ≤ n) (f : Nat → Nat) (hf : ∀ i s, tr[i]? = some (s, SEv.crash) → f i = 0) :
    tally f a n = tally f b n := by
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · obtain ⟨rfl, rfl, s, h3⟩ := ha.first hw hb hbx h
    exact tally_first f (hf 0 s h3) h2
  · rfl
  · obtain ⟨rfl, rfl, s, h3⟩ := hb.first hw ha hax h
    exact (tally_first f (hf 0 s h3) h1).symm

theorem puts_crash (i : Nat) (s : SState) (h : tr[i]? = some (s, SEv.crash)) : tr.puts img k i = 0 := by
  rw [STrace.puts, h]

theorem brings_crash (i : Nat) (s : SState) (h : tr[i]? = some (s, SEv.crash)) : tr.brings img k i = 0 := by
  rw [STrace.brings, h]

end Gabbro.Core.S
