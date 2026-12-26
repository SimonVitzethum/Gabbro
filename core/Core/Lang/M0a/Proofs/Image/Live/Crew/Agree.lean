module

public import Core.Lang.M0a.Proofs.Image.Several.Crew.Legs

/-
  What a run says of its first steps does not hang on what comes later: two traces with the same first steps order them
  the same way (`Agree.hb`), a thread stands the same way in each queue (`Agree.stands`), and a step is the same step of
  the books (`Agree.act`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- The traces have the same steps before `N`, and the same state there. -/
def Agree (tr tr' : STrace) (N : Nat) : Prop :=
  (∀ i < N, tr'[i]? = tr[i]?) ∧ ∀ k, tr'.threadAt N k = tr.threadAt N k

variable {tr tr' : STrace} {img : SImage} {os : Os} {W : Sites} {B B' : Book} {N a b i j k l m n w : Nat}
  {s s' : SState} {e : SEv} {g : Ring} {st : Stand}

theorem Agree.symm (h : Agree tr tr' N) : Agree tr' tr N := ⟨fun i hi => (h.1 i hi).symm, fun k => (h.2 k).symm⟩

theorem Agree.thread (h : Agree tr tr' N) (hi : i < N) : tr'.thread i = tr.thread i := by
  rw [STrace.thread, STrace.thread, h.1 i hi]

theorem Agree.threadAt (h : Agree tr tr' N) (hi : i ≤ N) : tr'.threadAt i k = tr.threadAt i k := by
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · rw [STrace.threadAt, STrace.threadAt, h.1 i hi]
  · exact h.2 k

theorem Agree.ctx (h : Agree tr tr' N) (hi : i ≤ N) : tr'.ctx img i k = tr.ctx img i k := by
  rw [STrace.ctx, STrace.ctx, h.threadAt hi]

theorem Agree.op (h : Agree tr tr' N) (hi : i < N) : tr'.op img i = tr.op img i := by
  rw [STrace.op, STrace.op, h.1 i hi]

theorem Agree.access (h : Agree tr tr' N) (hi : i < N) : tr'.access img i = tr.access img i := by
  rw [STrace.access, STrace.access, h.1 i hi]

theorem Agree.failed (h : Agree tr tr' N) (hi : i < N) : tr'.failed img i = tr.failed img i := by
  rw [STrace.failed, STrace.failed, h.1 i hi]

theorem Agree.locks (h : Agree tr tr' N) (hi : i < N) : LocksAt tr' img i k w ↔ LocksAt tr img i k w := by
  rw [LocksAt, LocksAt, h.access hi]

theorem Agree.crash (h : Agree tr tr' N) (hb : b ≤ N) (h1 : CrashBetween tr a b) : CrashBetween tr' a b :=
  let ⟨c, s, h2, h3, h4⟩ := h1
  ⟨c, s, h2, h3, (h.1 c (Nat.lt_of_lt_of_le h3 hb)).trans h4⟩

theorem Agree.no_crash (h : Agree tr tr' N) (hb : b ≤ N) (h1 : ¬ CrashBetween tr a b) : ¬ CrashBetween tr' a b :=
  fun h2 => h1 (h.symm.crash hb h2)

theorem index_lt (h : i ∈ List.range (n - a)) (hn : n ≤ N) : a + i < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' (List.mem_range.mp h)) hn

theorem Agree.storesIn (h : Agree tr tr' N) (hn : n ≤ N) : tr'.storesIn img k a n = tr.storesIn img k a n :=
  congrArg List.sum (List.map_congr_left fun i hi => by rw [h.1 _ (index_lt hi hn)])

theorem Agree.drainsIn (h : Agree tr tr' N) (hn : n ≤ N) : tr'.drainsIn img k a n = tr.drainsIn img k a n :=
  congrArg List.sum (List.map_congr_left fun i hi => by rw [h.1 _ (index_lt hi hn)])

theorem Agree.drainOf (h : Agree tr tr' N) (hd : n < N) (h0 : tr.DrainOf img m n) : tr'.DrainOf img m n := by
  obtain ⟨k, rip, o, r, u, t, a, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0
  have hm : m < N := Nat.lt_trans h5 hd
  have ha : a - 1 < N := Nat.lt_of_le_of_lt ((Nat.sub_le a 1).trans h4) hm
  rw [← h.1 m hm] at h1
  rw [← h.1 _ ha] at h6
  rw [← h.1 n hd, ← h.storesIn (Nat.le_of_lt hm), ← h.drainsIn (Nat.le_of_lt hd)] at h8
  exact ⟨k, rip, o, r, u, t, a, h1, h2, h3, h4, h5, h6, h.no_crash hd h7, h8⟩

theorem Agree.writes (h : Agree tr tr' N) (hn : n < N) (h0 : tr.WritesMem img n a) : tr'.WritesMem img n a := by
  rw [STrace.WritesMem] at h0 ⊢
  rwa [h.1 n hn, h.access hn]

theorem Agree.unwritten (h : Agree tr tr' N) (hn : j < N)
    (h0 : ∀ m o, i < m → m < j → o < 8 → ¬ tr.WritesMem img m (a + o)) :
    ∀ m o, i < m → m < j → o < 8 → ¬ tr'.WritesMem img m (a + o) := fun m o h1 h2 h3 h4 =>
  h0 m o h1 h2 h3 (h.symm.writes (Nat.lt_trans h2 hn) h4)

theorem Agree.reads (h : Agree tr tr' N) (hn : j ≤ N) (h0 : tr.ReadsMemory j k a) : tr'.ReadsMemory j k a := by
  rw [STrace.ReadsMemory] at h0 ⊢
  rwa [h.threadAt hn]

theorem Agree.starts (h : Agree tr tr' N) (hn : i + 1 ≤ N) (h0 : tr.starts i k) : tr'.starts i k := by
  have h1 : ((tr'[i + 1]?).bind fun p => p.1.threads k) = (tr[i + 1]?).bind fun p => p.1.threads k := h.threadAt hn
  rw [STrace.starts] at h0 ⊢
  rwa [h.1 i hn, h1]

theorem Agree.ends (h : Agree tr tr' N) (hn : i + 1 ≤ N) (h0 : tr.ends i k) : tr'.ends i k := by
  have h1 : ((tr'[i + 1]?).bind fun p => p.1.threads k) = (tr[i + 1]?).bind fun p => p.1.threads k := h.threadAt hn
  rw [STrace.ends] at h0 ⊢
  rwa [h.1 i hn, h1]

theorem Agree.stops (h : Agree tr tr' N) (hn : i < N) (h0 : tr.stops img i k) : tr'.stops img i k := by
  rw [STrace.stops] at h0 ⊢
  rwa [h.1 i hn]

theorem Agree.stopEnds {u : Thread} (h : Agree tr tr' N) (hn : i < N) (h0 : tr.stopEnds i j k u) :
    tr'.stopEnds i j k u := by
  rw [STrace.stopEnds] at h0 ⊢
  rwa [h.1 i hn]

theorem Agree.sync (h : Agree tr tr' N) (hj : j + 1 ≤ N) (h0 : tr.Sync img i j) : tr'.Sync img i j := by
  obtain ⟨hij, h0⟩ := h0
  have j0 : j < N := hj
  have jc : j ≤ N := Nat.le_of_lt hj
  have i1 : i + 1 ≤ N := Nat.le_trans hij jc
  have i0 : i < N := i1
  refine ⟨hij, ?_⟩
  rcases h0 with h0 | ⟨s, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨a, b, h1, h2, h3, h4, h5, h6⟩ | ⟨s, k, p, h1, h2⟩ |
    ⟨k, t, th, h1, h2, h3, h4, h5, h6⟩ | ⟨t, th, th', c, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨t, kk, u, h1, h2, h3⟩ | h0 | h0 |
    ⟨s, k, n, args, ps, p, s', k', n', args', r', ps', q, h1, h2, h3, h4, h5, h6, h7⟩
  · exact .inl (h.drainOf j0 h0)
  · have hs : s < N := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h10, _⟩ := h1
      exact Nat.lt_trans h10 i0
    exact .inr (.inl ⟨s, a, b, h.drainOf i0 h1, (h.access hs).trans h2, h3, (h.access j0).trans h4, h5, h6, h7,
      h.reads jc h8, h.unwritten j0 h9⟩)
  · exact .inr (.inr (.inl ⟨a, b, (h.access i0).trans h1, h2, (h.access j0).trans h3, h4, h5,
      h6.imp id fun ⟨h7, h8, h9⟩ => ⟨h7, h.reads jc h8, h.unwritten j0 h9⟩⟩))
  · refine .inr (.inr (.inr (.inl ⟨s, k, p, (h.1 i i0).trans h1, ?_⟩)))
    rwa [h.1 j j0, h.thread j0, h.threadAt hj]
  · exact .inr (.inr (.inr (.inr (.inl ⟨k, t, th, (h.thread i0).trans h1, (h.threadAt i1).trans h2, h3,
      h.starts i1 h4, (h.thread j0).trans h5, h.no_crash jc h6⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨t, th, th', c, h.ends i1 h1, (h.threadAt (Nat.le_of_lt i0)).trans h2,
      (h.threadAt i1).trans h3, h4, h5, (h.op j0).trans h6, h.no_crash jc h7⟩)))))
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, kk, u, h.stopEnds j0 h1, ?_, h.no_crash jc h3⟩))))))
    rw [h.1 i i0, h.thread i0]
    refine h2.imp id (Or.imp id fun ⟨k, th, h4, h5, h6, h7⟩ => ⟨k, th, h4, (h.threadAt i1).trans h5, h6, ?_⟩)
    refine h7.imp (h.stops i0) fun ⟨c, base, keep, w, h8, h9⟩ => ⟨c, base, keep, w, (h.op i0).trans h8,
      (h.ctx jc).trans h9⟩
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    rwa [h.1 j j0]
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))
    rwa [h.1 i i0]
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨s, k, n, args, ps, p, s', k', n', args', r', ps', q,
      (h.1 i i0).trans h1, h2, (h.1 j j0).trans h3, h4, h5, h6, h.no_crash jc h7⟩))))))))

/-- **The order of the first steps hangs on nothing later.** -/
theorem Agree.hb (h : Agree tr tr' N) (h0 : SHb tr img i j) : j + 1 ≤ N → SHb tr' img i j := by
  induction h0 with
  | po h1 h2 h3 h4 =>
    intro hj
    exact .po h1 ((h.thread (Nat.lt_trans h1 hj)).trans h2) ((h.thread hj).trans h3) (h.no_crash (Nat.le_of_lt hj) h4)
  | sync h1 => exact fun hj => .sync (h.sync hj h1)
  | trans _ h2 ih1 ih2 =>
    exact fun hk => .trans (ih1 (Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt (SHb.lt h2))) hk)) (ih2 hk)

theorem Agree.touches (h : Agree tr tr' N) (hi : i < N) : tr'.touches img i = tr.touches img i := by
  have h1 : (∃ m a, tr'.DrainOf img m i ∧ tr'.access img m = some a ∧ a.atomic = true) ↔
      ∃ m a, tr.DrainOf img m i ∧ tr.access img m = some a ∧ a.atomic = true := by
    refine exists_congr fun m => exists_congr fun a => ?_
    have h2 : tr'.DrainOf img m i ↔ tr.DrainOf img m i := ⟨h.symm.drainOf hi, h.drainOf hi⟩
    refine ⟨fun ⟨h3, h4, h5⟩ => ?_, fun ⟨h3, h4, h5⟩ => ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h6, _⟩ := id h3
      exact ⟨h2.mp h3, (h.access (Nat.lt_trans h6 hi)).symm.trans h4, h5⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h6, _⟩ := id h3
      exact ⟨h2.mpr h3, (h.access (Nat.lt_trans h6 hi)).trans h4, h5⟩
  rw [STrace.touches, STrace.touches, h.1 i hi, h.access hi, h.failed hi]
  split
  · rfl
  · rename_i s k p _
    exact congrArg (fun c => [(⟨k, false, p.addr, p.bytes.length, true, c⟩ : STouch)])
      ((@decide_eq_decide _ _ (Classical.propDecidable _) (Classical.propDecidable _)).mpr h1)
  · rfl
  · rfl
  · rfl

theorem Agree.hits (h : Agree tr tr' N) (hi : i < N) : Hits tr' img i b ↔ Hits tr img i b := by
  rw [Hits, Hits, h.touches hi]

theorem Agree.stands (h : Agree tr tr' N) (hn : n ≤ N) (h0 : Stands tr img n w g k st) : Stands tr' img n w g k st := by
  cases st with
  | turn =>
    obtain ⟨h1, h2, j, h3, h4, h5⟩ := h0
    exact ⟨h1, h2, j, h3, (h.locks (Nat.lt_of_lt_of_le h3 hn)).mpr h4, h5⟩
  | _ => exact h0

theorem Agree.pend (h : Agree tr tr' N) (hn : n < N) : pendAfter tr' img n B = pendAfter tr img n B := by
  funext j
  rw [pendAfter, pendAfter, held, held, h.1 n hn]

theorem Agree.plain (h : Agree tr tr' N) (hn : n < N) (h0 : Plain tr img B n) : Plain tr' img B n := by
  rw [Plain, h.touches hn]
  exact h0

theorem Agree.free (h : Agree tr tr' N) (hn : n < N) (h0 : NoLock tr img n) : NoLock tr' img n := by
  rw [NoLock, h.op hn]
  exact h0

/-- **A step of the books of one trace is one of the other.** -/
theorem Agree.act (h : Agree tr tr' N) (hn : n + 1 ≤ N) (hq : ∀ j, ∀ x ∈ B.pend j, x < n)
    (h0 : Act tr img os W n B s e s' B') :
    Act tr' img os W n B s e s' B' := by
  have n0 : n < N := hn
  have hp := h.pend (img := img) (B := B) n0
  cases h0 with
  | run h1 h2 h3 h4 h5 =>
    rw [← hp]
    exact .run h1 h2 h3 (h.plain n0 h4) (h.free n0 h5)
  | drain h1 =>
    rw [← hp]
    exact .drain h1
  | look h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    rw [← hp]
    exact .look h1 h2 h3 h4 h5 h6 h7 ((h.op n0).trans h8) h9
  | enter h1 h2 h3 h4 h5 h6 h7 h8 =>
    rw [← hp]
    exact .enter h1 h2 h3 h4 h5 h6 h7 ((h.op n0).trans h8)
  | take h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rw [← hp]
    obtain ⟨j, c1, c2, c3⟩ := h9
    exact .take h1 h2 h3 (h.plain n0 h4) ((h.thread n0).trans h5) ((h.op n0).trans h6) h7 h8
      ⟨j, c1, (h.locks (Nat.lt_trans c1 n0)).mpr c2, c3⟩ h10
  | leave h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    rw [← hp]
    exact .leave h1 h2 h3 h4 h5 ((h.op n0).trans h6) h7 h8 h9
  | start P h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    rw [← hp]
    exact .start P h1 h2 h3 (h.plain n0 h4) (h.free n0 h5) h6 h7 h8 h9
  | finish h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    rw [← hp]
    exact .finish h1 h2 h3 h4 (h.plain n0 h5) (h.free n0 h6) h7 h8 h9
  | join h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    rw [← hp]
    exact .join h1 h2 h3 (h.plain n0 h4) ((h.thread n0).trans h5) ((h.op n0).trans h6) h7 h8 h9
  | gain h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    rw [← hp]
    refine .gain h1 h2 h3 h4 (h.plain n0 h5) (h.free n0 h6) (fun b hb => ⟨fun i hi hh => ?_, fun j x hx hh => ?_⟩) h8 h9
    · exact ((h7 b hb).1 i hi ((h.hits (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) n0)).mp hh)).imp id fun h10 => h.hb h10 hn
    · rw [hp] at hx
      have hxn : x < N := (held_sub hx).elim (fun h10 => Nat.lt_trans (hq j x h10) n0) fun h10 => h10.1 ▸ n0
      exact (h7 b hb).2 j x hx ((h.hits hxn).mp hh)
  | crash h1 h2 h3 h4 => exact .crash h1 h2 h3 h4
  | lose h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rw [← hp]
    exact .lose h1 h2 h3 h4 h5 h6 (h.plain n0 h7) (h.free n0 h8) h9 h10

end Gabbro.Core.S.Ledger
