module

public import Core.Trusted.Proofs.Platform.Locked
public import Core.Lang.M0a.Proofs.Image.Several.Book
public import Core.Trusted.Proofs.Platform.Order.Bare

/-
  The store buffers of a run of S and the steps that filled them: for each thread the list of the steps whose stores
  stand in its buffer, in order (`Held`). It goes on with every step of the machine but a crash whose system calls
  bring no stores of their own (`Held.step`), and the store that arrives is that of the first step in the list
  (`Held.arrives`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {a i j k m n r : Nat} {q : List Nat} {buf : List Pending}
  {s s' : SState} {t t' : Thread} {p : Pending} {e : SEv}

/-- The stores thread `k` has buffered. -/
def bufOf (s : SState) (k : Nat) : List Pending := (s.threads k).elim [] (·.buf)

theorem bufOf_some (h : s.threads k = some t) : bufOf s k = t.buf := by rw [bufOf, h]; rfl

/-- The step `m` is a store instruction of thread `k`, and puts `p` into its buffer. -/
def PutsAt (tr : STrace) (img : SImage) (k m : Nat) (p : Pending) : Prop :=
  ∃ s rip o r t, tr[m]? = some (s, .exec k rip) ∧ img.code rip = some (.store o r) ∧ s.threads k = some t ∧
    p = ⟨t.addr o, bytesOf (t.reg r)⟩

/-- The stores in the buffer `buf` of thread `k` before the step `n` are those of the steps `q`, in a start that begins
    at `a`. -/
structure Held (tr : STrace) (img : SImage) (a n k : Nat) (q : List Nat) (buf : List Pending) : Prop where
  count : tally (tr.puts img k) a n = tally (tr.brings img k) a n + buf.length
  len : q.length = buf.length
  puts : ∀ i m p, q[i]? = some m → buf[i]? = some p → a ≤ m ∧ m < n ∧ PutsAt tr img k m p ∧
    tally (tr.puts img k) a m = tally (tr.brings img k) a n + i

/-- The stores in the buffer of thread `j` after the step `n`, where `q` were before it. -/
def held (tr : STrace) (img : SImage) (n j : Nat) (q : List Nat) : List Nat :=
  match tr[n]? with
  | some (_, .exec k rip) => if k = j then (match img.code rip with
    | some (.store ..) => q ++ [n]
    | _ => q) else q
  | some (_, .drain k _) => if k = j then q.tail else q
  | some (_, .call k nn args r _) => if k = j ∧ img.io.drains nn args r = true then [] else q
  | _ => q

theorem Held.nil : Held tr img a a k [] [] := by
  have h : ∀ f, tally f a a = 0 := fun f => by rw [tally, Nat.sub_self]; rfl
  exact ⟨(h _).trans (h _).symm, rfl, fun _ _ _ h => by cases h⟩

theorem Held.quiet (h : Held tr img a n k q buf) (ha : a ≤ n) (h1 : tr.puts img k n = 0) (h2 : tr.brings img k n = 0) :
    Held tr img a (n + 1) k q buf := by
  refine ⟨?_, h.len, fun i m p h3 h4 => ?_⟩
  · rw [tally_succ _ ha, tally_succ _ ha, h1, h2]
    exact h.count
  · obtain ⟨b1, b2, b3, b4⟩ := h.puts i m p h3 h4
    refine ⟨b1, Nat.lt_succ_of_lt b2, b3, ?_⟩
    rw [tally_succ _ ha, h2]
    exact b4

theorem Held.put (h : Held tr img a n k q buf) (ha : a ≤ n) (h1 : tr.puts img k n = 1) (h2 : tr.brings img k n = 0)
    (h5 : PutsAt tr img k n p) : Held tr img a (n + 1) k (q ++ [n]) (buf ++ [p]) := by
  refine ⟨?_, ?_, fun i m p' h3 h4 => ?_⟩
  · rw [tally_succ _ ha, tally_succ _ ha, h1, h2, h.count, List.length_append]
    rfl
  · rw [List.length_append, List.length_append, h.len]
    rfl
  · rw [tally_succ _ ha, h2]
    rcases Nat.lt_trichotomy i q.length with hi | hi | hi
    · rw [List.getElem?_append_left hi] at h3
      rw [List.getElem?_append_left (h.len ▸ hi)] at h4
      obtain ⟨b1, b2, b3, b4⟩ := h.puts i m p' h3 h4
      exact ⟨b1, Nat.lt_succ_of_lt b2, b3, b4⟩
    · subst hi
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h3
      rw [h.len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h4
      cases h3
      cases h4
      exact ⟨ha, Nat.lt_succ_self _, h5, h.len ▸ h.count⟩
    · rw [List.getElem?_eq_none (by rw [List.length_append]; exact hi)] at h3
      cases h3

theorem Held.drain (h : Held tr img a n k q (p :: buf)) (ha : a ≤ n) (h1 : tr.puts img k n = 0)
    (h2 : tr.brings img k n = 1) :
    ∃ m, q = m :: q.tail ∧ Held tr img a (n + 1) k q.tail buf ∧ a ≤ m ∧ m < n ∧ PutsAt tr img k m p ∧
      tally (tr.puts img k) a m = tally (tr.brings img k) a n := by
  cases q with
  | nil => cases h.len
  | cons m q =>
    obtain ⟨b1, b2, b3, b4⟩ := h.puts 0 m p rfl rfl
    refine ⟨m, rfl, ⟨?_, Nat.succ.inj h.len, fun i m' p' h3 h4 => ?_⟩, b1, b2, b3, b4⟩
    · rw [tally_succ _ ha, tally_succ _ ha, h1, h2, h.count, List.length_cons]
      omega
    · obtain ⟨c1, c2, c3, c4⟩ := h.puts (i + 1) m' p' h3 h4
      refine ⟨c1, Nat.lt_succ_of_lt c2, c3, ?_⟩
      rw [tally_succ _ ha, h2, c4, Nat.add_assoc, Nat.add_comm 1]

theorem Held.clear (h : Held tr img a n k q buf) (ha : a ≤ n) (h1 : tr.puts img k n = 0)
    (h2 : tr.brings img k n = buf.length) : Held tr img a (n + 1) k [] [] := by
  refine ⟨?_, rfl, fun _ _ _ h3 => by cases h3⟩
  rw [tally_succ _ ha, tally_succ _ ha, h1, h2, h.count]
  rfl

/-- The steps this invariant follows: what the threads do, arrivals, and what changes neither a thread's buffer nor
    memory. Not among them: a crash, a trap, a forced end, a fault, and what an outside party does to memory. -/
def Calm : SEv → Prop
  | .exec .. | .drain .. | .wait _ | .intr _ | .miss _ | .flush .. | .evict _ | .spec .. | .sampled .. | .flushDone ..
  | .offer .. | .evictTorn .. | .flushTorn .. | .giveWin .. | .clockJump _ | .outsideRead .. | .glitch .. => True
  | .call _ _ _ _ ps => ps = []
  | _ => False

theorem exec_buf {hw : SHw} {start : Nat} {mem mem' : Bytes} {i : SInstr} (h : Exec hw start mem t i t' mem') :
    (∃ o r, i = .store o r ∧ t'.buf = t.buf ++ [⟨t.addr o, bytesOf (t.reg r)⟩] ∧ mem' = mem) ∨
      (∀ o r, i ≠ .store o r) ∧ t'.buf = t.buf := by
  cases h with
  | store o r => exact .inl ⟨o, r, rfl, rfl, rfl⟩
  | locked => exact .inr ⟨fun _ _ h => (by cases h), Thread.locked_buf⟩
  | _ => exact .inr ⟨fun _ _ h => (by cases h), rfl⟩

/-- The steps in the buffers go on with each calm step. -/
theorem Held.step (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') (hc : Calm e) (ha : a ≤ n) (h : Held tr img a n j q (bufOf s j)) :
    Held tr img a (n + 1) j (held tr img n j q) (bufOf s' j) := by
  have quiet : bufOf s' j = bufOf s j → tr.puts img j n = 0 → tr.brings img j n = 0 → held tr img n j q = q →
      Held tr img a (n + 1) j (held tr img n j q) (bufOf s' j) := fun h1 h2 h3 h4 => by
    rw [h1, h4]
    exact h.quiet ha h2 h3
  have same : (∀ k rip, e ≠ .exec k rip) → (∀ k p, e ≠ .drain k p) → (∀ k n args r ps, e ≠ .call k n args r ps) →
      (∀ k, e ≠ .trap k) → bufOf s' j = bufOf s j →
      Held tr img a (n + 1) j (held tr img n j q) (bufOf s' j) := fun h1 h2 h3 h4 h5 => by
    refine quiet h5 ?_ ?_ ?_
    · rw [STrace.puts, hn]
      cases e <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h3 _ _ _ _ _)
    · rw [STrace.brings, hn]
      cases e <;> first | rfl | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _ _ _ _) | exact absurd rfl (h4 _)
    · rw [held, hn]
      cases e <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _ _ _ _)
  have upd : ∀ {k : Nat} {u u' : Thread} {z : SState}, s.threads k = some u →
      z.threads = (fun x => if x = k then some u' else s.threads x) → u'.buf = u.buf → bufOf z j = bufOf s j := by
    intro k u u' z h1 h3 h2
    rw [bufOf, h3]
    by_cases hj : j = k
    · subst hj
      rw [bufOf_some h1, ← h2]
      show (if j = j then some u' else _ : Option Thread).elim [] _ = _
      rw [if_pos rfl]
      rfl
    · show (if j = k then some u' else _ : Option Thread).elim [] _ = _
      rw [if_neg hj]
      rfl
  cases hs with
  | @exec k t t' i m' h1 h2 h3 h4 h5 h6 =>
    have hb : tr.brings img j n = 0 := by rw [STrace.brings, hn]
    by_cases hj : k = j
    · subst hj
      have hbuf : ∀ {z : SState}, z.threads = (fun x => if x = k then some t' else s.threads x) → bufOf z k = t'.buf :=
        fun h => bufOf_some (by rw [h]; exact if_pos rfl)
      rcases exec_buf h6 with ⟨o, r, rfl, h7, _⟩ | ⟨h7, h8⟩
      · have hp : tr.puts img k n = 1 := by
          rw [STrace.puts, hn]
          show (if k = k then _ else _) = _
          rw [if_pos rfl, h4]
        have hq : held tr img n k q = q ++ [n] := by
          rw [held, hn]
          show (if k = k then _ else _) = _
          rw [if_pos rfl, h4]
        rw [hq, hbuf rfl, h7, ← bufOf_some h1]
        exact h.put ha hp hb ⟨s, t.rip, o, r, t, hn, h4, h1, rfl⟩
      · refine quiet ((hbuf rfl).trans (h8.trans (bufOf_some h1).symm)) ?_ hb ?_
        · rw [STrace.puts, hn]
          show (if k = k then _ else _) = _
          rw [if_pos rfl, h4]
          cases i <;> first | rfl | exact absurd rfl (h7 _ _)
        · rw [held, hn]
          show (if k = k then _ else _) = _
          rw [if_pos rfl, h4]
          cases i <;> first | rfl | exact absurd rfl (h7 _ _)
    · refine quiet ?_ ?_ hb ?_
      · show (if j = k then some t' else _ : Option Thread).elim [] _ = _
        rw [if_neg fun h => hj h.symm]
        rfl
      · rw [STrace.puts, hn]
        exact if_neg hj
      · rw [held, hn]
        exact if_neg hj
  | @drain k t p rest h1 h2 =>
    have hp : tr.puts img j n = 0 := by rw [STrace.puts, hn]
    by_cases hj : k = j
    · subst hj
      have hb : tr.brings img k n = 1 := by
        rw [STrace.brings, hn]
        exact if_pos rfl
      have hq : held tr img n k q = q.tail := by
        rw [held, hn]
        exact if_pos rfl
      rw [bufOf_some h1, h2] at h
      obtain ⟨_, _, h3, _⟩ := h.drain ha hp hb
      rw [hq]
      refine (bufOf_some (t := { t with buf := rest }) ?_ : _) ▸ h3
      exact if_pos rfl
    · refine quiet ?_ hp ?_ ?_
      · show (if j = k then some _ else _ : Option Thread).elim [] _ = _
        rw [if_neg fun h => hj h.symm]
        rfl
      · rw [STrace.brings, hn]
        exact if_neg hj
      · rw [held, hn]
        exact if_neg hj
  | @call k r t ps h1 h2 h3 h4 h5 =>
    cases (show ps = [] from hc)
    have hd : ((os.maps (t.reg .rax) t.args r).isSome || ((os.unmaps (t.reg .rax) t.args).isSome && r == 0)) =
        img.io.drains (t.reg .rax) t.args r := by rw [hmap, hun]; rfl
    have hp : tr.puts img j n = 0 := by
      rw [STrace.puts, hn]
      show (if k = j then 0 else 0) = 0
      exact ite_self 0
    by_cases hj : k = j
    · subst hj
      have hbuf : bufOf (callState os hw s k t r []) k =
          if img.io.drains (t.reg .rax) t.args r = true then [] else t.buf := by
        rw [bufOf, callState]
        show (if k = k then some _ else _ : Option Thread).elim [] _ = _
        rw [if_pos rfl]
        show (if _ = true then [] else t.buf ++ []) = _
        rw [hd, List.append_nil]
      by_cases hdr : img.io.drains (t.reg .rax) t.args r = true
      · have hb : tr.brings img k n = (bufOf s k).length := by
          rw [STrace.brings, hn]
          show (if k = k ∧ _ then (s.threads k).elim 0 (·.buf.length) + 0 else 0) = _
          rw [if_pos ⟨rfl, hdr⟩, bufOf_some h1, h1]
          rfl
        have hq : held tr img n k q = [] := by
          rw [held, hn]
          exact if_pos ⟨rfl, hdr⟩
        rw [hbuf, if_pos hdr, hq]
        exact h.clear ha hp hb
      · refine quiet ?_ hp ?_ ?_
        · rw [hbuf, if_neg hdr, bufOf_some h1]
        · rw [STrace.brings, hn]
          exact if_neg fun h => hdr h.2
        · rw [held, hn]
          exact if_neg fun h => hdr h.2
    · refine quiet ?_ hp ?_ ?_
      · have hj' : ¬ j = k := fun h => hj h.symm
        rw [bufOf, callState]
        show (if j = k then some _ else _ : Option Thread).elim [] _ = _
        rw [if_neg hj']
        cases h7 : os.spawn s.hist (t.reg .rax) t.args with
        | none => rfl
        | some x =>
          show (if _ then some _ else s.threads j : Option Thread).elim [] _ = _
          split
          · rename_i h8
            rw [bufOf, Option.isNone_iff_eq_none.mp h8.1]
            rfl
          · rfl
      · rw [STrace.brings, hn]
        exact if_neg fun h => hj h.1
      · rw [held, hn]
        exact if_neg fun h => hj h.1
  | wait h1 => exact same nofun nofun nofun nofun (upd h1 (by rfl) (by rfl))
  | intr h1 => exact same nofun nofun nofun nofun (upd h1 (by rfl) (by rfl))
  | miss h1 => exact same nofun nofun nofun nofun (upd h1 (by rfl) (by rfl))
  | flush h1 => exact same nofun nofun nofun nofun (upd h1 (by rfl) (by rfl))
  | glitch _ _ h1 => exact same nofun nofun nofun nofun (upd h1 (by rfl) (by rfl))
  | _ => first | exact hc.elim | exact same nofun nofun nofun nofun rfl

/-- The store that arrives is that of the first step in the list. -/
theorem Held.arrives (hn : tr[n]? = some (s, .drain k p)) (hs : SStep img.code os hw s (.drain k p) s') (ha : a ≤ n)
    (hb : a = 0 ∨ ∃ s, tr[a - 1]? = some (s, SEv.crash)) (hc : ¬ CrashBetween tr (a - 1) n)
    (h : Held tr img a n k q (bufOf s k)) :
    ∃ m, q = m :: q.tail ∧ PutsAt tr img k m p ∧ tr.DrainOf img m n := by
  cases hs with
  | drain h1 h2 =>
    rw [bufOf_some h1, h2] at h
    obtain ⟨m, a1, _, a2, a3, a4, a5⟩ := h.drain ha (by rw [STrace.puts, hn])
      (by rw [STrace.brings, hn]; exact if_pos rfl)
    refine ⟨m, a1, a4, ?_⟩
    obtain ⟨u, rip, o, r, v, b1, b2, b3, b4⟩ := a4
    refine ⟨k, rip, o, r, u, v, a, b1, b2, b3, a2, a3, hb.imp id fun ⟨c, hc⟩ => ⟨c, .inl hc⟩, ?_,
      .inl ⟨s, p, hn, b4, a5⟩⟩
    rintro ⟨c, u', c1, c2, c3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp c2 with c2 | rfl
    · exact hc ⟨c, u', c1, c2, c3⟩
    · cases hn.symm.trans c3

theorem starts_le (hw : tr.Cold) (han : a ≤ n) (ha : tr.StartOf a n) (hb : tr.StartOf i n) (hm : i ≤ m) (hn : m ≤ n)
    (h : tr[m]? = some (s, .exec k r)) : a ≤ m := by
  by_contra hc
  have hc := Nat.not_le.mp hc
  obtain ⟨u, h1⟩ : ∃ u, tr[a - 1]? = some (u, SEv.crash) := by
    rcases ha.1 with h1 | ⟨u, h1 | ⟨u', h1⟩⟩
    · omega
    · exact ⟨u, h1⟩
    · exact absurd h1 (hw _ _)
  by_cases h2 : i - 1 < a - 1
  · exact hb.2 ⟨a - 1, u, h2, Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le a 1) han), h1⟩
  · obtain rfl : m = 0 := by omega
    obtain rfl : a = 1 := by omega
    cases h.symm.trans h1

/-- One store arrives at a step: that of one instruction. -/
theorem drain_one (hw : tr.Cold) (hn : tr[n]? = some (s, .drain k p)) (h : tr.DrainOf img i n)
    (h' : tr.DrainOf img j n) :
    i = j := by
  obtain ⟨k₁, r₁, o₁, d₁, u₁, t₁, a, a1, a2, _, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨k₂, r₂, o₂, d₂, u₂, t₂, b, b1, b2, _, b3, b4, b5, b6, b7⟩ := h'
  rcases a7 with ⟨_, _, c1, _, c2⟩ | ⟨_, _, _, _, _, c1, _⟩
  rotate_left
  · cases hn.symm.trans c1
  rcases b7 with ⟨_, _, e1, _, e2⟩ | ⟨_, _, _, _, _, e1, _⟩
  rotate_left
  · cases hn.symm.trans e1
  cases hn.symm.trans c1
  cases hn.symm.trans e1
  have ha : tr.StartOf a n := ⟨a5, a6⟩
  have hb : tr.StartOf b n := ⟨b5, b6⟩
  have hbn := Nat.le_trans b3 (Nat.le_of_lt b4)
  have han := Nat.le_trans a3 (Nat.le_of_lt a4)
  have hj := starts_le hw han ha hb b3 (Nat.le_of_lt b4) b1
  have f1 : tally (tr.puts img k) a i = tally (tr.puts img k) a j := by
    refine c2.trans ?_
    refine (STrace.StartOf.same hw ha hb han hbn han hbn _ brings_crash).trans ?_
    exact e2.symm.trans (STrace.StartOf.same hw hb ha hbn han b3 hj _ puts_crash)
  have g1 : tr.puts img k i = 1 := by
    rw [STrace.puts, a1]
    show (if k = k then _ else _) = _
    rw [if_pos rfl, a2]
  have g2 : tr.puts img k j = 1 := by
    rw [STrace.puts, b1]
    show (if k = k then _ else _) = _
    rw [if_pos rfl, b2]
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have h2 := tally_mono (tr.puts img k) (Nat.le_succ_of_le a3) h1
    rw [tally_succ _ a3, g1] at h2
    omega
  · exact h1
  · have h2 := tally_mono (tr.puts img k) (Nat.le_succ_of_le hj) h1
    rw [tally_succ _ hj, g2] at h2
    omega

end Gabbro.Core.S.Ledger
