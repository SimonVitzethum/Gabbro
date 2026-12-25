module

public import Core.Trusted.Proofs.Platform.S.Whole.Buffered
public import Core.Trusted.Proofs.Platform.Order.Conserved

/-
  The store buffer of a thread as a queue on S: what a step takes from its front and puts at its end
  (`SStep.queue`), and what the counts of `STrace.DrainOf` say about a store that still stands in it (`SRun.standing`).
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {tr : STrace}

/-- What stands in the store buffer of thread `k`. -/
def SState.held (s : SState) (k : Nat) : List Pending := (s.threads k).elim [] Thread.buf

theorem held_some {s : SState} {k : Nat} {t : Thread} (h : s.threads k = some t) : s.held k = t.buf := by
  rw [SState.held, h]; rfl

/-- A step that changes one thread and leaves its buffer leaves every buffer. -/
theorem held_same {s : SState} {k₀ : Nat} {t t' : Thread} (h1 : s.threads k₀ = some t) (h2 : t'.buf = t.buf)
    (k : Nat) : (if k = k₀ then some t' else s.threads k).elim [] Thread.buf = s.held k := by
  by_cases h : k = k₀
  · subst h
    rw [if_pos rfl, held_some h1]
    exact h2
  · rw [if_neg h]; rfl

/-- What a step does to the buffer of thread `k`: it takes stores from the front and puts stores at the end, as the
    counts of the trace say, or it leaves it empty. -/
def Queues (tr : STrace) (img : SImage) (u v : SState) (e : SEv) (k n : Nat) : Prop :=
  (∃ old rest new, u.held k = old ++ rest ∧ v.held k = rest ++ new ∧ tr.brings img k n = old.length ∧
    tr.puts img k n = new.length ∧ ∀ p ∈ new, Born img u e k p) ∨
  v.held k = [] ∧ tr.brings img k n ≤ tr.puts img k n + (u.held k).length

theorem Queues.idle {u v : SState} {e : SEv} {k n : Nat} (h : v.held k = u.held k) (h1 : tr.brings img k n = 0)
    (h2 : tr.puts img k n = 0) : Queues tr img u v e k n :=
  .inl ⟨[], u.held k, [], rfl, by rw [h, List.append_nil], h1, h2, fun _ h => by cases h⟩

theorem Queues.none {u v : SState} {e : SEv} {k n : Nat} (h : v.held k = []) (h1 : tr.brings img k n = 0) :
    Queues tr img u v e k n :=
  .inr ⟨h, h1 ▸ Nat.zero_le _⟩

/-- A call that starts a thread starts it with an empty buffer, and leaves every other thread but its own. -/
theorem call_others {s : SState} {k₀ k r : Nat} {t : Thread} {ps : List Pending} (h : k ≠ k₀) :
    (callState os hw s k₀ t r ps).threads k = s.threads k ∨
      s.threads k = none ∧ (callState os hw s k₀ t r ps).held k = [] := by
  have h1 : (callState os hw s k₀ t r ps).threads k = (match os.spawn s.hist (t.reg .rax) t.args with
      | some (entry, sp) => if (s.threads k).isNone ∧ (∀ j', j' < k → (s.threads j').isSome) then
          some ⟨entry, fun q => if q = .rsp then word sp else word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags q),
            os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, (entry, t.args.getD 2 0), false⟩
        else s.threads k
      | none => s.threads k) := if_neg h
  rw [SState.held, h1]
  split
  · split
    · rename_i h2
      exact .inr ⟨Option.isNone_iff_eq_none.mp h2.1, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- What a call leaves in the buffer of its own thread. -/
theorem call_own {s : SState} {k r : Nat} {t : Thread} {ps : List Pending} :
    (callState os hw s k t r ps).held k = if os.drains (t.reg .rax) t.args r = true then [] else
      t.buf ++ wordPendings ps := by
  show (if k = k then some _ else _).elim [] Thread.buf = _
  rw [if_pos rfl]; rfl

/-- **The buffer is a queue.** -/
theorem SStep.queue {u v : SState} {e : SEv} (h : SStep img.code os hw u e v) (hr : e ≠ .restore)
    (ht : ∀ k, e ≠ .trap k) (hd : ∀ n args r, os.drains n args r = img.io.drains n args r) {n : Nat}
    (hn : tr[n]? = some (u, e)) (k : Nat) : Queues tr img u v e k n := by
  have nob : (∀ p, e ≠ .drain k p) → (∀ n args r ps, e ≠ .call k n args r ps) → tr.brings img k n = 0 :=
    fun h1 h2 => by
      unfold STrace.brings
      rw [hn]
      cases e with
      | drain k' p => exact if_neg fun (h : k' = k) => h1 p (by rw [h])
      | call k' n args r ps => exact if_neg fun (h : k' = k ∧ _) => h2 n args r ps (by rw [h.1])
      | trap k' => exact (ht k' rfl).elim
      | _ => rfl
  cases h with
  | @exec k₀ t t' i m' h1 _ _ h2 _ h3 _ _ _ _ =>
      have b := nob nofun nofun
      by_cases hk : k = k₀
      · subst hk
        have p1 : tr.puts img k n = (match img.code t.rip with
            | some (.store ..) => 1
            | _ => 0) := by unfold STrace.puts; rw [hn]; exact if_pos rfl
        rw [h2] at p1
        cases h3 with
        | store o r =>
            refine .inl ⟨[], t.buf, [⟨t.addr o, bytesOf (t.reg r)⟩], held_some h1, ?_, b, p1, fun p hp => ?_⟩
            · show (if k = k then some _ else _).elim [] Thread.buf = _
              rw [if_pos rfl]; rfl
            · exact .inl ⟨t, o, r, rfl, h1, h2, List.mem_singleton.mp hp⟩
        | locked => exact .idle (by refine held_same h1 ?_ k; exact Thread.locked_buf) b p1
        | _ => exact .idle (by refine held_same h1 ?_ k; rfl) b p1
      · refine .idle ?_ b ?_
        · show (if k = k₀ then some t' else u.threads k).elim [] Thread.buf = _
          rw [if_neg hk]; rfl
        · unfold STrace.puts; rw [hn]; exact if_neg fun h => hk h.symm
  | @drain k₀ t q rest h1 h2 =>
      have p1 : tr.puts img k n = 0 := by unfold STrace.puts; rw [hn]
      by_cases hk : k = k₀
      · subst hk
        refine .inl ⟨[q], rest, [], (held_some h1).trans h2, ?_, ?_, p1, fun p hp => by cases hp⟩
        · show (if k = k then some _ else _).elim [] Thread.buf = _
          rw [if_pos rfl, List.append_nil]; rfl
        · unfold STrace.brings; rw [hn]; exact if_pos rfl
      · refine .idle ?_ (nob (fun p h => hk ?_) nofun) p1
        · show (if k = k₀ then _ else u.threads k).elim [] Thread.buf = _
          rw [if_neg hk]; rfl
        · cases h; rfl
  | @call k₀ r t ps h1 =>
      by_cases hk : k = k₀
      · subst hk
        have p1 : tr.puts img k n = (wordPendings ps).length := by unfold STrace.puts; rw [hn]; exact if_pos rfl
        have b : tr.brings img k n = if k = k ∧ img.io.drains (t.reg .rax) t.args r = true then
            (u.threads k).elim 0 (·.buf.length) + (wordPendings ps).length else 0 := by
          unfold STrace.brings; rw [hn]
        by_cases d : img.io.drains (t.reg .rax) t.args r = true
        · refine .inr ⟨by rw [call_own, hd, if_pos d], ?_⟩
          rw [b, if_pos ⟨rfl, d⟩, p1, held_some h1, h1]
          exact Nat.le_of_eq (Nat.add_comm _ _)
        · refine .inl ⟨[], t.buf, wordPendings ps, held_some h1, by rw [call_own, hd, if_neg d], ?_, p1, fun p hp =>
            .inr ⟨_, _, _, _, rfl, hp⟩⟩
          rw [b, if_neg fun h => d h.2]; rfl
      · have b := nob nofun fun _ _ _ _ h => by cases h; exact hk rfl
        have p1 : tr.puts img k n = 0 := by unfold STrace.puts; rw [hn]; exact if_neg fun h => hk h.symm
        rcases call_others (os := os) (hw := hw) (s := u) (t := t) (r := r) (ps := ps) hk with h2 | ⟨h2, h3⟩
        · exact .idle (by rw [SState.held, h2]; rfl) b p1
        · exact .none h3 b
  | crash =>
      refine .none ?_ (nob nofun nofun)
      show (if k = 0 then some _ else none).elim [] Thread.buf = _
      split <;> rfl
  | crashWarm =>
      refine .none ?_ (nob nofun nofun)
      show (if k = 0 then some _ else none).elim [] Thread.buf = _
      split <;> rfl
  | @resetDev k₀ t _ h1 =>
      have p1 : tr.puts img k n = 0 := by unfold STrace.puts; rw [hn]
      by_cases hk : k = k₀
      · subst hk
        refine .none ?_ (nob nofun nofun)
        show (if k = k then some _ else _).elim [] Thread.buf = _
        rw [if_pos rfl]; rfl
      · refine .idle ?_ (nob nofun nofun) p1
        show (if k = k₀ then _ else u.threads k).elim [] Thread.buf = _
        rw [if_neg hk]; rfl
  | flush h1 => exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | glitch _ _ h1 => exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | glitchPc _ _ _ h1 =>
    exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | wait h1 => exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | stopNow h1 => exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | undSet _ _ h1 => exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | undRip _ h1 => exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | undFlagsSet _ _ h1 =>
    exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | intr h1 => exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | miss h1 => exact .idle (by refine held_same h1 ?_ k; rfl) (nob nofun nofun) (by unfold STrace.puts; rw [hn])
  | trap => exact (ht _ rfl).elim
  | splitTrap => exact (ht _ rfl).elim
  | udTrap => exact (ht _ rfl).elim
  | memTrap => exact (ht _ rfl).elim
  | restore => exact (hr rfl).elim
  | _ => exact .idle rfl (nob nofun nofun) (by unfold STrace.puts; rw [hn])

/-- A restart empties every buffer. -/
theorem SStep.restarted {u v : SState} {e : SEv} (h : SStep img.code os hw u e v) (he : e = .crash ∨ e = .crashWarm)
    (k : Nat) : v.held k = [] := by
  rcases he with rfl | rfl <;> cases h <;> (show (if k = 0 then some _ else none).elim [] Thread.buf = _) <;>
    split <;> rfl

/-- A start begins at `a`, and no crash lies between its beginning and `n`. -/
def STrace.Since (tr : STrace) (a n : Nat) : Prop :=
  (a = 0 ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crash) ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crashWarm)) ∧
    ¬ CrashBetween tr (a - 1) n

theorem STrace.Since.less {a m n : Nat} (h : tr.Since a n) (hm : m ≤ n) : tr.Since a m :=
  ⟨h.1, fun ⟨c, s, h1, h2, h3⟩ => h.2 ⟨c, s, h1, Nat.lt_of_lt_of_le h2 hm, h3⟩⟩

/-- The steps of a run whose hardware does nothing a guarantee excludes: no restored snapshot and no trap; and a host
    that drains the buffer at the calls the image says. -/
structure Drained (tr : STrace) (img : SImage) (os : Os) : Prop where
  restore : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore)
  trap : ∀ (i : Nat) (s : SState) (k : Nat), tr[i]? ≠ some (s, SEv.trap k)
  drains : ∀ n args r, os.drains n args r = img.io.drains n args r

theorem start_held (k : Nat) : (SState.start os).held k = [] := by
  show (if k = 0 then some (Thread.start os.startRegs os.startFlags) else none).elim [] Thread.buf = _
  split <;> rfl

/-- The step before a place of a run. -/
theorem SRun.before {t : SState} (hr : SRun img os hw (SState.start os) tr t) {n : Nat} {s : SState} {e : SEv}
    (h : tr[n + 1]? = some (s, e)) : ∃ u e', tr[n]? = some (u, e') ∧ SStep img.code os hw u e' s := by
  have h3 : n < tr.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨⟨u, e'⟩, h4⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem h3⟩
  obtain ⟨v, h5, h6⟩ := hr.at_ h4
  cases h6 _ _ h
  exact ⟨u, e', h4, h5⟩

/-- What arrived and what still stands in the buffer was stored. -/
theorem SRun.counted {t : SState} (hr : SRun img os hw (SState.start os) tr t) (ho : Drained tr img os) (k : Nat) :
    ∀ (n : Nat) {s : SState} {e : SEv}, tr[n]? = some (s, e) → ∀ a, a ≤ n → tr.Since a n →
      tr.drainsIn img k a n + (s.held k).length ≤ tr.storesIn img k a n := by
  intro n
  induction n with
  | zero =>
      intro s e h a ha _
      cases Nat.le_zero.mp ha
      rw [hr.head h, start_held]
      exact Nat.le_refl _
  | succ n ih =>
      intro s e h a ha hs
      obtain ⟨u, e', h1, h2⟩ := hr.before h
      rcases Nat.lt_or_eq_of_le ha with ha | rfl
      · have ha := Nat.le_of_lt_succ ha
        have h3 := ih h1 a ha (hs.less (Nat.le_succ n))
        rw [drainsIn_tally, storesIn_tally, tally_succ _ ha, tally_succ _ ha]
        rw [drainsIn_tally, storesIn_tally] at h3
        rcases h2.queue (fun h => ho.restore n u (h ▸ h1)) (fun k h => ho.trap n u k (h ▸ h1)) ho.drains h1 k with
          ⟨old, rest, new, q1, q2, q3, q4, -⟩ | ⟨q1, q2⟩
        · rw [q1, List.length_append] at h3
          rw [q2, List.length_append, q3, q4]
          omega
        · rw [q1, List.length_nil]
          omega
      · have h4 : e' = .crash ∨ e' = .crashWarm := by
          rcases hs.1 with h | ⟨_, h | ⟨_, h⟩⟩
          · cases h
          · rw [Nat.add_sub_cancel, h1] at h
            cases h; exact .inl rfl
          · rw [Nat.add_sub_cancel, h1] at h
            cases h; exact .inr rfl
        rw [h2.restarted h4, STrace.storesIn, STrace.drainsIn, Nat.sub_self]
        exact Nat.le_refl _

/-- The steps from `q` to `n` while stores of the step at `q` stand in the buffer of `k`, `i` places behind its front:
    the buffer is never empty, no restart comes, and fewer stores arrived than were stored up to `q`. -/
structure STrace.Stands (tr : STrace) (img : SImage) (k q n i : Nat) : Prop where
  lt : q < n
  full : ∀ (m : Nat) (u : SState) (e : SEv), q < m → m ≤ n → tr[m]? = some (u, e) → u.held k ≠ []
  calm : ∀ (c : Nat) (s : SState), q ≤ c → c < n → tr[c]? ≠ some (s, SEv.crash) ∧ tr[c]? ≠ some (s, SEv.crashWarm)
  less : ∀ a, a ≤ q → tr.Since a n → tr.drainsIn img k a n + i < tr.storesIn img k a (q + 1)

/-- **What stands in a buffer.** A store in the buffer of a thread was put there by a step of the thread since which the
    buffer was never empty, and the counts of the trace place it behind the stores that arrived. -/
theorem SRun.standing {t : SState} (hr : SRun img os hw (SState.start os) tr t) (ho : Drained tr img os) {k : Nat} :
    ∀ (n : Nat) {s : SState} {e : SEv}, tr[n]? = some (s, e) → ∀ {i : Nat} {p : Pending}, (s.held k)[i]? = some p →
      ∃ q u e', tr[q]? = some (u, e') ∧ Born img u e' k p ∧ tr.Stands img k q n i := by
  intro n
  induction n with
  | zero =>
      intro s e h i p hp
      rw [hr.head h, start_held] at hp
      cases hp
  | succ n ih =>
      intro s e h i p hp
      obtain ⟨u, e', h1, h2⟩ := hr.before h
      have full : s.held k ≠ [] := fun h => by rw [h] at hp; cases hp
      have calm : ∀ s', tr[n]? ≠ some (s', SEv.crash) ∧ tr[n]? ≠ some (s', SEv.crashWarm) := fun s' =>
        ⟨fun h3 => by rw [h1] at h3; cases h3; exact full (h2.restarted (.inl rfl) k),
          fun h3 => by rw [h1] at h3; cases h3; exact full (h2.restarted (.inr rfl) k)⟩
      rcases h2.queue (fun h => ho.restore n u (h ▸ h1)) (fun k h => ho.trap n u k (h ▸ h1)) ho.drains h1 k with
        ⟨old, rest, new, q1, q2, q3, q4, q5⟩ | ⟨q1, -⟩
      · rw [q2] at hp
        by_cases hi : i < rest.length
        · have h3 : (u.held k)[old.length + i]? = some p := by
            rw [q1, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            rwa [List.getElem?_append_left hi] at hp
          obtain ⟨q, w, e₀, g1, g2, g3⟩ := ih h1 h3
          refine ⟨q, w, e₀, g1, g2, Nat.lt_succ_of_lt g3.lt, fun m w' e₁ m1 m2 m3 => ?_, fun c s' c1 c2 => ?_,
            fun a a1 a2 => ?_⟩
          · rcases Nat.lt_or_eq_of_le m2 with m2 | rfl
            · exact g3.full m w' e₁ m1 (Nat.le_of_lt_succ m2) m3
            · rw [h] at m3; cases m3; exact full
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ c2) with c2 | rfl
            · exact g3.calm c s' c1 c2
            · exact calm s'
          · have h4 := g3.less a a1 (a2.less (Nat.le_succ n))
            rw [drainsIn_tally] at h4 ⊢
            rw [tally_succ _ (Nat.le_trans a1 (Nat.le_of_lt g3.lt)), q3]
            omega
        · have hi := Nat.le_of_not_lt hi
          rw [List.getElem?_append_right hi] at hp
          have h5 : i - rest.length < new.length := (List.getElem?_eq_some_iff.mp hp).1
          refine ⟨n, u, e', h1, q5 p (List.mem_of_getElem? hp), Nat.lt_succ_self n, fun m w' e₁ m1 m2 m3 => ?_,
            fun c s' c1 c2 => ?_, fun a a1 a2 => ?_⟩
          · cases Nat.le_antisymm m2 m1
            rw [h] at m3; cases m3; exact full
          · cases Nat.le_antisymm (Nat.le_of_lt_succ c2) c1
            exact calm s'
          · have h4 := hr.counted ho k n h1 a a1 (a2.less (Nat.le_succ n))
            rw [drainsIn_tally, storesIn_tally, q1, List.length_append] at h4
            rw [drainsIn_tally, storesIn_tally, tally_succ _ a1, tally_succ _ a1, q3, q4]
            omega
      · exact (full q1).elim

end Gabbro.Core.S
