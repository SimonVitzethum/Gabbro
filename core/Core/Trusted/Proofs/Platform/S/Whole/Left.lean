module

public import Core.Trusted.Proofs.Platform.S.Whole.Held
public import Core.Trusted.Platform.S.Legs

/-
  A store that happens before a step of another thread has left its buffer by then (`SRun.left`): every edge of
  happens-before from a thread to another one leaves the buffer of the first empty, or is the arrival of a store.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {tr : STrace}

/-- A locked access leaves the buffer of its thread empty. -/
theorem SStep.locked_held {u v : SState} {e : SEv} (h : SStep img.code os hw u e v) {n : Nat} {a : SAccess}
    (hn : tr[n]? = some (u, e)) (ha : tr.access img n = some a) (hl : a.locked = true) {k : Nat}
    (hk : tr.thread n = some k) : v.held k = [] := by
  unfold STrace.access at ha
  unfold STrace.thread at hk
  rw [hn] at ha hk
  cases h with
  | @exec k₀ t t' i m' h1 _ _ h2 _ h3 =>
      cases hk
      change (u.threads k).bind _ = _ at ha
      rw [h1, Option.bind_some, h2] at ha
      cases h3 with
      | locked l o r free h4 =>
          show (if k = k then some _ else _).elim [] Thread.buf = _
          rw [if_pos rfl]
          exact Thread.locked_buf.trans h4
      | load => cases ha; cases hl
      | store => cases ha; cases hl
      | _ => cases ha
  | _ => cases ha

/-- A call that drains leaves the buffer of its thread empty. -/
theorem SStep.drained_held {u v : SState} {k n r : Nat} {args : List Nat} {ps : List Pending}
    (h : SStep img.code os hw u (.call k n args r ps) v) (hd : os.drains n args r = true) : v.held k = [] := by
  cases h with
  | call => rw [call_own, if_pos hd]

/-- A call ends no thread but its own. -/
theorem SStep.ends_own {u v : SState} {k n r t : Nat} {args : List Nat} {ps : List Pending}
    (h : SStep img.code os hw u (.call k n args r ps) v) (h1 : (u.threads t).map Thread.done = some false)
    (h2 : (v.threads t).map Thread.done = some true) : t = k := by
  cases h with
  | call =>
      by_contra h
      rcases call_others (os := os) (hw := hw) (s := u) h with h3 | ⟨h3, -⟩
      · rw [h3, h1] at h2; cases h2
      · rw [h3] at h1; cases h1

variable {k q n i : Nat}

/-- The start a later step of the stay belongs to is that of the store. -/
theorem STrace.Stands.since (hq : tr.Stands img k q n i) {a x : Nat} (hx : x < n)
    (h1 : a = 0 ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crash) ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crashWarm))
    (h2 : a ≤ x) {y : Nat} (h3 : ¬ CrashBetween tr (a - 1) (y + 1)) (hy : q ≤ y) : a ≤ q ∧ tr.Since a n := by
  refine ⟨Nat.le_of_not_lt fun h => ?_, h1, fun ⟨c, s, h4, h5, h6⟩ => ?_⟩
  · rcases h1 with rfl | ⟨_, h1 | ⟨_, h1⟩⟩
    · cases h
    · exact (hq.calm (a - 1) _ (by omega) (by omega)).1 h1
    · exact (hq.calm (a - 1) _ (by omega) (by omega)).2 h1
  · by_cases h7 : c < y + 1
    · exact h3 ⟨c, s, h4, h7, h6⟩
    · exact (hq.calm c s (by omega) h5).1 h6

/-- A thread with a store in its buffer does not stand still. -/
theorem STrace.Stands.awake (hq : tr.Stands img k q n i) {y : Nat} (h1 : q < y) (h2 : y < n) {t : SState}
    (hr : SRun img os hw (SState.start os) tr t) {s : SState} {kk : Nat} :
    ¬ tr[y]? = some (s, SEv.stopNow k kk) := fun h => by
  obtain ⟨v, h3, -⟩ := hr.at_ h
  have h4 := hq.full _ s _ h1 (Nat.le_of_lt h2) h
  cases h3 with
  | stopNow h5 _ _ _ h6 => exact h4 ((held_some h5).trans h6)

/-- While a store stands in the buffer of `k`, nothing `k` does from then on happens before a step of another thread. -/
theorem SRun.stays {t : SState} (hr : SRun img os hw (SState.start os) tr t) (ho : Drained tr img os)
    (hq : tr.Stands img k q n i) (hn : n < tr.length) {x y : Nat} (h : BareHb tr img x y) :
    q ≤ x → y < n → tr.thread x = some k → tr.thread y = some k := by
  -- the state after a step of the stay, whose buffer is not empty
  have after : ∀ {x u e}, q ≤ x → x < n → tr[x]? = some (u, e) → ∃ v, SStep img.code os hw u e v ∧ v.held k ≠ [] ∧
      ∀ j, tr.threadAt (x + 1) j = v.threads j := by
    intro x u e h1 h2 h3
    obtain ⟨⟨v, e'⟩, h4⟩ : ∃ z, tr[x + 1]? = some z :=
      ⟨_, List.getElem?_eq_getElem (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h2) hn)⟩
    obtain ⟨u', e₁, h5, h6⟩ := hr.before h4
    cases h3.symm.trans h5
    exact ⟨v, h6, hq.full _ v e' (Nat.lt_succ_of_le h1) h2 h4, fun j => by rw [STrace.threadAt, h4]; rfl⟩
  have call : ∀ {x u nn args r ps}, q ≤ x → x < n → tr[x]? = some (u, .call k nn args r ps) →
      ¬ img.io.drains nn args r = true := by
    intro x u nn args r ps h1 h2 h3 h4
    obtain ⟨v, h5, h6, -⟩ := after h1 h2 h3
    exact h6 (h5.drained_held ((ho.drains _ _ _).trans h4))
  induction h with
  | po h1 h2 h3 _ => intro _ _ h4; cases h2.symm.trans h4; exact h3
  | trans h1 h2 ih1 ih2 => intro h3 h4 h5; exact ih2 (Nat.le_trans h3 (Nat.le_of_lt h1.lt)) h4 (ih1 h3
      (Nat.lt_trans h2.lt h4) h5)
  | @sync x y h =>
      intro hx hy hk
      obtain ⟨hxy, h | ⟨m, a, b, h, -⟩ | ⟨a, b, h1, h2, -⟩ | ⟨k', t', th, h1, h2, h3, h4, -⟩ |
        ⟨t', th, th', c, h1, h2, h3, h4, -⟩ | ⟨t', kk, u, ⟨_, h, -⟩, h1, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
        ⟨u, k', nn, args, ps, p, _, _, _, _, _, _, _, h1, h2, -⟩⟩ := h
      · obtain ⟨k', rip, o, r, st, th, a, h1, h2, -, h4, -, h5, h6, ⟨sd, p, h7, -, h8⟩ |
          ⟨sd, nn, args, r', ps, h7, -⟩⟩ := h
        · have hk' : k' = k := by rw [STrace.thread, h1] at hk; exact Option.some.inj hk
          subst hk'
          obtain ⟨g1, g2⟩ := hq.since (Nat.lt_trans hxy hy) h5 h4 h6 (Nat.le_trans hx (Nat.le_of_lt hxy))
          have g3 := hq.less a g1 g2
          have g4 : tr.brings img k' y = 1 := by unfold STrace.brings; rw [h7]; exact if_pos rfl
          have g5 := tally_mono (tr.brings img k') (Nat.le_succ_of_le (Nat.le_trans h4 (Nat.le_of_lt hxy))) hy
          rw [tally_succ _ (Nat.le_trans h4 (Nat.le_of_lt hxy)), g4] at g5
          rw [drainsIn_tally, storesIn_tally] at g3 h8
          rcases Nat.lt_or_eq_of_le hx with hx | rfl
          · have g6 : tally (tr.puts img k') a (q + 1) ≤ _ := tally_mono (tr.puts img k') (Nat.le_succ_of_le g1) hx
            omega
          · have g6 : tr.puts img k' q = 1 := by
              unfold STrace.puts; rw [h1]; exact (if_pos rfl).trans (by rw [h2])
            rw [tally_succ _ g1, g6] at g3
            omega
        · have hk' : k' = k := by rw [STrace.thread, h1] at hk; exact Option.some.inj hk
          rw [STrace.thread, h7, ← hk']; rfl
      · obtain ⟨k', _, _, _, _, _, _, -, -, -, -, -, -, -, ⟨sd, p, h7, -⟩ | ⟨sd, nn, args, r', ps, h7, h8, -⟩⟩ := h
        · rw [thread_drain h7] at hk; cases hk
        · have hk' : k' = k := by rw [STrace.thread, h7] at hk; exact Option.some.inj hk
          subst hk'
          exact (call hx (Nat.lt_trans hxy hy) h7 h8).elim
      · cases hz : tr[x]? with
        | none => rw [STrace.thread, hz] at hk; cases hk
        | some z =>
            obtain ⟨v, g1, g2, -⟩ := after hx (Nat.lt_trans hxy hy) hz
            exact (g2 (g1.locked_held hz h1 h2 hk)).elim
      · cases h1.symm.trans hk
        cases hz : tr[x]? with
        | none => rw [STrace.thread, hz] at hk; cases hk
        | some z =>
            obtain ⟨v, -, g2, g3⟩ := after hx (Nat.lt_trans hxy hy) hz
            exact (g2 ((held_some ((g3 k).symm.trans h2)).trans h3)).elim
      · rcases h1 with ⟨u, k', nn, args, r, ps, h5, h6, h7⟩ | ⟨_, _, h5, -⟩ | ⟨_, _, h5, -⟩
        · have hk' : k' = k := by rw [STrace.thread, h5] at hk; exact Option.some.inj hk
          subst hk'
          obtain ⟨v, g1, g2, g3⟩ := after hx (Nat.lt_trans hxy hy) h5
          have g4 := (g3 t').symm.trans h3
          change (tr.threadAt (x + 1) t').map Thread.done = some true at h7
          rw [g3 t'] at h7
          cases g1.ends_own h6 h7
          exact (g2 ((held_some g4).trans h4)).elim
        · exact (ho.trap _ _ _ h5).elim
        · rw [STrace.thread, h5] at hk; cases hk
      · rcases h1 with h1 | ⟨_, _, h1⟩ | ⟨k', th, h1, h2, h3, -⟩
        · cases h1.symm.trans hk
          exact (hq.awake (Nat.lt_of_le_of_lt hx hxy) hy hr h).elim
        · rw [thread_drain h1] at hk; cases hk
        · cases h1.symm.trans hk
          cases hz : tr[x]? with
          | none => rw [STrace.thread, hz] at hk; cases hk
          | some z =>
              obtain ⟨v, -, g2, g3⟩ := after hx (Nat.lt_trans hxy hy) hz
              exact (g2 ((held_some ((g3 k).symm.trans h2)).trans h3)).elim
      · exact absurd h (not_or.mpr (hq.calm y _ (Nat.le_trans hx (Nat.le_of_lt hxy)) hy))
      · exact absurd h (not_or.mpr (hq.calm x _ hx (Nat.lt_trans hxy hy)))
      · have hk' : k' = k := by rw [STrace.thread, h1] at hk; exact Option.some.inj hk
        subst hk'
        refine (call hx (Nat.lt_trans hxy hy) h1 ?_).elim
        rw [SysIO.drains, h2]
        exact Bool.or_true _

theorem Born.thread {u : SState} {e : SEv} {p : Pending} (h : Born img u e k p) (hq : tr[q]? = some (u, e)) :
    tr.thread q = some k ∧ tr.arrives q = none := by
  rcases h with ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ <;> rw [STrace.thread, STrace.arrives, hq] <;>
    exact ⟨rfl, rfl⟩

/-- **A store before another thread's step has left its buffer.** A store in the buffer of `k` was put there by a step
    of `k`, no restart came since, and every step it happens before by then is one of `k` or an arrival. -/
theorem SRun.left {t : SState} (hr : SRun img os hw (SState.start os) tr t) (ho : Drained tr img os)
    (hc : tr.Cold) {s : SState} {e : SEv} (hn : tr[n]? = some (s, e)) {th : Thread}
    (hk : s.threads k = some th) {p : Pending} (hp : p ∈ th.buf) :
    ∃ q u e', tr[q]? = some (u, e') ∧ Born img u e' k p ∧ q < n ∧ ¬ CrashBetween tr q n ∧
      ∀ g, SHb tr img q g → g < n → tr.arrives g = none → tr.thread g = some k := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  rw [← held_some hk] at hi
  obtain ⟨q, u, e', h1, h2, h3⟩ := hr.standing ho n hn hi
  obtain ⟨h4, h5⟩ := h2.thread h1
  exact ⟨q, u, e', h1, h2, h3.lt, fun ⟨c, sc, g1, g2, g3⟩ => (h3.calm c sc (Nat.le_of_lt g1) g2).1 g3,
    fun g g1 g2 g3 => hr.stays ho h3 (List.getElem?_eq_some_iff.mp hn).1 ((SHb.conserved hc h5 g3).mp g1)
      (Nat.le_refl q) g2 h4⟩

end Gabbro.Core.S
