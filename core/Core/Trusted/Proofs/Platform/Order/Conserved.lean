module

public import Core.Trusted.Proofs.Platform.Order.Bare
public import Mathlib.Logic.Relation

/-
  The clause of `STrace.Sync` on arrived stores orders nothing but arrivals: two steps of which none is the arrival of a
  buffered store are in happens-before exactly where they are without the clause (`SHb.conserved`). So of the legs of S
  only one that asks for the order of an arrival can change, and that is `RaceFree`.

  The premise is that no warm restart lies in the trace (row 30, which holds for every accepted text). With one, the
  start a store and its arrival share is not unique in `STrace.DrainOf`: a cold start before the warm restart fits too,
  and the counts from there run behind by the stores the warm restart dropped, so a store may count as the origin of a
  later arrival than its own.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {tr : STrace} {img : SImage} {a b i j k m n x : Nat}

/-- One step of happens-before: program order or synchronisation. -/
def STrace.Edge (tr : STrace) (img : SImage) (i j : Nat) : Prop :=
  (∃ k, i < j ∧ tr.thread i = some k ∧ tr.thread j = some k ∧ ¬ CrashBetween tr i j) ∨ tr.Sync img i j

theorem SHb.edges (h : SHb tr img i j) : Relation.TransGen (tr.Edge img) i j := by
  induction h with
  | po h1 h2 h3 h4 => exact .single (.inl ⟨_, h1, h2, h3, h4⟩)
  | sync h => exact .single (.inr h)
  | trans _ _ h1 h2 => exact h1.trans h2

theorem STrace.Edge.lt (h : tr.Edge img i j) : i < j := h.elim (fun ⟨_, h, _⟩ => h) And.left

/-- No restart lies in the steps from `i` to `j`. -/
def STrace.Unbroken (tr : STrace) (i j : Nat) : Prop :=
  ∀ (c : Nat) (s : SState), i ≤ c → c ≤ j → tr[c]? ≠ some (s, SEv.crash) ∧ tr[c]? ≠ some (s, SEv.crashWarm)

/-- What lies before a restart and what lies after it is ordered, with the clause and without. -/
theorem BareHb.broken (hij : i < j) (h : ¬ tr.Unbroken i j) : BareHb tr img i j := by
  obtain ⟨c, s, h1, h2, hc⟩ : ∃ (c : Nat) (s : SState), i ≤ c ∧ c ≤ j ∧
      (tr[c]? = some (s, SEv.crash) ∨ tr[c]? = some (s, SEv.crashWarm)) := by
    by_contra h1
    exact h fun c s h2 h3 => not_or.mp fun h4 => h1 ⟨c, s, h2, h3, h4⟩
  have to : ∀ {y}, y < c → BareHb tr img y c := fun h =>
    .sync ⟨h, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hc⟩))))))⟩
  have off : ∀ {y}, c < y → BareHb tr img c y := fun h =>
    .sync ⟨h, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hc⟩)))))))⟩
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1
  · exact off hij
  · rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · exact to h1
    · exact .trans (to h1) (off h2)

/-- The step `i` is, or happens before, a step of `k` whose stores reached memory no later than the one arriving at
    `j`. -/
def STrace.Before (tr : STrace) (img : SImage) (i j k : Nat) : Prop :=
  ∃ s a, (i = s ∨ BareHb tr img i s) ∧ tr.thread s = some k ∧ i ≤ s ∧ s < j ∧ a ≤ s ∧ tr.StartOf a j ∧
    tr.storesIn img k a s ≤ tr.drainsIn img k a j

/-- What a step that is no arrival gives to the arrivals: a store its own. -/
theorem STrace.BareSync.into (h : tr.BareSync img i j) (hk : tr.arrives j = some k) (hu : tr.Unbroken i j) :
    tr.DrainOf img i j := by
  obtain ⟨s, p, hj⟩ := arrives_some hk
  obtain ⟨hij, h1 | ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, ⟨_, h1, _⟩, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩⟩ := h
  · exact h1
  · rw [access_drain hj] at h1; cases h1
  · rw [access_drain hj] at h1; cases h1
  · rw [thread_drain hj] at h1; cases h1
  · rw [op_drain hj] at h1; cases h1
  · rw [hj] at h1; cases h1
  · exact absurd h1 (not_or.mpr (hu j _ (Nat.le_of_lt hij) (Nat.le_refl j)))
  · exact absurd h1 (not_or.mpr (hu i _ (Nat.le_refl i) (Nat.le_of_lt hij)))
  · rw [hj] at h1; cases h1

/-- What an arrival gives without the clause: to an atomic look, or to the standstill of its thread. -/
theorem STrace.BareSync.onward (h : tr.BareSync img i j) (hk : tr.arrives i = some k) (hu : tr.Unbroken i j) :
    tr.arrives j = none ∧ ((∃ m, tr.DrainOf img m i) ∨ ∃ kk u, tr.stopEnds j k kk u) := by
  obtain ⟨s, p, hi⟩ := arrives_some hk
  obtain ⟨hij, h1 | ⟨m, _, _, h1, _, _, h2, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ |
    ⟨_, kk, u, h2, h1 | ⟨_, _, h1⟩ | ⟨_, _, _, _, _, _, h1, _⟩, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩⟩ := h
  · obtain ⟨_, _, _, _, _, _, _, h1, _⟩ := h1
    rw [hi] at h1; cases h1
  · refine ⟨Option.eq_none_iff_forall_ne_some.mpr fun k' h3 => ?_, .inl ⟨m, h1⟩⟩
    obtain ⟨_, _, h3⟩ := arrives_some h3
    rw [access_drain h3] at h2; cases h2
  · rw [access_drain hi] at h1; cases h1
  · rw [thread_drain hi] at h1; cases h1
  · rcases h1 with ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> rw [hi] at h1 <;> cases h1
  · rw [thread_drain hi] at h1; cases h1
  · rw [hi] at h1
    cases h1
    refine ⟨Option.eq_none_iff_forall_ne_some.mpr fun k' h3 => ?_, .inr ⟨kk, u, h2⟩⟩
    obtain ⟨_, _, h3⟩ := arrives_some h3
    obtain ⟨_, h2, _⟩ := h2
    rw [h3] at h2; cases h2
  · rw [thread_drain hi] at h1; cases h1
  · exact absurd h1 (not_or.mpr (hu j _ (Nat.le_of_lt hij) (Nat.le_refl j)))
  · exact absurd h1 (not_or.mpr (hu i _ (Nat.le_refl i) (Nat.le_of_lt hij)))
  · rw [hi] at h1; cases h1

theorem STrace.Unbroken.quiet (hu : tr.Unbroken i j) (h1 : i ≤ m) (h2 : n ≤ j) : ¬ CrashBetween tr m n :=
  fun ⟨c, s, h3, h4, h5⟩ => (hu c s (Nat.le_trans h1 (Nat.le_of_lt h3)) (Nat.le_trans (Nat.le_of_lt h4) h2)).1 h5

/-- A store whose arrival is at `x` is not before the steps whose stores had arrived by then. -/
theorem STrace.Before.origin (hw : tr.Cold) (hu : tr.Unbroken i x) (h : tr.Before img i x k)
    (hk : tr.arrives x = some k)
    (hm : tr.DrainOf img m x) : BareHb tr img i x := by
  obtain ⟨s, a, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hd := hm
  obtain ⟨k', rip, o, r, st, t, b, h8, h9, _, h10, h11, h12, h13, ⟨_, _, h14, _, h15⟩ | ⟨_, _, _, _, _, h14, _⟩⟩ := hm
  · obtain ⟨_, _, h16⟩ := arrives_some hk
    rw [h16] at h14
    cases h14
    have hb : tr.StartOf b x := ⟨h12, h13⟩
    have hax := Nat.le_of_lt (Nat.lt_of_le_of_lt h5 h4)
    have hbx := Nat.le_of_lt (Nat.lt_of_le_of_lt h10 h11)
    have h17 : s ≤ m := by
      by_contra h17
      have h17 := Nat.lt_of_not_le h17
      have h18 : tally (tr.puts img k) b s ≤ tr.storesIn img k b m := by
        rw [h15, ← STrace.StartOf.same hw h6 hb hax hbx h5 (Nat.le_trans h10 (Nat.le_of_lt h17)) _ puts_crash,
          drainsIn_tally, ← STrace.StartOf.same hw h6 hb hax hbx hax hbx _ brings_crash]
        exact h7
      have h19 := tally_mono (tr.puts img k) (Nat.le_succ_of_le h10) h17
      have h20 : tr.puts img k m = 1 := by rw [STrace.puts, h8]; exact (if_pos rfl).trans (by rw [h9])
      rw [tally_succ _ h10, h20] at h19
      exact Nat.not_succ_le_self _ (Nat.le_trans h19 h18)
    have h20 : tr.thread m = some k := by rw [STrace.thread, h8]; rfl
    have h21 : BareHb tr img m x := .sync ⟨h11, .inl hd⟩
    have h22 : BareHb tr img s x := by
      rcases Nat.eq_or_lt_of_le h17 with rfl | h17
      · exact h21
      · exact .trans (.po h17 h2 h20 (hu.quiet h3 (Nat.le_of_lt h11))) h21
    rcases h1 with rfl | h1
    · exact h22
    · exact h1.trans h22
  · obtain ⟨_, _, h16⟩ := arrives_some hk
    rw [h16] at h14
    cases h14

/-- What one step of happens-before adds to a path from `i`, which is no arrival. -/
theorem STrace.Edge.further (hw : tr.Cold) (h : tr.Edge img x j) (hix : i ≤ x) (hu : tr.Unbroken i j)
    (h1 : tr.arrives x = none → i = x ∨ BareHb tr img i x) (h2 : ∀ k, tr.arrives x = some k → tr.Before img i x k) :
    (tr.arrives j = none → BareHb tr img i j) ∧ ∀ k, tr.arrives j = some k → tr.Before img i j k := by
  have hxj := h.lt
  have hux : tr.Unbroken i x := fun c s h3 h4 => hu c s h3 (Nat.le_trans h4 (Nat.le_of_lt hxj))
  have huj : tr.Unbroken x j := fun c s h3 h4 => hu c s (Nat.le_trans hix h3) h4
  have join : ∀ {y}, (i = y ∨ BareHb tr img i y) → BareHb tr img y j → BareHb tr img i j := fun h3 h4 =>
    h3.elim (fun h3 => h3 ▸ h4) fun h3 => h3.trans h4
  cases hx : tr.arrives x with
  | none =>
    have h3 : tr.BareSync img x j ∨
        ∃ k, x < j ∧ tr.thread x = some k ∧ tr.thread j = some k ∧ ¬ CrashBetween tr x j := by
      rcases h with h | h
      · exact .inr h
      · rcases sync_iff.mp h with h | ⟨_, _, _, _, h, _⟩
        · exact .inl h
        · rw [arrives_drain h] at hx
          cases hx
    refine ⟨fun _ => join (h1 hx) ?_, fun k hk => ?_⟩
    · exact h3.elim .sync fun ⟨_, h4, h5, h6, h7⟩ => .po h4 h5 h6 h7
    · obtain ⟨_, _, hj⟩ := arrives_some hk
      rcases h3 with h3 | ⟨_, _, _, h3, _⟩
      · have h4 := STrace.BareSync.into h3 hk huj
        obtain ⟨k', _, _, _, _, _, b, h8, _, _, h10, h11, h12, h13, ⟨_, _, h14, _, h15⟩ | ⟨_, _, _, _, _, h14, _⟩⟩ := h4
        · rw [hj] at h14
          cases h14
          exact ⟨x, b, h1 hx, by rw [STrace.thread, h8]; rfl, hix, h11, h10, ⟨h12, h13⟩, Nat.le_of_eq h15⟩
        · rw [hj] at h14
          cases h14
      · rw [thread_drain hj] at h3
        cases h3
  | some k =>
    have h3 := h2 k hx
    obtain ⟨_, _, hx'⟩ := arrives_some hx
    rcases h with ⟨_, _, h, _⟩ | h
    · rw [thread_drain hx'] at h
      cases h
    rcases sync_iff.mp h with h | ⟨_, _, _, _, h, h4⟩
    · obtain ⟨h5, ⟨m, h6⟩ | ⟨kk, u, h6⟩⟩ := STrace.BareSync.onward h hx huj
      · refine ⟨fun _ => (STrace.Before.origin hw hux h3 hx h6).trans (.sync h), fun _ h7 => ?_⟩
        rw [h5] at h7
        cases h7
      · refine ⟨fun _ => ?_, fun _ h7 => ?_⟩
        · obtain ⟨s, _, h7, h8, h9, h10, _⟩ := h3
          have h11 := Nat.lt_trans h10 hxj
          exact join h7 (.sync ⟨h11, .inr (.inr (.inr (.inr (.inr (.inl
            ⟨k, kk, u, h6, .inl h8, hu.quiet h9 (Nat.le_refl j)⟩)))))⟩)
        · rw [h5] at h7
          cases h7
    · rw [hx'] at h
      cases h
      obtain ⟨s, a, h5, h6, h7, h8, h9, h10, h11⟩ := h3
      rcases h4 with ⟨_, _, h4⟩ | ⟨_, h4, _⟩
      · refine ⟨fun h12 => ?_, fun k' h12 => ?_⟩
        · rw [arrives_drain h4] at h12
          cases h12
        · rw [arrives_drain h4] at h12
          cases h12
          refine ⟨s, a, h5, h6, h7, Nat.lt_trans h8 hxj, h9, ⟨h10.1, fun ⟨c, sc, h13, h14, h15⟩ => ?_⟩,
            Nat.le_trans h11 (tally_mono (tr.brings img k) (Nat.le_of_lt (Nat.lt_of_le_of_lt h9 h8))
              (Nat.le_of_lt hxj))⟩
          by_cases h16 : c < x + 1
          · exact h10.2 ⟨c, sc, h13, h16, h15⟩
          · exact (hu c sc (by omega) (by omega)).1 h15
      · refine ⟨fun _ => join h5 (.po (Nat.lt_trans h8 hxj) h6 h4 (hu.quiet h7 (Nat.le_refl j))), fun k' h12 => ?_⟩
        obtain ⟨_, _, h12⟩ := arrives_some h12
        rw [thread_drain h12] at h4
        cases h4

/-- Conservation: the clause on arrived stores orders no two steps of which none is an arrival. -/
theorem SHb.conserved (hw : tr.Cold) (hi : tr.arrives i = none) (hj : tr.arrives j = none) :
    SHb tr img i j ↔ BareHb tr img i j := by
  refine ⟨fun h => ?_, BareHb.full⟩
  by_cases hu : tr.Unbroken i j
  · have main : ∀ {y}, Relation.TransGen (tr.Edge img) i y → tr.Unbroken i y → i < y ∧
        (tr.arrives y = none → BareHb tr img i y) ∧ ∀ k, tr.arrives y = some k → tr.Before img i y k := by
      intro y hy
      induction hy with
      | single h =>
        exact fun hu => ⟨h.lt, STrace.Edge.further hw h (Nat.le_refl i) hu (fun _ => .inl rfl) fun k hk => by
          rw [hi] at hk
          cases hk⟩
      | tail _ h ih =>
        intro hu
        obtain ⟨h1, h2, h3⟩ := ih fun c s h4 h5 => hu c s h4 (Nat.le_trans h5 (Nat.le_of_lt h.lt))
        exact ⟨Nat.lt_trans h1 h.lt, STrace.Edge.further hw h (Nat.le_of_lt h1) hu (fun h4 => .inr (h2 h4)) h3⟩
    exact (main h.edges hu).2.1 hj
  · exact BareHb.broken h.lt hu

/-- Hardware with row 30 gives such a trace. -/
theorem SRun.cold {os : Os} {hw : SHw} {s s' : SState} (h : SRun img os hw s tr s') (hr : hw.noPartialReset = true) :
    tr.Cold := by
  induction h with
  | nil => exact fun i s h => by cases h
  | @cons s s' s'' e rest h1 _ ih =>
    intro i u hu
    cases i with
    | succ i => exact ih i u hu
    | zero =>
      cases hu
      cases h1 with
      | crashWarm h => exact absurd (hr.symm.trans h.2) nofun

end Gabbro.Core.S
