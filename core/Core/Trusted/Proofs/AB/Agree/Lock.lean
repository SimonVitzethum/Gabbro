module

public import Core.Trusted.Proofs.AB.Agree.Current
public import Core.Trusted.Proofs.AB.Agree.Once
public import Core.Trusted.Proofs.AB.Runtime.Lock

/-
  A and B agree on lock discipline: a context of A holds a lock exactly when the reading finds an acquisition
  of it earlier in the context's program order with no release by the context and no crash since. A lock
  keeps the rank of its first acquisition, so every earlier acquisition of a held lock carries the rank A
  compares with.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem apply_lockRank_other {l : Lock} (s : State) (r : Step) (h : ∀ c rank, r ≠ .lockAcquire c l rank)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    (Step.apply s r).lockRank l = s.lockRank l := by
  cases r with
  | lockAcquire c l' rank =>
    have hne : l ≠ l' := fun he => by subst he; exact h c rank rfl
    show (if l = l' then _ else s.lockRank l) = _
    rw [if_neg hne]
  | restore snap => exact absurd rfl (hres snap)
  | _ => rfl

/-- After an acquisition of a lock in a run that keeps lock discipline, the lock keeps that rank. -/
theorem acq_rank {dom : Ctx → Domain} {run : Run} (hld : LockDiscipline (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) (l : Lock) :
    ∀ n, n ≤ run.length → ∀ a c r, a < n → run[a]? = some (.lockAcquire c l r) →
      ((State.empty dom dR).after (run.take n)).lockRank l = some r := by
  intro n
  induction n with
  | zero => intro _ a _ _ h; omega
  | succ n ih =>
    intro hn a c r han ha
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl]
    by_cases hacq : ∃ c' r', run[n] = .lockAcquire c' l r'
    · obtain ⟨c', r', hrn⟩ := hacq
      rw [hrn]
      show (if l = l then _ else _) = _
      rw [if_pos rfl]
      rcases Nat.lt_or_ge a n with hlt | hge
      · have hprev := ih (by omega) a c r hlt ha
        have hd := allSteps_at hld hnl
        rw [hrn] at hd
        rw [hd.2.2.1 r hprev]
      · have han' : a = n := by omega
        subst han'
        rw [List.getElem?_eq_getElem hnl, hrn] at ha
        cases ha
        rfl
    · rw [apply_lockRank_other _ _ (fun c' r' he => hacq ⟨c', r', he⟩)
        (fun snap heq => hres snap (List.mem_of_getElem?
          (List.getElem?_eq_some_iff.mpr ⟨by omega, heq⟩)))]
      rcases Nat.lt_or_ge a n with hlt | hge
      · exact ih (by omega) a c r hlt ha
      · have han' : a = n := by omega
        subst han'
        rw [List.getElem?_eq_getElem hnl] at ha
        exact absurd ⟨c, r, Option.some.inj ha⟩ hacq

/-- Two acquisitions of one lock in a run that keeps lock discipline carry one rank. -/
theorem rank_unique {dom : Ctx → Domain} {run : Run} (hld : LockDiscipline (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {l : Lock}
    {a b : Nat} {c c' : Ctx} {r r' : Nat} (ha : run[a]? = some (.lockAcquire c l r))
    (hb : run[b]? = some (.lockAcquire c' l r')) : r = r' := by
  have key : ∀ (a b : Nat) (c c' : Ctx) (r r' : Nat), a < b → run[a]? = some (.lockAcquire c l r) →
      run[b]? = some (.lockAcquire c' l r') → r = r' := by
    intro a b c c' r r' hab ha hb
    have hbl : b < run.length := (List.getElem?_eq_some_iff.mp hb).1
    have hrk := acq_rank hld hres l b (Nat.le_of_lt hbl) a c r hab ha
    have hd := allSteps_at hld hbl
    rw [List.getElem?_eq_getElem hbl] at hb
    rw [Option.some.inj hb] at hd
    exact hd.2.2.1 r hrk
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact key a b c c' r r' h ha hb
  · subst h
    rw [ha] at hb
    cases hb
    rfl
  · exact (key b a c' c r' r h hb ha).symm

/-- A lock acquired by `c` and neither released by `c` nor freed by a crash since is held by `c`. -/
theorem held_forward {dom : Ctx → Domain} {run : Run} (hld : LockDiscipline (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {l : Lock}
    {s n : Nat} {c : Ctx} {r : Nat} (hs : run[s]? = some (.lockAcquire c l r)) (hsn : s < n) (hn : n ≤ run.length)
    (hnc : ∀ t, s < t → t < n → run[t]? ≠ some .crash ∧ run[t]? ≠ some .crashWarm)
    (hnr : ∀ t, s < t → t < n → run[t]? ≠ some (.lockRelease c l)) :
    ((State.empty dom dR).after (run.take n)).locks l = some (c, r) := by
  have hsl : s < run.length := by omega
  have hat : ((State.empty dom dR).after (run.take (s + 1))).locks l = some (c, r) := by
    rw [after_succ _ run hsl]
    rw [List.getElem?_eq_getElem hsl] at hs
    rw [Option.some.inj hs]
    exact apply_acquire_locks _ _ _ _
  by_cases hop : ∃ k, s < k ∧ k ≤ n - 1 ∧ ∃ hk : k < run.length, isLockOp l run[k] = true
  · exfalso
    obtain ⟨t1, h1, h2, ⟨ht1, hop1⟩, hfirst⟩ :=
      exists_first (fun k => ∃ hk : k < run.length, isLockOp l run[k] = true) s (n - 1) hop
    have hst : ((State.empty dom dR).after (run.take t1)).locks l = some (c, r) := by
      have := locks_stable (State.empty dom dR) run l (s + 1) hres (t1 - (s + 1)) (by omega)
        (fun k hk k1 k2 => by
          cases hb : isLockOp l run[k] with
          | false => rfl
          | true => exact absurd ⟨hk, hb⟩ (hfirst k (by omega) (by omega)))
      rw [show s + 1 + (t1 - (s + 1)) = t1 by omega] at this
      rw [this, hat]
    have hd := allSteps_at hld ht1
    have hget : run[t1]? = some run[t1] := List.getElem?_eq_getElem ht1
    rcases isLockOp_true hop1 with ⟨c', r', hra⟩ | ⟨c', hrr⟩ | hcr | hcrw
    · rw [hra] at hd
      rw [hd.2.1] at hst
      cases hst
    · rw [hrr] at hd
      obtain ⟨r'', hh⟩ := hd
      rw [hst] at hh
      cases hh
      exact hnr t1 h1 (by omega) (by rw [hget, hrr])
    · exact (hnc t1 h1 (by omega)).1 (by rw [hget, hcr])
    · exact (hnc t1 h1 (by omega)).2 (by rw [hget, hcrw])
  · have := locks_stable (State.empty dom dR) run l (s + 1) hres (n - (s + 1)) (by omega)
      (fun k hk k1 k2 => by
        cases hb : isLockOp l run[k] with
        | false => rfl
        | true => exact absurd ⟨k, by omega, by omega, hk, hb⟩ hop)
    rw [show s + 1 + (n - (s + 1)) = n by omega] at this
    rw [this, hat]

theorem run_acquire_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {l : Lock} {r : Nat}
    (h : (readX dom dR ua run).event k = some (.lockAcquire c l r)) : run[k]? = some (.lockAcquire c l r) := by
  obtain ⟨hk, hs⟩ := reading_at (h : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st <;> cases hs
  rfl

theorem run_release_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {l : Lock}
    (h : (readX dom dR ua run).event k = some (.lockRelease c l)) : run[k]? = some (.lockRelease c l) := by
  obtain ⟨hk, hs⟩ := reading_at (h : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st <;> cases hs
  rfl

/-- A lock B finds held by `c` at an event of the reading is held by `c` in A there, at the rank of an
    acquisition B finds. -/
theorem holds_to_locks {dom : Ctx → Domain} {run : Run} (hld : LockDiscipline (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    {c l i : Nat} (h : (readX dom dR ua run).HoldsLock c l i) :
    ∃ (s rank : Nat), run[s]? = some (.lockAcquire c l rank) ∧
      ((State.empty dom dR).after (run.take i)).locks l = some (c, rank) := by
  obtain ⟨s, rank, ⟨hsi, a, b, ha, hb, hab, hfa, hfb⟩, hs, hnc, hnr⟩ := h
  have hrs := run_acquire_of hs
  have hil : i < run.length := by
    obtain ⟨hk, _⟩ := reading_at hb
    exact hk
  have ha' : a = .lockAcquire c l rank := by
    have : (readRun (State.empty dom dR) [] run)[s]? = some (.lockAcquire c l rank) := hs
    rw [ha] at this
    exact Option.some.inj this
  subst ha'
  have hsS : ((readRun (State.empty dom dR) [] run)[s]?).isSome = true := by rw [ha]; rfl
  have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := by rw [hb]; rfl
  refine ⟨s, rank, hrs, held_forward hld hres hrs hsi (Nat.le_of_lt hil) (fun t h1 h2 => ⟨fun hc => ?_, fun hc => ?_⟩) (fun t h1 h2 hr => ?_)⟩
  · exact hnc (crash_between_of hsi hsS hiS ⟨t, h1, h2, Or.inl hc⟩)
  · exact hnc (crash_between_of hsi hsS hiS ⟨t, h1, h2, Or.inr hc⟩)
  · have het := reading_at_step (s₀ := State.empty dom dR) hr
    exact hnr t ⟨h1, _, _, ha, het, rfl, hfa, rfl⟩ ⟨h2, _, _, het, hb, hab, rfl, hfb⟩ het

/-- A lock A finds held by `c` at an event of `c` is held by `c` there as B reads holding. -/
theorem locks_to_holds {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c l i r : Nat} {e : Ev} (he : (readX dom dR ua run).event i = some e) (hctx : e.ctx = c) (hhw : e.ofHw = false)
    (hl : ((State.empty dom dR).after (run.take i)).locks l = some (c, r)) : (readX dom dR ua run).HoldsLock c l i := by
  have hil : i < run.length := (reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)).1
  obtain ⟨a, hai, hacq, hnone⟩ := holder_origin dom run l (turns_of_discipline hR.guar.lockDiscipline) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) c r hl
  have hea := reading_at_step (s₀ := State.empty dom dR) hacq
  refine ⟨a, r, ⟨hai, _, _, hea, he, hctx.symm, rfl, hhw⟩, hea, ?_, ?_⟩
  · rintro ⟨k, hk, h1, h2⟩
    have hak := hR.hb a k h1
    have hki := hR.hb k i h2
    have hkl : k < run.length := by omega
    rcases hk with hk | hk
    · have hrk := crash_reading.mpr hk
      have hno := hnone k hkl hak hki
      rw [List.getElem?_eq_getElem hkl] at hrk
      rw [Option.some.inj hrk] at hno
      cases hno
    · have hrk := crashWarm_reading.mpr hk
      have hno := hnone k hkl hak hki
      rw [List.getElem?_eq_getElem hkl] at hrk
      rw [Option.some.inj hrk] at hno
      cases hno
  · rintro t ⟨hat, _⟩ ⟨hti, _⟩ ht
    have htl : t < run.length := by omega
    have hrt := run_release_of ht
    have := hnone t htl hat hti
    rw [List.getElem?_eq_getElem htl] at hrt
    rw [Option.some.inj hrt, isLockOp_rel] at this
    cases this

/-- The reading of a run of A keeps lock discipline. -/
theorem agree_lockDiscipline {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.LockDiscipline (readX dom dR ua run) := by
  have hld := hR.guar.lockDiscipline
  refine ⟨fun i c l rank he => ?_, fun i c l he => ?_⟩
  · have hri := run_acquire_of he
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hd := allSteps_at hld hil
    rw [List.getElem?_eq_getElem hil] at hri
    rw [Option.some.inj hri] at hd
    obtain ⟨hrank, hfree, _⟩ := hd
    refine ⟨fun hh => ?_, fun s l' r' _ hs hh => ?_⟩
    · obtain ⟨_, _, _, hl⟩ := holds_to_locks hld (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hh
      rw [hfree] at hl
      cases hl
    · obtain ⟨s₂, r₂, hs₂, hl⟩ := holds_to_locks hld (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hh
      rw [rank_unique hld (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (run_acquire_of hs) hs₂]
      exact hrank l' r₂ hl
  · have hri := run_release_of he
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hd := allSteps_at hld hil
    rw [List.getElem?_eq_getElem hil] at hri
    rw [Option.some.inj hri] at hd
    obtain ⟨r, hl⟩ := hd
    exact locks_to_holds hR he rfl rfl hl

/-- The reading of a run of A gives every acquisition of a lock its one rank. -/
theorem agree_lockRanked {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.LockRanked (readX dom dR ua run) :=
  fun _ _ _ _ _ _ _ hi hj => rank_unique hR.guar.lockDiscipline (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (run_acquire_of hi) (run_acquire_of hj)

end Gabbro.Core.AB
