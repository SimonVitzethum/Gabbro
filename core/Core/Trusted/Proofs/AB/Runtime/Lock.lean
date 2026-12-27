module

public import Core.Trusted.Proofs.AB.Runtime.Alloc

/-
  The last runtime axiom of B holds for the reading of an A run that keeps lock discipline: of two
  acquisitions of one lock, the first holder releases it after its acquisition and before the second
  (`LockExclusive`). In A a lock is taken only when free and released only by its holder; every release
  happens before every later acquisition through the chain of hand-overs from each release to the next
  acquisition.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Locks are taken in turn: one free and by the context served next, and given back by who holds it. The ranks are no
    matter of the turn. -/
def LockTurns (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .lockAcquire c l _ => s.locks l = none ∧ s.ticket c l = some (s.serving l)
  | .lockWait c l => s.ticket c l = none
  | .lockRelease c l => ∃ r, s.locks l = some (c, r)
  | _ => True

theorem turns_of_discipline {init : State} {run : Run} (h : LockDiscipline init run) : LockTurns init run := by
  intro k st hk
  have h1 := h k st hk
  cases st <;> first | exact h1 | exact ⟨h1.2.1, h1.2.2.2⟩ | trivial

/-- Whether a step takes or releases the lock `l`; a crash releases every lock. -/
def isLockOp (l : Lock) : Step → Bool
  | .lockAcquire _ l' _ => Nat.beq l' l
  | .lockRelease _ l' => Nat.beq l' l
  | .crash => true
  | .crashWarm => true
  | _ => false

theorem isLockOp_acq (c : Ctx) (l : Lock) (rank : Nat) : isLockOp l (.lockAcquire c l rank) = true :=
  Nat.beq_refl l

theorem isLockOp_rel (c : Ctx) (l : Lock) : isLockOp l (.lockRelease c l) = true := Nat.beq_refl l

theorem apply_locks_other {l : Lock} (s : State) (r : Step) (h : isLockOp l r = false)
    (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (Step.apply s r).locks l = s.locks l := by
  cases r with
  | lockAcquire c l' rank =>
    have hne : l ≠ l' := fun he => by subst he; rw [isLockOp_acq] at h; cases h
    show (if l = l' then _ else s.locks l) = _
    rw [if_neg hne]
  | lockRelease c l' =>
    have hne : l ≠ l' := fun he => by subst he; rw [isLockOp_rel] at h; cases h
    show (if l = l' ∧ (s.locks l').map Prod.fst = some c then none else s.locks l) = s.locks l
    rw [if_neg (fun hh => hne hh.1)]
  | crash => cases h
  | crashWarm => cases h
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

theorem apply_acquire_locks (s : State) (c : Ctx) (l : Lock) (rank : Nat) :
    (Step.apply s (.lockAcquire c l rank)).locks l = some (c, rank) := by
  show (if l = l then _ else s.locks l) = _
  rw [if_pos rfl]

theorem apply_release_locks (s : State) (c : Ctx) (l : Lock) {r : Nat} (h : s.locks l = some (c, r)) :
    (Step.apply s (.lockRelease c l)).locks l = none := by
  show (if l = l ∧ (s.locks l).map Prod.fst = some c then none else s.locks l) = none
  rw [if_pos ⟨rfl, by rw [h]; rfl⟩]

theorem apply_release_locks_other (s : State) (c : Ctx) (l : Lock)
    (h : (s.locks l).map Prod.fst ≠ some c) :
    (Step.apply s (.lockRelease c l)).locks l = s.locks l := by
  show (if l = l ∧ (s.locks l).map Prod.fst = some c then none else s.locks l) = s.locks l
  rw [if_neg (fun hh => h hh.2)]

/-- A lock operation on `l` takes or releases `l`. -/
theorem isLockOp_true {l : Lock} {r : Step} (h : isLockOp l r = true) :
    (∃ c rank, r = .lockAcquire c l rank) ∨ (∃ c, r = .lockRelease c l) ∨ r = .crash ∨ r = .crashWarm := by
  cases r with
  | lockAcquire c l' rank =>
    have he : l' = l := Nat.eq_of_beq_eq_true h
    subst he
    exact Or.inl ⟨c, rank, rfl⟩
  | lockRelease c l' =>
    have he : l' = l := Nat.eq_of_beq_eq_true h
    subst he
    exact Or.inr (Or.inl ⟨c, rfl⟩)
  | crash => exact Or.inr (Or.inr (Or.inl rfl))
  | crashWarm => exact Or.inr (Or.inr (Or.inr rfl))
  | _ => cases h

/-- The holder of a lock does not change over steps that do not touch it. -/
theorem locks_stable (s₀ : State) (run : Run) (l : Lock) (m : Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ d, m + d ≤ run.length → (∀ k (hk : k < run.length), m ≤ k → k < m + d → isLockOp l run[k] = false) →
      (s₀.after (run.take (m + d))).locks l = (s₀.after (run.take m)).locks l := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro hd hnone
    have hn : m + d < run.length := by omega
    have heq : m + (d + 1) = m + d + 1 := rfl
    rw [heq, after_succ s₀ run hn, apply_locks_other _ _ (hnone (m + d) hn (by omega) (by omega)) (fun snap heq => hres snap (heq ▸ List.getElem_mem hn))]
    exact ih (by omega) fun k hk h1 h2 => hnone k hk h1 (by omega)

/-- Whoever holds a lock took it by the last operation on it. -/
theorem holder_origin (dom : Ctx → Domain) (run : Run) (l : Lock)
    (hld : LockTurns (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ c rank, ((State.empty dom dR).after (run.take n)).locks l = some (c, rank) →
      ∃ a, a < n ∧ run[a]? = some (.lockAcquire c l rank) ∧
        ∀ k (hk : k < run.length), a < k → k < n → isLockOp l run[k] = false := by
  intro n
  induction n with
  | zero =>
    intro _ c rank h
    cases h
  | succ n ih =>
    intro hn c rank h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    cases hop : isLockOp l run[n] with
    | false =>
      rw [apply_locks_other _ _ hop (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl))] at h
      obtain ⟨a, ha, hacq, hnone⟩ := ih (by omega) c rank h
      refine ⟨a, by omega, hacq, fun k hk h1 h2 => ?_⟩
      by_cases hkn : k = n
      · subst hkn
        exact hop
      · exact hnone k hk h1 (by omega)
    | true =>
      rcases isLockOp_true hop with ⟨c', rank', hr⟩ | ⟨c', hr⟩ | hr | hrw
      · rw [hr, apply_acquire_locks] at h
        cases h
        exact ⟨n, by omega, by rw [List.getElem?_eq_getElem hnl, hr], fun k hk h1 h2 => absurd h2 (by omega)⟩
      · rw [hr] at h
        have hdn := allSteps_at hld hnl
        rw [hr] at hdn
        obtain ⟨rk, hheldn⟩ := hdn
        rw [apply_release_locks _ _ _ hheldn] at h
        cases h
      · rw [hr] at h
        cases h
      · rw [hrw] at h
        cases h

/-- Of the indices below `j` from `t` on with a property, there is a last one. -/
theorem exists_last (P : Nat → Prop) (t : Nat) (ht : P t) :
    ∀ j, t < j → ∃ t', t ≤ t' ∧ t' < j ∧ P t' ∧ ∀ k, t' < k → k < j → ¬ P k := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro htj
    by_cases hj : P j ∧ t ≤ j
    · exact ⟨j, hj.2, by omega, hj.1, fun k h1 h2 => absurd h2 (by omega)⟩
    · have htj' : t < j := by
        rcases Nat.lt_or_ge t j with h | h
        · exact h
        · exact absurd ⟨(by omega : j = t) ▸ ht, by omega⟩ hj
      obtain ⟨t', h1, h2, h3, h4⟩ := ih htj'
      refine ⟨t', h1, by omega, h3, fun k hk1 hk2 => ?_⟩
      by_cases hkj : k = j
      · subst hkj
        exact fun hp => hj ⟨hp, by omega⟩
      · exact h4 k hk1 (by omega)

/-- Of the indices above `i` up to `t` with a property, there is a first one. -/
theorem exists_first (P : Nat → Prop) (i : Nat) :
    ∀ t, (∃ k, i < k ∧ k ≤ t ∧ P k) → ∃ t1, i < t1 ∧ t1 ≤ t ∧ P t1 ∧ ∀ k, i < k → k < t1 → ¬ P k := by
  intro t
  induction t with
  | zero =>
    intro ⟨k, h1, h2, _⟩
    omega
  | succ t ih =>
    intro hex
    by_cases h : ∃ k, i < k ∧ k ≤ t ∧ P k
    · obtain ⟨t1, h1, h2, h3, h4⟩ := ih h
      exact ⟨t1, h1, by omega, h3, h4⟩
    · obtain ⟨k, hk1, hk2, hk3⟩ := hex
      have hkt : k = t + 1 := by
        rcases Nat.lt_or_ge t k with hlt | hge
        · omega
        · exact absurd ⟨k, hk1, hge, hk3⟩ h
      subst hkt
      exact ⟨t + 1, hk1, Nat.le_refl _, hk3, fun k' h1 h2 hp => h ⟨k', h1, by omega, hp⟩⟩

theorem reading_lock_event {s₀ : State} {run : Run} {k : Nat} (hk : k < run.length) {e : Ev}
    (he : (readRun s₀ [] run)[k]? = some e) : e = readStep (s₀.after (run.take k)) (readRun s₀ [] (run.take k)) run[k] := by
  rw [readRun_get s₀ run k hk] at he
  exact (Option.some.inj he).symm

theorem readStep_lock_inv {s : State} {evs : List Ev} {r : Step} {l : Lock} (h : isLockOp l r = false) :
    (∀ c, readStep s evs r ≠ .lockRelease c l) ∧ ∀ c rank, readStep s evs r ≠ .lockAcquire c l rank := by
  constructor
  · intro c he
    cases r with
    | lockRelease c' l' =>
      cases he
      rw [isLockOp_rel] at h
      cases h
    | _ => cases he
  · intro c rank he
    cases r with
    | lockAcquire c' l' rank' =>
      cases he
      rw [isLockOp_acq] at h
      cases h
    | _ => cases he

/-- The reading of a step that is a lock operation. -/
theorem reading_at_step {s₀ : State} {run : Run} {k : Nat} {r : Step} (hr : run[k]? = some r) :
    (readRun s₀ [] run)[k]? = some (readStep (s₀.after (run.take k)) (readRun s₀ [] (run.take k)) r) := by
  have hk : k < run.length := (List.getElem?_eq_some_iff.mp hr).1
  rw [readRun_get s₀ run k hk]
  rw [List.getElem?_eq_getElem hk] at hr
  rw [Option.some.inj hr]

/-- In the reading of a run that keeps lock discipline, every release of a lock happens before every later
    acquisition of it. -/
theorem release_before_acquire {dom : Ctx → Domain} {run : Run} (hld : LockTurns (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) (l : Lock) (domB : Ctx → Nat) :
    ∀ N j, j < N → ∀ t c₀ c' rank, t < j → run[t]? = some (.lockRelease c₀ l) →
      run[j]? = some (.lockAcquire c' l rank) →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)) t j := by
  intro N
  induction N with
  | zero => intro j hj; omega
  | succ N ih =>
    intro j hjN t c₀ c' rank htj ht hj
    have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hj).1
    have htl : t < run.length := by omega
    have hopt : isLockOp l run[t] = true := by
      rw [List.getElem?_eq_getElem htl] at ht
      rw [Option.some.inj ht]
      exact isLockOp_rel _ _
    obtain ⟨t', htt', ht'j, hop', hlast⟩ :=
      exists_last (fun k => ∃ hk : k < run.length, isLockOp l run[k] = true) t ⟨htl, hopt⟩ j htj
    obtain ⟨ht'l, hop'⟩ := hop'
    have hstable : ((State.empty dom dR).after (run.take j)).locks l =
        ((State.empty dom dR).after (run.take (t' + 1))).locks l := by
      have := locks_stable (State.empty dom dR) run l (t' + 1) hres (j - (t' + 1)) (by omega)
        (fun k hk h1 h2 => by
          cases hb : isLockOp l run[k] with
          | false => rfl
          | true => exact absurd ⟨hk, hb⟩ (hlast k (by omega) (by omega)))
      rwa [show t' + 1 + (j - (t' + 1)) = j by omega] at this
    have hfree : ((State.empty dom dR).after (run.take j)).locks l = none := by
      have hdj := allSteps_at hld hjl
      rw [List.getElem?_eq_getElem hjl] at hj
      rw [Option.some.inj hj] at hdj
      exact hdj.1
    rw [hstable, after_succ _ run ht'l] at hfree
    rcases isLockOp_true hop' with ⟨ca, ra, hra⟩ | ⟨cr, hrr⟩ | hcr | hcrw
    · rw [hra, apply_acquire_locks] at hfree
      cases hfree
    rotate_left
    · -- the last operation on `l` before `j` is a crash at `t'`, after `t` and before `j`
      have htt : t < t' := by
        rcases Nat.eq_or_lt_of_le htt' with heq | hlt
        · subst heq
          rw [List.getElem?_eq_getElem htl, hcr] at ht
          cases ht
        · exact hlt
      have hec := reading_at_step (s₀ := State.empty dom dR) (by rw [List.getElem?_eq_getElem ht'l, hcr] :
        run[t']? = some .crash)
      have het := reading_at_step (s₀ := State.empty dom dR) ht
      have hej := reading_at_step (s₀ := State.empty dom dR) hj
      exact Hb.trans (hb_to_crash htt (by rw [het]; rfl) hec) (hb_from_crash ht'j hec (by rw [hej]; rfl))
    · have htt : t < t' := by
        rcases Nat.eq_or_lt_of_le htt' with heq | hlt
        · subst heq
          rw [List.getElem?_eq_getElem htl, hcrw] at ht
          cases ht
        · exact hlt
      have hec := reading_at_step (s₀ := State.empty dom dR) (by rw [List.getElem?_eq_getElem ht'l, hcrw] :
        run[t']? = some .crashWarm)
      have het := reading_at_step (s₀ := State.empty dom dR) ht
      have hej := reading_at_step (s₀ := State.empty dom dR) hj
      exact Hb.trans (hb_to_crashWarm htt (by rw [het]; rfl) hec) (hb_from_crashWarm ht'j hec (by rw [hej]; rfl))
    · -- the last operation on `l` before `j` is a release at `t'`, handed over to `j`
      have hhand : Hb (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)) t' j := by
        have het' := reading_at_step (s₀ := State.empty dom dR) (by rw [List.getElem?_eq_getElem ht'l, hrr] :
          run[t']? = some (.lockRelease cr l))
        have hej := reading_at_step (s₀ := State.empty dom dR) hj
        refine Hb.sw (Or.inr (Or.inl ⟨ht'j, Or.inl ⟨cr, c', l, rank, het', hej, fun k h1 h2 c'' r'' => ?_⟩⟩))
        have hkl : k < run.length := by omega
        have hnot : isLockOp l run[k] = false := by
          cases hb : isLockOp l run[k] with
          | false => rfl
          | true => exact absurd ⟨hkl, hb⟩ (hlast k h1 h2)
        have hek := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem hkl)
        obtain ⟨hrel, hacq⟩ := readStep_lock_inv
          (s := (State.empty dom dR).after (run.take k)) (evs := readRun (State.empty dom dR) [] (run.take k)) hnot
        show (readRun (State.empty dom dR) [] run)[k]? ≠ some (Ev.lockRelease c'' l) ∧
          (readRun (State.empty dom dR) [] run)[k]? ≠ some (Ev.lockAcquire c'' l r'')
        rw [hek]
        exact ⟨fun he => hrel c'' (Option.some.inj he), fun he => hacq c'' r'' (Option.some.inj he)⟩
      rcases Nat.eq_or_lt_of_le htt' with heq | hlt
      · subst heq
        exact hhand
      · -- the release at `t'` is by the holder, who acquired after `t`
        have hdt := allSteps_at hld ht'l
        rw [hrr] at hdt
        obtain ⟨rk, hheld⟩ := hdt
        obtain ⟨a, hat', hacq, hnone⟩ := holder_origin dom run l hld hres t' (by omega) cr rk hheld
        have hta : t < a := by
          rcases Nat.lt_or_ge t a with h | h
          · exact h
          · rcases Nat.eq_or_lt_of_le h with he | he
            · subst he
              rw [hacq] at ht
              cases ht
            · have htl : t < run.length := by omega
              have := hnone t htl he hlt
              rw [List.getElem?_eq_getElem htl] at ht
              rw [Option.some.inj ht] at this
              rw [isLockOp_rel] at this
              cases this
        have hta' : Hb (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)) t a :=
          ih a (by omega) t c₀ cr rk hta ht hacq
        have hpo : Hb (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)) a t' := by
          have hea := reading_at_step (s₀ := State.empty dom dR) hacq
          have het' := reading_at_step (s₀ := State.empty dom dR) (by rw [List.getElem?_eq_getElem ht'l, hrr] :
            run[t']? = some (.lockRelease cr l))
          exact Hb.po ⟨hat', _, _, hea, het', rfl, rfl, rfl⟩
        exact Hb.trans (Hb.trans hta' hpo) hhand

/-- Of two acquisitions of one lock in the reading, the first holder releases it in between, or a crash lies
    between them. -/
theorem reading_lockExclusive {dom : Ctx → Domain} {run : Run} (hld : LockTurns (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) (domB : Ctx → Nat) :
    LockExclusive (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)) := by
  have one : ∀ i j c c' l r r', i < j →
      (readRun (State.empty dom dR) [] run)[i]? = some (.lockAcquire c l r) →
      (readRun (State.empty dom dR) [] run)[j]? = some (.lockAcquire c' l r') →
      (∃ t, (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).event t = some (.lockRelease c l) ∧
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)) i t ∧
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)) t j) ∨
      (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).CrashBetween i j := by
    intro i j c c' l r r' hij hi hj
    obtain ⟨hil, hei⟩ := reading_at hi
    obtain ⟨hjl, hej⟩ := reading_at hj
    have hri : run[i] = .lockAcquire c l r := by
      cases hrun : run[i] with
      | lockAcquire a b q => rw [hrun] at hei; cases hei; rfl
      | _ => rw [hrun] at hei; cases hei
    have hrj : run[j] = .lockAcquire c' l r' := by
      cases hrun : run[j] with
      | lockAcquire a b q => rw [hrun] at hej; cases hej; rfl
      | _ => rw [hrun] at hej; cases hej
    have hfreej : ((State.empty dom dR).after (run.take j)).locks l = none := by
      have hdj := allSteps_at hld hjl
      rw [hrj] at hdj
      exact hdj.1
    have hheld : ((State.empty dom dR).after (run.take (i + 1))).locks l = some (c, r) := by
      rw [after_succ _ run hil, hri, apply_acquire_locks]
    have hex : ∃ k, i < k ∧ k ≤ j - 1 ∧ ∃ hk : k < run.length, isLockOp l run[k] = true := by
      apply Classical.byContradiction
      intro hno
      have := locks_stable (State.empty dom dR) run l (i + 1) hres (j - (i + 1)) (by omega)
        (fun k hk h1 h2 => by
          cases hb : isLockOp l run[k] with
          | false => rfl
          | true => exact absurd ⟨k, by omega, by omega, hk, hb⟩ hno)
      rw [show i + 1 + (j - (i + 1)) = j by omega, hfreej, hheld] at this
      cases this
    obtain ⟨t1, hit1, ht1j, ⟨ht1l, hop1⟩, hfirst⟩ :=
      exists_first (fun k => ∃ hk : k < run.length, isLockOp l run[k] = true) i (j - 1) hex
    have hat1 : ((State.empty dom dR).after (run.take t1)).locks l = some (c, r) := by
      have := locks_stable (State.empty dom dR) run l (i + 1) hres (t1 - (i + 1)) (by omega)
        (fun k hk h1 h2 => by
          cases hb : isLockOp l run[k] with
          | false => rfl
          | true => exact absurd ⟨hk, hb⟩ (hfirst k (by omega) (by omega)))
      rwa [show i + 1 + (t1 - (i + 1)) = t1 by omega, hheld] at this
    have hd1 := allSteps_at hld ht1l
    rcases isLockOp_true hop1 with ⟨ca, ra, hra⟩ | ⟨cr, hrr⟩ | hcr | hcrw
    · rw [hra] at hd1
      rw [hd1.1] at hat1
      cases hat1
    · rw [hrr] at hd1
      obtain ⟨rk, hh⟩ := hd1
      rw [hat1] at hh
      cases hh
      have hrel : run[t1]? = some (.lockRelease c l) := by rw [List.getElem?_eq_getElem ht1l, hrr]
      have het1 := reading_at_step (s₀ := State.empty dom dR) hrel
      refine Or.inl ⟨t1, het1, Hb.po ⟨hit1, _, _, hi, het1, rfl, rfl, rfl⟩, ?_⟩
      exact release_before_acquire hld hres l domB (j + 1) j (by omega) t1 c c' r' (by omega) hrel
        (by rw [List.getElem?_eq_getElem hjl, hrj])
    · have hec := reading_at_step (s₀ := State.empty dom dR) (by rw [List.getElem?_eq_getElem ht1l, hcr] :
        run[t1]? = some .crash)
      exact Or.inr ⟨t1, Or.inl hec, hb_to_crash hit1 (by rw [hi]; rfl) hec,
        hb_from_crash (by omega) hec (by rw [hj]; rfl)⟩
    · have hec := reading_at_step (s₀ := State.empty dom dR) (by rw [List.getElem?_eq_getElem ht1l, hcrw] :
        run[t1]? = some .crashWarm)
      exact Or.inr ⟨t1, Or.inr hec, hb_to_crashWarm hit1 (by rw [hi]; rfl) hec,
        hb_from_crashWarm (by omega) hec (by rw [hj]; rfl)⟩
  intro i j c c' l r r' hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases one i j c c' l r r' hlt hi hj with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases one j i c' c l r' r hlt hj hi with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

end Gabbro.Core.AB
