module

public import Core.Trusted.Reading

/-
  The facts about the reading's choice of the update a read sees (`visibleUpdate`): the latest index below a
  bound that has a property (`lastWhere`), and the conditions `survivesIn` and `persistedIn` (an update is made
  durable before any crash after it) as statements about indices.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The latest index below `n` with the property `P`. -/
def lastWhere (n : Nat) (P : Nat → Bool) : Option Nat := (List.range n).reverse.find? P

theorem lastWhere_zero (P : Nat → Bool) : lastWhere 0 P = none := rfl

theorem lastWhere_succ (n : Nat) (P : Nat → Bool) :
    lastWhere (n + 1) P = if P n = true then some n else lastWhere n P := by
  unfold lastWhere
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  cases P n <;> rfl

theorem lastWhere_some {n : Nat} {P : Nat → Bool} {u : Nat} (h : lastWhere n P = some u) :
    u < n ∧ P u = true ∧ ∀ v, u < v → v < n → P v = false := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [lastWhere_succ] at h
    split at h
    · next hp =>
      cases h
      exact ⟨Nat.lt_succ_self _, hp, fun v h1 h2 => absurd h2 (by omega)⟩
    · next hp =>
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, h2, fun v hv1 hv2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv2 with hv | hv
      · exact h3 v hv1 hv
      · rw [hv]
        cases hpn : P n
        · rfl
        · exact absurd hpn hp

theorem lastWhere_none {n : Nat} {P : Nat → Bool} (h : lastWhere n P = none) : ∀ v, v < n → P v = false := by
  induction n with
  | zero => exact fun v hv => absurd hv (Nat.not_lt_zero v)
  | succ n ih =>
    rw [lastWhere_succ] at h
    split at h
    · cases h
    · next hp =>
      intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
      · exact ih h v hv
      · rw [hv]
        cases hpn : P n
        · rfl
        · exact absurd hpn hp

theorem lastWhere_of {n : Nat} {P : Nat → Bool} {a : Nat} (ha : a < n) (hp : P a = true)
    (hno : ∀ v, a < v → v < n → P v = false) : lastWhere n P = some a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lastWhere_succ]
    by_cases han : a = n
    · subst han
      exact if_pos hp
    · rw [if_neg (by rw [hno n (by omega) (by omega)]; exact Bool.false_ne_true)]
      exact ih (by omega) fun v h1 h2 => hno v h1 (by omega)

theorem lastWhere_congr {n : Nat} {P Q : Nat → Bool} (h : ∀ v, v < n → P v = Q v) : lastWhere n P = lastWhere n Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lastWhere_succ, lastWhere_succ, h n (Nat.lt_succ_self n), ih fun v hv => h v (by omega)]

/-- The event at `u` updates the word `l` as the reading counts it under the durable region `dur`: it updates
    `l` and is no creation of the durable cell that keeps its contents. -/
def effIn (dur : Option (Nat × Nat)) (evs : List Ev) (l : Loc) (u : Nat) : Bool :=
  (updatesIn evs l u || drainedAt evs l u) && !keepsIn dur evs u

theorem visibleUpdate_eq (dur : Option (Nat × Nat)) (evs : List Ev) (l : Loc) {p : Bytes} :
    visibleUpdate dur evs l p =
      lastWhere evs.length fun u => effIn dur evs l u && survivesIn evs l u && meetsIn p evs[u]? := rfl

/-- The update at `u` of the word `l` is made durable after the events read so far: it set the word to zero, or
    a persist of the word after it came before any crash after it. -/
def persistedIn (evs : List Ev) (l : Loc) (u : Nat) : Bool :=
  setsIn evs l u ||
    (List.range evs.length).any fun p => decide (u < p) && persistsIn evs l evs[p]? &&
      (List.range p).all fun k => !(decide (u < k) && isCrash evs[k]?)

/-- The update whose value the durable contents of the bytes `p` of the word `l` hold after the events read so far. -/
def durableUpdate (dur : Option (Nat × Nat)) (evs : List Ev) (l : Loc) (p : Bytes := {}) : Option Nat :=
  lastWhere evs.length fun u => effIn dur evs l u && persistedIn evs l u && meetsIn p evs[u]?

theorem survivesIn_iff {evs : List Ev} {l : Loc} {u : Nat} :
    survivesIn evs l u = true ↔ setsIn evs l u = true ∨
      ∀ k, k < evs.length → u < k → isCrash evs[k]? = true →
        ∃ p, p < k ∧ u < p ∧ persistsIn evs l evs[p]? = true := by
  unfold survivesIn
  rw [Bool.or_eq_true, List.all_eq_true]
  apply or_congr Iff.rfl
  constructor
  · intro h k hk huk hc
    have h1 := h k (List.mem_range.mpr hk)
    rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · rw [decide_eq_true huk, hc] at h1
      cases h1
    · obtain ⟨p, hp, hp2⟩ := List.any_eq_true.mp h1
      rw [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact ⟨p, List.mem_range.mp hp, hp2.1, hp2.2⟩
  · intro h k hk
    rw [Bool.or_eq_true]
    by_cases hc : u < k ∧ isCrash evs[k]? = true
    · obtain ⟨p, hpk, hup, hps⟩ := h k (List.mem_range.mp hk) hc.1 hc.2
      right
      refine List.any_eq_true.mpr ⟨p, List.mem_range.mpr hpk, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hup, hps⟩
    · left
      cases hd : decide (u < k) <;> cases hcr : isCrash evs[k]?
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨decide_eq_true_iff.mp hd, hcr⟩ hc

/-- No crash lies strictly between `u` and `p` among the events read so far. -/
def NoCrashIn (evs : List Ev) (u p : Nat) : Prop := ∀ k, u < k → k < p → isCrash evs[k]? = false

theorem persistedIn_iff {evs : List Ev} {l : Loc} {u : Nat} :
    persistedIn evs l u = true ↔ setsIn evs l u = true ∨
      ∃ p, p < evs.length ∧ u < p ∧ persistsIn evs l evs[p]? = true ∧ NoCrashIn evs u p := by
  unfold persistedIn
  rw [Bool.or_eq_true]
  apply or_congr Iff.rfl
  constructor
  · intro h
    obtain ⟨p, hp, hp2⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp2
    refine ⟨p, List.mem_range.mp hp, hp2.1.1, hp2.1.2, fun k huk hkp => ?_⟩
    have hk := hp2.2 k (List.mem_range.mpr hkp)
    rw [decide_eq_true huk, Bool.true_and, Bool.not_eq_true'] at hk
    exact hk
  · rintro ⟨p, hp, hup, hps, hno⟩
    refine List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hup, hps⟩, fun k hk => ?_⟩
    have hkp := List.mem_range.mp hk
    cases hd : decide (u < k)
    · rfl
    · rw [hno k (decide_eq_true_iff.mp hd) hkp]
      rfl

/-- Of an update that survives, every crash after it comes after a persist of the word after it with no crash
    between the update and that persist. -/
theorem survives_first {evs : List Ev} {l : Loc} {u : Nat}
    (h : ∀ k, k < evs.length → u < k → isCrash evs[k]? = true → ∃ p, p < k ∧ u < p ∧ persistsIn evs l evs[p]? = true) :
    ∀ k, k < evs.length → u < k → isCrash evs[k]? = true →
      ∃ p, p < k ∧ u < p ∧ persistsIn evs l evs[p]? = true ∧ NoCrashIn evs u p := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk huk hc
    obtain ⟨p, hpk, hup, hps⟩ := h k hk huk hc
    by_cases hno : NoCrashIn evs u p
    · exact ⟨p, hpk, hup, hps, hno⟩
    · have : ∃ k0, u < k0 ∧ k0 < p ∧ isCrash evs[k0]? = true := by
        apply Classical.byContradiction
        intro hne
        apply hno
        intro k0 h1 h2
        cases hk0 : isCrash evs[k0]?
        · rfl
        · exact absurd ⟨k0, h1, h2, hk0⟩ hne
      obtain ⟨k0, h1, h2, h3⟩ := this
      obtain ⟨p', hp'k0, hup', hps', hno'⟩ := ih k0 (by omega) (by omega) h1 h3
      exact ⟨p', by omega, hup', hps', hno'⟩

/-- An update that survives and has a persist of its word after it is made durable. -/
theorem persisted_of_survives {evs : List Ev} {l : Loc} {u : Nat} (hs : survivesIn evs l u = true)
    {p : Nat} (hp : p < evs.length) (hup : u < p) (hps : persistsIn evs l evs[p]? = true) :
    persistedIn evs l u = true := by
  rcases survivesIn_iff.mp hs with hz | hs
  · exact persistedIn_iff.mpr (Or.inl hz)
  · apply persistedIn_iff.mpr
    right
    by_cases hno : NoCrashIn evs u p
    · exact ⟨p, hp, hup, hps, hno⟩
    · have : ∃ k0, u < k0 ∧ k0 < p ∧ isCrash evs[k0]? = true := by
        apply Classical.byContradiction
        intro hne
        apply hno
        intro k0 h1 h2
        cases hk0 : isCrash evs[k0]?
        · rfl
        · exact absurd ⟨k0, h1, h2, hk0⟩ hne
      obtain ⟨k0, h1, h2, h3⟩ := this
      obtain ⟨p', hp'k0, hup', hps', hno'⟩ := survives_first hs k0 (by omega) h1 h3
      exact ⟨p', by omega, hup', hps', hno'⟩

/-- A durable update survives. -/
theorem survives_of_persisted {evs : List Ev} {l : Loc} {u : Nat} (h : persistedIn evs l u = true) :
    survivesIn evs l u = true := by
  rcases persistedIn_iff.mp h with hz | ⟨p, hp, hup, hps, hno⟩
  · exact survivesIn_iff.mpr (Or.inl hz)
  · apply survivesIn_iff.mpr
    right
    intro k hk huk hc
    refine ⟨p, ?_, hup, hps⟩
    apply Classical.byContradiction
    intro hpk
    by_cases hkp : k = p
    · subst hkp
      have : persistsIn evs l evs[k]? = false := by
        cases he : evs[k]? with
        | none => rfl
        | some e => cases e <;> first | rfl | (rw [he] at hc; cases hc)
      rw [this] at hps
      cases hps
    · rw [hno k huk (by omega)] at hc
      cases hc

end Gabbro.Core.AB
