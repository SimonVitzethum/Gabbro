module

public import Core.Trusted.Proofs.AB.Inv.Snoc

/-
  How the update a read sees moves when an event is appended to the events read so far: an event that neither
  updates, persists nor crashes leaves it; an update of a word becomes the update it sees; a persist of a word
  makes the update it sees durable; a crash makes the durable update the one it sees. The value of a word in A
  and of its durable contents follow these updates (`VisInv`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The value the update at the index gives its word: the value of a write or a fault; zero for none, an
    allocation or an erasure. -/
def valueIn (evs : List Ev) : Option Nat → Nat
  | some u => match evs[u]? with
    | some (.access _ e _ _) => e.value
    | some (.fault _ v) => v
    | _ => 0
  | none => 0

/-- Every word of A holds the value of the update it sees, and its durable contents the value of its durable
    update. -/
structure VisInv (s : State) (evs : List Ev) : Prop where
  word : ∀ l, s.word l = valueIn evs (visibleUpdate evs l)
  durable : ∀ l, s.durable l = valueIn evs (durableUpdate evs l)

theorem visibleUpdate_lt {evs : List Ev} {l : Loc} {u : Nat} (h : visibleUpdate evs l = some u) : u < evs.length :=
  (lastWhere_some h).1

theorem durableUpdate_lt {evs : List Ev} {l : Loc} {u : Nat} (h : durableUpdate evs l = some u) : u < evs.length :=
  (lastWhere_some h).1

theorem valueIn_snoc {evs : List Ev} {e : Ev} {o : Option Nat} (h : ∀ u, o = some u → u < evs.length) :
    valueIn (evs ++ [e]) o = valueIn evs o := by
  cases o with
  | none => rfl
  | some u => simp only [valueIn, get_snoc_lt (h u rfl)]

theorem survivesIn_last (evs : List Ev) (e : Ev) (l : Loc) : survivesIn (evs ++ [e]) l evs.length = true := by
  apply survivesIn_iff.mpr
  right
  intro k hk huk _
  rw [length_snoc] at hk
  omega

/-- An event that neither updates the word nor crashes leaves the update the word shows. -/
theorem snoc_visible_keep {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc}
    (hu : updatesIn (evs ++ [e]) l (some e) = false) (hc : isCrash (some e) = false) :
    visibleUpdate (evs ++ [e]) l = visibleUpdate evs l := by
  rw [visibleUpdate_eq, visibleUpdate_eq, length_snoc, lastWhere_succ, get_snoc_eq, hu, Bool.false_and]
  exact lastWhere_congr fun v hv => by rw [updatesIn_snoc hcov hv, survivesIn_snoc hcov hc hv]

/-- An event that neither updates nor persists the word nor crashes leaves the updates of the word. -/
theorem snoc_neutral {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc}
    (hu : updatesIn (evs ++ [e]) l (some e) = false) (hp : persistsIn (evs ++ [e]) l (some e) = false)
    (hc : isCrash (some e) = false) :
    visibleUpdate (evs ++ [e]) l = visibleUpdate evs l ∧ durableUpdate (evs ++ [e]) l = durableUpdate evs l := by
  constructor
  · rw [visibleUpdate_eq, visibleUpdate_eq, length_snoc, lastWhere_succ, get_snoc_eq, hu, Bool.false_and]
    exact lastWhere_congr fun v hv => by rw [updatesIn_snoc hcov hv, survivesIn_snoc hcov hc hv]
  · unfold durableUpdate
    rw [length_snoc, lastWhere_succ, get_snoc_eq, hu, Bool.false_and]
    exact lastWhere_congr fun v hv => by rw [updatesIn_snoc hcov hv, persistedIn_snoc hcov hp hv]

/-- An update of the word that is no crash becomes the update the word shows. -/
theorem snoc_update_visible {evs : List Ev} {e : Ev} {l : Loc} (hu : updatesIn (evs ++ [e]) l (some e) = true) :
    visibleUpdate (evs ++ [e]) l = some evs.length := by
  rw [visibleUpdate_eq, length_snoc, lastWhere_succ, get_snoc_eq, hu, Bool.true_and, survivesIn_last]
  rfl

/-- An update that sets the word to zero is at once durable. -/
theorem snoc_zero_durable {evs : List Ev} {e : Ev} {l : Loc} (hu : updatesIn (evs ++ [e]) l (some e) = true)
    (hz : setsIn (evs ++ [e]) l (some e) = true) : durableUpdate (evs ++ [e]) l = some evs.length := by
  unfold durableUpdate
  have hp : persistedIn (evs ++ [e]) l evs.length = true := by
    apply persistedIn_iff.mpr
    left
    rw [get_snoc_eq]
    exact hz
  rw [length_snoc, lastWhere_succ, get_snoc_eq, hu, Bool.true_and, hp]
  rfl

/-- A write of the word, which persists nothing, leaves its durable update. -/
theorem snoc_write_durable {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc}
    (hz : setsIn (evs ++ [e]) l (some e) = false) (hp : persistsIn (evs ++ [e]) l (some e) = false) :
    durableUpdate (evs ++ [e]) l = durableUpdate evs l := by
  unfold durableUpdate
  have hnp : persistedIn (evs ++ [e]) l evs.length = false := by
    cases h : persistedIn (evs ++ [e]) l evs.length
    · rfl
    · rcases persistedIn_iff.mp h with hz' | ⟨p, hp1, hup, _, _⟩
      · rw [get_snoc_eq, hz] at hz'
        cases hz'
      · rw [length_snoc] at hp1
        omega
  rw [length_snoc, lastWhere_succ, get_snoc_eq, hnp, Bool.and_false]
  exact lastWhere_congr fun v hv => by rw [updatesIn_snoc hcov hv, persistedIn_snoc hcov hp hv]

/-- A persist of the word makes the update it shows its durable update. -/
theorem snoc_persist {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc}
    (hu : updatesIn (evs ++ [e]) l (some e) = false) (hp : persistsIn (evs ++ [e]) l (some e) = true)
    (hc : isCrash (some e) = false) :
    durableUpdate (evs ++ [e]) l = visibleUpdate evs l := by
  unfold durableUpdate
  rw [visibleUpdate_eq, length_snoc, lastWhere_succ, get_snoc_eq, hu, Bool.false_and]
  refine lastWhere_congr fun v hv => ?_
  rw [updatesIn_snoc hcov hv]
  congr 1
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [← survivesIn_snoc (e := e) hcov hc hv]
    exact survives_of_persisted h
  · intro h
    rw [← survivesIn_snoc (e := e) hcov hc hv] at h
    refine persisted_of_survives h (p := evs.length) (by rw [length_snoc]; omega) hv ?_
    rw [get_snoc_eq]
    exact hp

/-- After a crash every word shows its durable update. -/
theorem snoc_crash_visible {evs : List Ev} (hcov : CovInv evs) (l : Loc) :
    visibleUpdate (evs ++ [.crash]) l = durableUpdate evs l := by
  have hp : persistsIn (evs ++ [.crash]) l (some .crash) = false := rfl
  unfold durableUpdate
  rw [visibleUpdate_eq, length_snoc, lastWhere_succ, get_snoc_eq]
  have hu : updatesIn (evs ++ [.crash]) l (some .crash) = false := rfl
  rw [hu, Bool.false_and]
  refine lastWhere_congr fun v hv => ?_
  rw [updatesIn_snoc hcov hv]
  congr 1
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rcases survivesIn_iff.mp h with hz | hs
    · rw [setsIn_snoc hcov hv] at hz
      exact persistedIn_iff.mpr (Or.inl hz)
    · have hsurv : survivesIn evs l v = true := by
        apply survivesIn_iff.mpr
        right
        intro k hk huk hck
        rw [← isCrash_snoc (e := .crash) hk] at hck
        obtain ⟨p, hpk, hup, hps⟩ := hs k (by rw [length_snoc]; omega) huk hck
        exact ⟨p, hpk, hup, by rw [← persistsIn_snoc (e := .crash) hcov (by omega)]; exact hps⟩
      have hlast : isCrash (evs ++ [Ev.crash])[evs.length]? = true := by rw [get_snoc_eq]; rfl
      obtain ⟨p, hpk, hup, hps⟩ := hs evs.length (by rw [length_snoc]; omega) hv hlast
      rw [persistsIn_snoc hcov hpk] at hps
      exact persisted_of_survives hsurv hpk hup hps
  · intro h
    rw [← persistedIn_snoc (e := .crash) hcov hp hv] at h
    exact survives_of_persisted h

/-- A crash persists nothing: the durable updates stay. -/
theorem snoc_crash_durable {evs : List Ev} (hcov : CovInv evs) (l : Loc) :
    durableUpdate (evs ++ [.crash]) l = durableUpdate evs l := by
  unfold durableUpdate
  rw [length_snoc, lastWhere_succ, get_snoc_eq]
  have hu : updatesIn (evs ++ [.crash]) l (some .crash) = false := rfl
  rw [hu, Bool.false_and]
  exact lastWhere_congr fun v hv => by rw [updatesIn_snoc hcov hv, persistedIn_snoc hcov rfl hv]

end Gabbro.Core.AB
