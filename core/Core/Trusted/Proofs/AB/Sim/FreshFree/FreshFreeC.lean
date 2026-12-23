module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Mathlib.Data.List.Induction
public import Core.Trusted.Proofs.AB.Runtime.Cover
public import Core.Trusted.Proofs.AB.Sim.Base
public import Core.Trusted.Proofs.AB.Sim.FreshFreeB


/-!
  Unwritten fresh content agrees on A and B: a word is in `State.freshFree` after a run exactly
  when the reading of the run has it unwritten fresh (`Execution.FreshIn`), and a device write is
  pending exactly when a qualifying device write stands un-drained. Both are proved by induction
  on the run from the empty start, appending one step at a time. The transport lemmas say the
  index-bounded predicates (`KeepsAt`, `Updates`, `FreshIn`) only read the events below their
  index, so they agree on a list and on any pointwise-equal prefix of it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A device write for `l` stands pending among the first `n` events: written, not yet drained,
    crashed or reset away. -/
def PendingAt (evs : List Ev) (n l : Nat) : Prop :=
  ∃ w', w' < n ∧ (∃ hh ee, evs[w']? = some (.devWrite hh ee) ∧ ee.kind.writes = true ∧ ee.loc = l ∧
    ∀ k, w' < k → k < n → evs[k]? ≠ some (.drainDev l) ∧ evs[k]? ≠ some .crash ∧
      (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
      ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨ ¬(h' = hh ∧ e' = ee) ∨
        identAlive (fun j => evs[j]?) l hh ee w' (k + 1) = true)

/-- Pendingness over an appended event. -/
theorem pending_append {pre : List Ev} {e : Ev} {l : Nat} :
    PendingAt (pre ++ [e]) (pre.length + 1) l ↔
    (∃ w' hh ee, w' < pre.length ∧ pre[w']? = some (.devWrite hh ee) ∧ ee.kind.writes = true ∧ ee.loc = l ∧
      (∀ k, w' < k → k < pre.length → pre[k]? ≠ some (.drainDev l) ∧ pre[k]? ≠ some .crash ∧
        (∀ d, pre[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e' v, pre[k]? ≠ some (.drainDevTo h' e' v) ∨ ¬(h' = hh ∧ e' = ee) ∨
          identAlive (fun j => pre[j]?) l hh ee w' (k + 1) = true) ∧
      e ≠ .drainDev l ∧ e ≠ .crash ∧ (∀ d, e ≠ .resetDev d) ∧
      ∀ h' e' v, e ≠ .drainDevTo h' e' v ∨ ¬(h' = hh ∧ e' = ee) ∨
        identAlive (fun j => (pre ++ [e])[j]?) l hh ee w' (pre.length + 1) = true) ∨
    (∃ hh ee, e = .devWrite hh ee ∧ ee.kind.writes = true ∧ ee.loc = l) := by
  have hpt : ∀ a, a < pre.length → (pre ++ [e])[a]? = pre[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (pre ++ [e])[pre.length]? = some e := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  unfold PendingAt
  constructor
  · rintro ⟨w', hw', ⟨hh, ee, hev, hw2, hl, hclear⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with hlt | rfl
    · left
      refine ⟨w', hh, ee, hlt, by rwa [hpt w' hlt] at hev, hw2, hl, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3, h4⟩ := hclear k hk1 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rwa [hpt k hk2] at h1
        · rwa [hpt k hk2] at h2
        · intro d
          have := h3 d
          rwa [hpt k hk2] at this
        · intro h' e' v'
          rcases h4 h' e' v' with hh1 | hh1 | hh1
          · exact Or.inl (fun hkEv => hh1 (by rw [← hpt k hk2] at hkEv; exact hkEv))
          · exact Or.inr (Or.inl hh1)
          · refine Or.inr (Or.inr ?_)
            unfold identAlive at hh1 ⊢
            rw [identState_congr (f := fun j_1 => pre[j_1]?) (g := fun j_1 => (pre ++ [e])[j_1]?)
              (fun j hj => (hpt j (by omega)).symm)]
            exact hh1
      · intro h
        exact (hclear pre.length hlt (by omega)).1 (by rw [hevlen]; exact congrArg some h)
      · intro h
        exact (hclear pre.length hlt (by omega)).2.1 (by rw [hevlen]; exact congrArg some h)
      · intro d h
        exact (hclear pre.length hlt (by omega)).2.2.1 d (by rw [hevlen]; exact congrArg some h)
      · intro h' e' v'
        rcases (hclear pre.length hlt (by omega)).2.2.2 h' e' v' with hh1 | hh1 | hh1
        · exact Or.inl (fun hh => hh1 (by rw [hevlen]; exact congrArg some hh))
        · exact Or.inr (Or.inl hh1)
        · exact Or.inr (Or.inr hh1)
    · right
      rw [hevlen] at hev
      exact ⟨hh, ee, Option.some.inj hev, hw2, hl⟩
  · rintro (⟨w', hh, ee, hw', hev, hw2, hl, hclear, hne1, hne2, hne3, hne4⟩ | ⟨hh, ee, rfl, hw2, hl⟩)
    · refine ⟨w', by omega, ⟨hh, ee, by rw [hpt w' hw']; exact hev, hw2, hl, ?_⟩⟩
      intro k hk1 hk2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
      · obtain ⟨h1, h2, h3, h4⟩ := hclear k hk1 hlt
        refine ⟨?_, ?_, ?_, ?_⟩
        · rwa [← hpt k hlt] at h1
        · rwa [← hpt k hlt] at h2
        · intro d
          have := h3 d
          rwa [← hpt k hlt] at this
        · intro h' e' v'
          rcases h4 h' e' v' with hh1 | hh1 | hh1
          · exact Or.inl (fun hkEv => hh1 (by rw [hpt k hlt] at hkEv; exact hkEv))
          · exact Or.inr (Or.inl hh1)
          · refine Or.inr (Or.inr ?_)
            unfold identAlive at hh1 ⊢
            rw [identState_congr (f := fun j_1 => (pre ++ [e])[j_1]?) (g := fun j_1 => pre[j_1]?)
              (fun j hj => hpt j (by omega))]
            exact hh1
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hevlen]
          exact fun h => hne1 (Option.some.inj h)
        · rw [hevlen]
          exact fun h => hne2 (Option.some.inj h)
        · intro d
          rw [hevlen]
          exact fun h => hne3 d (Option.some.inj h)
        · intro h' e' v'
          rw [hevlen]
          rcases hne4 h' e' v' with hh3 | hh3 | hh3
          · exact Or.inl (fun hh2 => hh3 (Option.some.inj hh2))
          · exact Or.inr (Or.inl hh3)
          · exact Or.inr (Or.inr hh3)
    · refine ⟨pre.length, by omega, ⟨hh, ee, hevlen, hw2, hl, ?_⟩⟩
      intro k hk1 hk2
      omega

/-- A partial reset at the end zeroes a word exactly when the reset's zeroing reaches it. -/
theorem resetsAt_append {pre : List Ev} {domB : Ctx → Nat} {dur : Option (Nat × Nat)} {d l : Nat} :
    (Execution.ofList (pre ++ [.resetDev d]) domB dur (ua0 := ua)).ResetsAt pre.length l ↔
    resetZeroes pre d l pre.length = true := by
  have hevlen : (Execution.ofList (pre ++ [.resetDev d]) domB dur (ua0 := ua)).event pre.length =
      some (.resetDev d) := by
    show (pre ++ [.resetDev d])[pre.length]? = some (.resetDev d)
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  have hpt : ∀ a, a < pre.length → (pre ++ [.resetDev d])[a]? = pre[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  unfold resetZeroes
  constructor
  · rintro ⟨d', a, c, base, size, gen, owner, label, kind, purpose, hevU, hcdeq, hb1, hb2, hcr, hau, hno⟩
    have hd' : d' = d := by
      rw [hevlen] at hevU
      injection Option.some.inj hevU with hdd
      exact hdd.symm
    apply List.any_eq_true.mpr
    refine ⟨base, List.mem_range.mpr (by omega), ?_⟩
    have hlast : lastCreationAt pre base pre.length = some (c, size) := by
      apply lastCreationAt_stable hau
      · unfold lastCreationAt
        rcases hcr with ⟨du, ly, shp, hea⟩ | ⟨du, ly, shp, cv, hea⟩
        · have hea' : pre[a]? = some (.alloc c base size gen owner label kind purpose du ly shp) := by
            rw [← hpt a hau]
            exact hea
          simp only [hea', allocAt, allocKey, ↓reduceIte]
        · have hea' : pre[a]? = some (.allocFresh c base size gen owner label kind purpose du ly shp cv) := by
            rw [← hpt a hau]
            exact hea
          simp only [hea', allocAt, allocKey, ↓reduceIte]
      · intro i hi1 hi2 c' sz' g' o' l' k' p' d' y' q'
        obtain ⟨h5, h6⟩ := hno i c' sz' g' o' l' k' p' d' y' q' hi1 hi2
        refine ⟨fun hev' => h5 ?_, fun content' hev' => h6 content' ?_⟩ <;>
          · show (pre ++ [.resetDev d])[i]? = _
            rw [hpt i (by omega)]
            exact hev'
    rw [hlast]
    rw [hd'] at hcdeq
    simp only [hcdeq, hb2, Bool.and_eq_true, decide_eq_true_eq] <;> exact ⟨True.intro, True.intro⟩
  · intro h
    obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp h
    have hb1 : b ≤ l := by
      have := List.mem_range.mp hbmem
      omega
    cases hl : lastCreationAt pre b pre.length with
    | none =>
      rw [hl] at hb
      cases hb
    | some p =>
      obtain ⟨c, size⟩ := p
      rw [hl] at hb
      have hb' : (decide (c = d) && decide (l < b + size)) = true := hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
      obtain ⟨a, hau, -, hcr, hno⟩ := lastCreationAt_spec hl
      rcases hcr with ⟨g', o', l', k', p', du, ly, shp, hea⟩ | ⟨g', o', l', k', p', du, ly, shp, cv', hea⟩
      · refine ⟨d, a, c, b, size, g', o', l', k', p', hevlen, hb'.1, hb1, hb'.2,
          Or.inl ⟨du, ly, shp, by
            show (pre ++ [.resetDev d])[a]? =
              some (.alloc c b size g' o' l' k' p' du ly shp)
            rw [hpt a hau]
            exact hea⟩, hau, ?_⟩
        intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
        obtain ⟨h5, h6⟩ := hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q''
        refine ⟨fun hev' => h5 (by
          show pre[a']? = some (.alloc c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'')
          rw [← hpt a' (by omega)]
          exact hev'), fun content' hev' => h6 content' (by
          show pre[a']? = some (.allocFresh c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'' content')
          rw [← hpt a' (by omega)]
          exact hev')⟩
      · refine ⟨d, a, c, b, size, g', o', l', k', p', hevlen, hb'.1, hb1, hb'.2,
          Or.inr ⟨du, ly, shp, cv', by
            show (pre ++ [.resetDev d])[a]? =
              some (.allocFresh c b size g' o' l' k' p' du ly shp cv')
            rw [hpt a hau]
            exact hea⟩, hau, ?_⟩
        intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
        obtain ⟨h5, h6⟩ := hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q''
        refine ⟨fun hev' => h5 (by
          show pre[a']? = some (.alloc c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'')
          rw [← hpt a' (by omega)]
          exact hev'), fun content' hev' => h6 content' (by
          show pre[a']? = some (.allocFresh c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'' content')
          rw [← hpt a' (by omega)]
          exact hev')⟩

end Gabbro.Core.AB
