module

public import Core.Trusted.Proofs.AB.Agree.Protocol
public import Core.Trusted.Proofs.AB.StepHbFree

/-
  A's happens-before on the steps of a run is part of B's happens-before on its reading. Program order is
  program order, since a faithful step is read as an event of its context, and every synchronisation edge of
  A is an edge of B: a free hands its memory to an allocation that overlaps the cell its last allocation at
  that base created, which is the cell of the freed handle in a memory-safe run, and an acquiring read sees a
  releasing write when no step between them can change what it sees, which is the update B finds visible.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- In a reversed range, the first index with a property is the largest one. -/
theorem find_rev_range {p : Nat → Bool} :
    ∀ n i, i < n → p i = true → (∀ k, i < k → k < n → p k = false) → (List.range n).reverse.find? p = some i := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i hi hp hk
    rw [List.range_succ, List.reverse_append]
    show List.find? p (n :: (List.range n).reverse) = some i
    rw [List.find?_cons]
    rcases Nat.lt_or_ge i n with hlt | hge
    · rw [hk n hlt (by omega)]
      exact ih i hlt hp fun k h1 h2 => hk k h1 (by omega)
    · have hin : i = n := by omega
      subst hin
      rw [hp]

theorem isCrash_read (s : State) (evs : List Ev) :
    ∀ r : Step, r ≠ .crash ∧ r ≠ .crashWarm → isCrash (some (readStep s evs r)) = false := by
  intro r hr
  cases r with
  | crash => exact absurd rfl hr.1
  | crashWarm => exact absurd rfl hr.2
  | _ => rfl

/-- A step that cannot change what a read of the bytes `p` of `l` sees is read as an event that does not update `l`, or
    updates other bytes. -/
theorem updatesIn_read (s : State) (evs' evs : List Ev) (l : Loc) (p : Bytes) (u : Nat) :
    ∀ r : Step, r.blocksRead l p = false → evs[u]? = some (readStep s evs' r) → updatesIn evs l u = false ∨
      meetsIn p evs[u]? = false := by
  intro r h hev
  cases hm : meetsIn p evs[u]? with
  | false => exact .inr rfl
  | true =>
  refine .inl ?_
  rw [hev] at hm
  unfold updatesIn setsIn zeroesIn faultsIn undWritesIn
  rw [hev]
  cases r with
  | access c via ev a d =>
    replace h : (ev.kind.writes && decide (ev.loc = l) && ev.part.meets p) = false := h
    rw [show ev.part.meets p = true from hm, Bool.and_true] at h
    exact h
  | alloc c base size label kind purpose dur layout exec shp =>
    show ((decide (base ≤ l) && decide (l < base + size)) || false || false) = false
    rw [show (decide (base ≤ l) && decide (l < base + size)) = false from h]
    rfl
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    show ((decide (base ≤ l) && decide (l < base + size)) || false || false) = false
    rw [show (decide (base ≤ l) && decide (l < base + size)) = false from h]
    rfl
  | resetDev d => cases h
  | erase c via =>
    show (coversIn evs (toHandle via) l || false || false) = false
    have hnle : ¬ via.loc ≤ l := fun hle => by
      have h' : decide (via.loc ≤ l) = false := h
      rw [decide_eq_true hle] at h'
      cases h'
    unfold coversIn
    cases cellSizeIn evs (toHandle via) with
    | none => rfl
    | some size =>
      show ((decide (via.loc ≤ l) && decide (l < via.loc + size)) || false || false) = false
      rw [decide_eq_false hnle]
      rfl
  | fault l' v =>
    show (false || decide (l' = l) || false) = false
    rw [show decide (l' = l) = false from h]
    rfl
  | undWrite l' v =>
    show (false || decide (l' = l)) = false
    rw [show decide (l' = l) = false from h]
    rfl
  | crash => cases h
  | _ => rfl

/-- A step that does not block reads of `l` is no drain of `l` in the reading: the event it is
    read as at `k` is not a drain of `l` that a device write feeds. -/
theorem drainedAt_read {dom : Ctx → Domain} {run : Run} {j k : Nat} {l : Loc} {p : Bytes}
    (hk : k < run.length) (hj : k < j) (hjlen : j ≤ run.length)
    (hblk : (run[k]).blocksRead l p = false) :
    drainedAt (readRun (State.empty dom dR) [] (run.take j)) l k = false := by
  have hget : (readRun (State.empty dom dR) [] (run.take j))[k]? =
      some (readStep ((State.empty dom dR).after (run.take k))
        (readRun (State.empty dom dR) [] (run.take k)) run[k]) := by
    rw [← reading_get_prefix _ run hj hjlen, readRun_get _ run k hk]
  unfold drainedAt
  rw [hget]
  cases hr : run[k] with
  | drainDev l' =>
    have hdec : decide (l' = l) = false := by
      rw [hr] at hblk
      exact hblk
    simp only [readStep, hdec, Bool.false_and]
  | drainDevTo c via ev v =>
    have hdec : decide (ev.loc = l) = false := by
      rw [hr] at hblk
      exact hblk
    simp only [readStep, hdec, Bool.and_false, Bool.false_and]
  | _ => rfl

/-- The update a read sees in the reading is a write no step before the read can hide. -/
theorem visible_read {dom : Ctx → Domain} {run : Run} {i j : Nat} (hij : i < j) (hj : j ≤ run.length)
    {c1 : Ctx} {v1 : Cap} {e1 : Event} {a1 : Option Msg} {d1 : Nat} (hI : run[i]? = some (.access c1 v1 e1 a1 d1))
    (hw : e1.kind.writes = true)
    {p : Bytes} (hpart : e1.part.meets p = true)
    (hblk : ∀ k, i < k → k < j → ∀ st, run[k]? = some st → st.blocksRead e1.loc p = false) :
    visibleUpdate ((State.empty dom dR).after (run.take j)).durRegion (readRun (State.empty dom dR) [] (run.take j))
      e1.loc p = some i := by
  have hlen := readRun_take_length (State.empty dom dR) run hj
  have hget : ∀ k (hkl : k < run.length), k < j → (readRun (State.empty dom dR) [] (run.take j))[k]? =
      some (readStep ((State.empty dom dR).after (run.take k)) (readRun (State.empty dom dR) [] (run.take k)) run[k]) := by
    intro k hkl hk
    rw [← reading_get_prefix _ run hk hj, readRun_get _ run k hkl]
  have hil : i < run.length := by omega
  have hri : run[i] = .access c1 v1 e1 a1 d1 := by
    rw [List.getElem?_eq_getElem hil] at hI
    exact Option.some.inj hI
  unfold visibleUpdate
  rw [hlen]
  refine find_rev_range j i hij ?_ fun k h1 h2 => ?_
  · rw [Bool.and_eq_true]
    refine ⟨?_, by rw [hget i hil hij, hri]; exact hpart⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · unfold updatesIn drainedAt
        rw [hget i hil hij]
        simp only [hri]
        rw [Bool.or_eq_true]
        left
        show (e1.kind.writes && decide (e1.loc = e1.loc)) = true
        rw [hw, decide_eq_true rfl]
        rfl
      · rw [Bool.not_eq_true']
        exact keepsIn_none_of (by rw [hget i hil hij, hri]; rfl)
    · unfold survivesIn
      rw [Bool.or_eq_true]
      right
      rw [List.all_eq_true]
      intro k hk
      rw [List.mem_range, hlen] at hk
      by_cases hik : i < k
      · have hkl : k < run.length := by omega
        have hb := hblk k hik hk run[k] (List.getElem?_eq_getElem hkl)
        have hnc : run[k] ≠ .crash := fun hc => by rw [hc] at hb; cases hb
        have hncw : run[k] ≠ .crashWarm := fun hc => by rw [hc] at hb; cases hb
        rw [hget k hkl hk, isCrash_read _ _ _ ⟨hnc, hncw⟩]
        cases decide (i < k) <;> rfl
      · rw [decide_eq_false hik]
        rfl
  · have hkl : k < run.length := by omega
    have hb := hblk k h1 h2 run[k] (List.getElem?_eq_getElem hkl)
    rcases updatesIn_read _ _ _ _ p _ run[k] hb (hget k hkl h2) with h3 | h3
    · rw [h3, drainedAt_read hkl h2 hj hb]
      rfl
    · rw [h3, Bool.and_false]

theorem ctx_of_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} (h : run[k]? = some r) :
    (readStep ((State.empty dom dR).after (run.take k)) (readRun (State.empty dom dR) [] (run.take k)) r).ctx = r.ctx := by
  obtain ⟨hk, hr⟩ := List.getElem?_eq_some_iff.mp h
  have hf := allSteps_at (hR.guar.faithful hR.coh) hk
  rw [hr] at hf
  exact readStep_ctx hf

/-- No spawn of `ctx` before `j` in a run stays none in its reading. -/
theorem no_spawn_read {dom : Ctx → Domain} {run : Run} {ctx j : Nat}
    (hno : ∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ ctx d)) :
    ¬ ∃ s c₀ d, s < j ∧ (readX dom dR ua run).event s = some (.spawn c₀ ctx d) := by
  rintro ⟨s, c₀, d, hsj, hev⟩
  obtain ⟨hslen, hstep⟩ := reading_at (s₀ := State.empty dom dR)
    (hev : (readRun (State.empty dom dR) [] run)[s]? = some (.spawn c₀ ctx d))
  have hr : run[s] = .spawn c₀ ctx d := readStep_spawn hstep.symm
  exact hno s hsj c₀ d (by rw [List.getElem?_eq_getElem hslen, hr])

end Gabbro.Core.AB
