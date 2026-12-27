module

public import Core.Trusted.Proofs.AB.Inv.VisStep
public import Core.Trusted.Proofs.AB.Inv.VisStep2
public import Core.Trusted.Proofs.AB.Inv.Cells
public import Core.Trusted.Proofs.AB.Inv.SegmentNext

/-
  Along a memory-safe run of A, crashes included, every word holds the value of the update the reading shows
  for it and its durable contents the value of its durable update (`vis_run`): an erasure or persist goes through
  a usable handle, whose cell was created by the one allocation of its base and generation in the reading, so its
  extent there is the extent A uses.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The size of a cell from its one allocation among the events. -/
theorem cellSizeIn_of_unique {h : Handle} {sz : Nat} :
    ∀ (evs : List Ev) (a : Nat) (c o lb pu du : Nat) (k : CellKind) (ly : (Nat → Option (Nat × Nat))),
      (evs[a]? = some (.alloc c h.base sz h.gen o lb k pu du ly shp) ∨
        ∃ content, evs[a]? = some (.allocFresh c h.base sz h.gen o lb k pu du ly shp content)) →
      (∀ i c' sz' o' lb' k' pu' du' ly' shp, (evs[i]? = some (.alloc c' h.base sz' h.gen o' lb' k' pu' du' ly' shp) ∨
        ∃ content, evs[i]? = some (.allocFresh c' h.base sz' h.gen o' lb' k' pu' du' ly' shp content)) → i = a) →
      cellSizeIn evs h = some sz := by
  intro evs
  induction evs with
  | nil => intro a _ _ _ _ _ _ _ ha; rcases ha with h | ⟨cv, h⟩ <;> cases h
  | cons x xs ih =>
    intro a c o lb pu du k ly ha huniq
    unfold cellSizeIn
    rw [List.findSome?_cons]
    cases a with
    | zero =>
      rcases ha with hev | ⟨cv, hev⟩
      · have hx : x = .alloc c h.base sz h.gen o lb k pu du ly shp := Option.some.inj hev
        subst hx
        have hs : allocSize h (.alloc c h.base sz h.gen o lb k pu du ly shp) = some sz := if_pos ⟨rfl, rfl⟩
        rw [hs]
      · have hx : x = .allocFresh c h.base sz h.gen o lb k pu du ly shp cv := Option.some.inj hev
        subst hx
        have hs : allocSize h (.allocFresh c h.base sz h.gen o lb k pu du ly shp cv) = some sz := if_pos ⟨rfl, rfl⟩
        rw [hs]
    | succ a =>
      have hx : allocSize h x = none := by
        cases x with
        | alloc c' b' s' g' o' l' k' p' d' y' shp =>
          show (if b' = h.base ∧ g' = h.gen then some s' else none) = none
          rw [if_neg]
          rintro ⟨hb, hg⟩
          subst hb hg
          exact absurd (huniq 0 c' s' o' l' k' p' d' y' shp (Or.inl rfl)) (by omega)
        | allocFresh c' b' s' g' o' l' k' p' d' y' shp' content =>
          show (if b' = h.base ∧ g' = h.gen then some s' else none) = none
          rw [if_neg]
          rintro ⟨hb, hg⟩
          subst hb hg
          exact absurd (huniq 0 c' s' o' l' k' p' d' y' shp' (Or.inr ⟨content, rfl⟩)) (by omega)
        | _ => rfl
      rw [hx]
      exact ih a c o lb pu du k ly ha fun i c' sz' o' lb' k' pu' du' ly' shp hi =>
        by have := huniq (i + 1) c' sz' o' lb' k' pu' du' ly' shp hi; omega

/-- The extent of the cell of a usable handle among the events read so far is the extent A uses. -/
theorem cellSize_usable (dom : Ctx → Domain) (run : Run) {n : Nat} (hn : n ≤ run.length)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {c : Ctx} {via : Cap}
    (hu : Usable ((State.empty dom dR).after (run.take n)) c via ∨
      Reclaims ((State.empty dom dR).after (run.take n)) via) :
    cellSizeIn (readRun (State.empty dom dR) [] (run.take n)) (toHandle via) =
      some (capSize ((State.empty dom dR).after (run.take n)) via) := by
  obtain ⟨cell, hcell, hgen⟩ := erasable_cell hu
  obtain ⟨a, c', o, k, p, du, shp, han, ha⟩ := cells_created dom run hres n hn via.loc cell hcell
  have hcap : capSize ((State.empty dom dR).after (run.take n)) via = cell.size := by
    unfold capSize
    rw [hcell]
    rfl
  rw [hcap]
  rcases ha with ha | ⟨cv, ha⟩
  · have ha' : (readRun (State.empty dom dR) [] (run.take n))[a]? =
        some (.alloc c' (toHandle via).base cell.size (toHandle via).gen o cell.label k p du cell.layout shp) := by
      rw [← reading_get_prefix (State.empty dom dR) run han hn, ha, ← hgen]
      rfl
    refine cellSizeIn_of_unique _ a c' o cell.label p du k cell.layout (Or.inl ha') fun i c₂ sz' o' lb' k' pu' du' ly' shp' hi => ?_
    rcases hi with hi | ⟨cv2, hi⟩
    · have hil : i < n := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        rwa [readRun_take_length (State.empty dom dR) run hn] at this
      rw [← reading_get_prefix (State.empty dom dR) run hil hn] at hi
      by_cases hia : i = a
      · exact hia
      · exact (reading_freshGen (dR := dR) (ua := fun _ => 0) (State.empty dom dR) run dom hres i a c₂ c' via.loc sz' cell.size via.gen o' o lb' cell.label
          k' k pu' p du' du ly' cell.layout shp' shp (fun _ => 0) (fun _ => 0) hia (Or.inl hi)
          (Or.inl (by show (readRun (State.empty dom dR) [] run)[a]? = _; rw [ha, hgen]))).elim
    · have hil : i < n := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        rwa [readRun_take_length (State.empty dom dR) run hn] at this
      rw [← reading_get_prefix (State.empty dom dR) run hil hn] at hi
      by_cases hia : i = a
      · exact hia
      · exact (reading_freshGenG (dR := dR) (ua := fun _ => 0) (State.empty dom dR) run dom hres i a c₂ c' via.loc sz' cell.size via.gen o' o lb' cell.label
          k' k pu' p du' du ly' cell.layout shp' shp cv2 (fun _ => 0) hia (Or.inr hi)
          (by have h2 := ha; rw [← hgen] at h2; exact Or.inl h2)).elim
  · have ha' : (readRun (State.empty dom dR) [] (run.take n))[a]? =
        some (.allocFresh c' (toHandle via).base cell.size (toHandle via).gen o cell.label k p du cell.layout shp cv) := by
      rw [← reading_get_prefix (State.empty dom dR) run han hn, ha, ← hgen]
      rfl
    refine cellSizeIn_of_unique _ a c' o cell.label p du k cell.layout (Or.inr ⟨cv, ha'⟩) fun i c₂ sz' o' lb' k' pu' du' ly' shp' hi => ?_
    rcases hi with hi | ⟨cv2, hi⟩
    · have hil : i < n := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        rwa [readRun_take_length (State.empty dom dR) run hn] at this
      rw [← reading_get_prefix (State.empty dom dR) run hil hn] at hi
      by_cases hia : i = a
      · exact hia
      · exact (reading_freshGen (dR := dR) (ua := fun _ => 0) (State.empty dom dR) run dom hres i a c₂ c' via.loc sz' cell.size via.gen o' o lb' cell.label
          k' k pu' p du' du ly' cell.layout shp' shp (fun _ => 0) cv hia (Or.inl hi)
          (by have h2 := ha; rw [← hgen] at h2; exact Or.inr h2)).elim
    · have hil : i < n := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        rwa [readRun_take_length (State.empty dom dR) run hn] at this
      rw [← reading_get_prefix (State.empty dom dR) run hil hn] at hi
      by_cases hia : i = a
      · exact hia
      · exact (reading_freshGenG (dR := dR) (ua := fun _ => 0) (State.empty dom dR) run dom hres i a c₂ c' via.loc sz' cell.size via.gen o' o lb' cell.label
          k' k pu' p du' du ly' cell.layout shp' shp cv2 cv hia (Or.inr hi)
          (by have h2 := ha; rw [← hgen] at h2; exact Or.inr h2)).elim

/-- A crypto-hygienic run contains no restore step: a restore is never hygienic. -/
theorem not_mem_restore_of_cryptoHygienic {init : State} {run : Run}
    (h : CryptoHygienic init run) (snap : Snap) : .restore snap ∉ run := by
  intro hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hklt, heq⟩ := List.getElem?_eq_some_iff.mp hk
  have hstep := allSteps_at h.1 hklt
  rw [heq] at hstep
  exact hstep

/-- A memory-safe run contains no undeclared write: such a step is never memory-safe. -/
theorem not_mem_undWrite_of_memorySafe {init : State} {run : Run}
    (h : MemorySafe init run) (l : Loc) (v : Nat) : .undWrite l v ∉ run := by
  intro hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hklt, heq⟩ := List.getElem?_eq_some_iff.mp hk
  have hstep := allSteps_at h hklt
  rw [heq] at hstep
  exact hstep

/-- Every access of the run lies within its word. -/
def Fits (run : Run) : Prop := ∀ c via ev a d, .access c via ev a d ∈ run → ev.part.off + ev.part.len ≤ 8

theorem fits_of_memorySafe {init : State} {run : Run} (h : MemorySafe init run) : Fits run := by
  intro c via ev a d hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hklt, heq⟩ := List.getElem?_eq_some_iff.mp hk
  have hstep := allSteps_at h hklt
  rw [heq] at hstep
  obtain ⟨-, -, _, -, -, -, -, -, -, -, -, hp⟩ := hstep
  exact hp.2.2

/-- At every point of a memory-safe run of A the words and their durable contents follow the updates of the
    reading, and every queued device write stands in the reading after its device write with no drain
    of its word or crash or reset since. -/
theorem vis_run (dom : Ctx → Domain) (run : Run) (hms : MemorySafe (State.empty dom dR) run)
    (hf : Faithful (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) :
    ∀ n, n ≤ run.length → VisInv ((State.empty dom dR).after (run.take n)) (readRun (State.empty dom dR) [] (run.take n)) ∧
      CovInv (readRun (State.empty dom dR) [] (run.take n)) ∧
      ∀ entry, entry ∈ ((State.empty dom dR).after (run.take n)).devPending →
        ∃ w, (readRun (State.empty dom dR) [] (run.take n))[w]? = some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
          entry.2.2.kind.writes = true ∧
          ∀ k, w < k → k < (readRun (State.empty dom dR) [] (run.take n)).length →
            (readRun (State.empty dom dR) [] (run.take n))[k]? ≠ some (.drainDev entry.2.2.loc) ∧
            (readRun (State.empty dom dR) [] (run.take n))[k]? ≠ some .crash ∧
            (∀ d, (readRun (State.empty dom dR) [] (run.take n))[k]? ≠ some (.resetDev d)) ∧
            ∀ h' e' v, (readRun (State.empty dom dR) [] (run.take n))[k]? ≠
              some (.drainDevTo h' e' v) ∨ ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
              identAlive (fun j => (readRun (State.empty dom dR) [] (run.take n))[j]?)
                entry.2.2.loc (toHandle entry.2.1) entry.2.2 w (k + 1) = true := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨⟨fun l => rfl, fun l => rfl, fun b => rfl, fun b => rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩,
      fun u c h hu => ?_, fun entry hmem => by cases hmem⟩
    rcases hu with hu | hu <;> cases hu
  | succ n ih =>
    intro hn
    have hnl : n < run.length := by omega
    obtain ⟨hv, hcov, hseg⟩ := ih (by omega)
    have hcell : ∀ c via, (run[n] = .erase c via ∨ run[n] = .persist c via) →
        cellSizeIn (readRun (State.empty dom dR) [] (run.take n)) (toHandle via) =
          some (capSize ((State.empty dom dR).after (run.take n)) via) := by
      intro c via hr
      have hms' := allSteps_at hms hnl
      rcases hr with hr | hr <;> rw [hr] at hms'
      · exact cellSize_usable dom run (by omega) hres hms'.1
      · exact cellSize_usable dom run (by omega) hres (.inl hms')
    have hms'' := allSteps_at hms hnl
    have hpart : ∀ c via ev a d, run[n] = .access c via ev a d → ev.part.Ok ∧ (ev.kind.writes = true →
        ev.part.set ev.value (ev.part.get (((State.empty dom dR).after (run.take n)).word ev.loc)) =
          ((State.empty dom dR).after (run.take n)).word ev.loc) := by
      intro c via ev a d hr
      have h1 := allSteps_at hms hnl
      have h2 := allSteps_at hf hnl
      rw [hr] at h1 h2
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1⟩ := h1
      exact ⟨h1, h2.2.2.2⟩
    have hdev : ∀ l, run[n] = .drainDev l →
        ∃ c via ev, (c, via, ev) ∈ ((State.empty dom dR).after (run.take n)).devPending ∧ ev.loc = l := by
      intro l hl
      rw [hl] at hms''
      obtain ⟨c, via, ev, hfind, hloc, -, -⟩ := hms''
      exact ⟨c, via, ev, List.mem_of_find?_eq_some hfind, hloc⟩
    have hdevw : ∀ c via ev, run[n] = .devWrite c via ev → ev.kind = .write := by
      intro c via ev hl
      rw [hl] at hms''
      exact hms''.1
    have hdto : ∀ c via ev v, run[n] = .drainDevTo c via ev v →
        ∃ w, (readRun (State.empty dom dR) [] (run.take n))[w]? = some (.devWrite (toHandle via) ev) ∧
          ev.kind.writes = true ∧
          ∀ k, w < k → k < (readRun (State.empty dom dR) [] (run.take n)).length →
            (readRun (State.empty dom dR) [] (run.take n))[k]? ≠ some (.drainDev ev.loc) ∧
            (readRun (State.empty dom dR) [] (run.take n))[k]? ≠ some .crash ∧
            (∀ d, (readRun (State.empty dom dR) [] (run.take n))[k]? ≠ some (.resetDev d)) ∧
            ∀ h' e' v', (readRun (State.empty dom dR) [] (run.take n))[k]? ≠
              some (.drainDevTo h' e' v') ∨ ¬(h' = toHandle via ∧ e' = ev) ∨
              identAlive (fun j => (readRun (State.empty dom dR) [] (run.take n))[j]?)
                ev.loc (toHandle via) ev w (k + 1) = true := by
      intro c via ev v hr
      have hmsd := allSteps_at hms hnl
      rw [hr] at hmsd
      exact hseg (c, via, ev) hmsd.1
    rw [after_succ _ run hnl, take_succ_get hnl, readRun_snoc]
    have hmemn : run[n] ∈ run := List.getElem_mem hnl
    have hresn : ∀ snap : Snap, run[n] ≠ .restore snap :=
      fun snap heq => hres snap (heq ▸ hmemn)
    have huwn : ∀ l v, run[n] ≠ .undWrite l v :=
      fun l v heq => huw l v (heq ▸ hmemn)
    have hv' : VisInv (Step.apply ((State.empty dom dR).after (run.take n)) run[n])
        ((readRun (State.empty dom dR) [] (run.take n)) ++
          [readStep ((State.empty dom dR).after (run.take n))
            (readRun (State.empty dom dR) [] (run.take n)) run[n]]) :=
      visInv_step run[n] hv hcov hpart hcell hdev hdevw hdto hresn huwn
    exact ⟨hv', covInv_step run[n] hcov hcell,
      fun entry hmem => segment_next hv' hseg hdevw entry hmem⟩

end Gabbro.Core.AB
