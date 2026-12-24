module

public import Core.Trusted.Axiomatic.Memory

/-
  The order of memory on machine B, on executions that use it, without machine A: a buffer handed over through a word of
  a device by the two fences, the same execution without them (a race), two accesses of different ranges (a race
  although
  both are atomic), and that no outside party ever makes an access mixed.
-/

public section

namespace Gabbro.Core.Axiomatic.MemoryOrder

open Gabbro.Core.Ref

/-- The access of a context to a word, as an event. -/
@[expose] def ev (c : Ctx) (k : AccessKind) (l : Loc) (o : Order) (v : Nat) (rf : Option Nat) (p : Bytes := {}) : Event
    :=
  { ctx := c, kind := k, loc := l, order := o, value := v, rf := rf, width := 1, ty := 0, part := p }

/-- The execution of a list of events: program order is the order of each context, nothing is handed over. -/
@[expose] def ofList (es : List Ev) : Execution where
  size := es.length
  event := fun i => es[i]?
  po := fun i j => i < j ∧ ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ a.ctx = b.ctx ∧ a.ofHw = false ∧ b.ofHw = false
  handoff := fun _ _ => False
  domain0 := fun _ => 0

/-- An event whose synchronisation is known: a creation, an access that releases nothing, or a spawn. -/
@[expose] def quiet : Ev → Bool
  | .alloc .. => true
  | .access _ e _ _ => !e.order.releases
  | .spawn .. => true
  | _ => false

/-- Among quiet events only a spawn synchronises. -/
theorem sw_quiet {es : List Ev} (hq : ∀ (i : Nat) e, es[i]? = some e → quiet e = true) {i j : Nat}
    (h : Sw (ofList es) i j) : i < j ∧ ∃ c c' d, es[i]? = some (.spawn c c' d) := by
  have no : ∀ {k : Nat} {e : Ev}, (ofList es).event k = some e → quiet e = false → False := fun hk hs => by
    rw [hq _ _ hk] at hs
    cases hs
  rcases h with ⟨_, e1, _, _, _, _, _, _, h, -, -, ho, -⟩ | h | ⟨c, c', d, _, hl, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨-, ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩⟩ | ⟨_, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, -, h⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, h, -⟩ | h
  · have hs := hq _ _ h
    simp only [quiet, ho, Bool.not_true, Bool.false_eq_true] at hs
  · exact h.elim
  · exact ⟨hl, c, c', d, h⟩
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · obtain ⟨w, r, _, e1, _, _, _, _, _, _, hw, -, -, -, -, -, -, -, h | h, -⟩ := h
    · have hs := hq _ _ hw
      simp only [quiet, h.2, Order.releases, Bool.not_true, Bool.false_eq_true] at hs
    · exact (no h.2 rfl).elim

/-- Among quiet events with no spawn but the first, happens-before relates events of one context, or starts at `0`. -/
theorem hb_quiet {es : List Ev} (hq : ∀ (i : Nat) e, es[i]? = some e → quiet e = true)
    (h0 : ∀ (i : Nat) c c' d, es[i]? = some (.spawn c c' d) → i = 0) {i j : Nat} (h : Hb (ofList es) i j) :
    i < j ∧ (i = 0 ∨ ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ a.ctx = b.ctx) := by
  induction h with
  | po h =>
    obtain ⟨hl, a, b, ha, hb, hab, -⟩ := h
    exact ⟨hl, Or.inr ⟨a, b, ha, hb, hab⟩⟩
  | sw hs =>
    obtain ⟨hl, c, c', d, hi⟩ := sw_quiet hq hs
    exact ⟨hl, Or.inl (h0 _ _ _ _ hi)⟩
  | trans _ _ h1 h2 =>
    refine ⟨h1.1.trans h2.1, ?_⟩
    rcases h1.2 with h | ⟨a, b, ha, hb, hab⟩
    · exact Or.inl h
    · rcases h2.2 with h | ⟨a', b', ha', hb', hab'⟩
      · exact absurd h1.1 (by omega)
      · rw [hb] at ha'
        cases ha'
        exact Or.inr ⟨a, b', ha, hb', hab.trans hab'⟩

/-- The creation of a cell of 512 words of a kind. -/
@[expose] def cell (b : Nat) (k : CellKind) : Ev := .alloc 0 b 512 0 0 0 k 0 0 (rawLayout 512) 0

/-- A buffer (word 512, normal memory) handed over through a word of a device (word 0) with both fences. -/
@[expose] def fenced : List Ev :=
  [ cell 0 .device, cell 512 .data, .access ⟨512, 0, true⟩ (ev 0 .write 512 .na 7 none) none 0, .fence 0 .beforeDevice,
    .access ⟨0, 0, true⟩ (ev 0 .write 0 .rlx 1 none) none 0, .access ⟨0, 0, true⟩ (ev 1 .read 0 .rlx 1 (some 4)) none 0,
    .fence 1 .afterDevice, .access ⟨512, 0, true⟩ (ev 1 .read 512 .na 7 (some 2)) none 0 ]

/-- The order through a device is met by an execution: the two fences order the buffer. -/
theorem throughDevice_erfuellbar : (ofList fenced).ThroughDevice 3 6 ∧ Hb (ofList fenced) 2 7 := by
  have hd : (ofList fenced).ThroughDevice 3 6 :=
    ⟨4, 5, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl,
        by omega, ⟨0, _, _, _, _, _, _, _, _, by omega, Or.inl rfl⟩,
      Or.inr ⟨⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, Or.inr ⟨⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  have hs : Sw (ofList fenced) 3 6 := by
    unfold Sw
    iterate 12 apply Or.inr
    exact hd
  exact ⟨hd, .trans (.po (j := 3) ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩) (.trans (.sw hs)
    (.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))⟩

/-- The same hand-over without the fences. -/
@[expose] def unfenced : List Ev :=
  [ cell 0 .device, cell 512 .data, .access ⟨512, 0, true⟩ (ev 0 .write 512 .na 7 none) none 0,
    .access ⟨0, 0, true⟩ (ev 0 .write 0 .rlx 1 none) none 0, .access ⟨0, 0, true⟩ (ev 1 .read 0 .rlx 1 (some 3)) none 0,
    .access ⟨512, 0, true⟩ (ev 1 .read 512 .na 7 (some 2)) none 0 ]

/-- Every event of `unfenced` is quiet and none is a spawn. -/
theorem unfenced_quiet (i : Nat) (e : Ev) (h : unfenced[i]? = some e) :
    quiet e = true ∧ ∀ c c' d, e ≠ .spawn c c' d := by
  match i, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h =>
    cases h
    exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | n + 6, h => cases h

/-- A missing fence is a race with the device. -/
theorem unfenced_races : ¬ RaceFree (ofList unfenced) := by
  intro hr
  have hh : ∀ {i j : Nat}, Hb (ofList unfenced) i j → i ≠ 0 → ∃ a b, unfenced[i]? = some a ∧ unfenced[j]? = some b ∧
      a.ctx = b.ctx := fun h hi =>
    ((hb_quiet (fun i s h => (unfenced_quiet i s h).1)
      (fun i c c' d h => absurd rfl ((unfenced_quiet i _ h).2 c c' d)) h).2).resolve_left hi
  rcases hr.1 2 5 _ _ _ _ _ _ _ _ rfl rfl (by decide) rfl (Or.inl rfl) (by decide) (Or.inl rfl) with h | h
  · obtain ⟨a, b, ha, hb, hab⟩ := hh h (by omega)
    cases ha
    cases hb
    cases hab
  · obtain ⟨a, b, ha, hb, hab⟩ := hh h (by omega)
    cases ha
    cases hb
    cases hab

/-- Context `1` writes the first four bytes of a word, context `0` the whole word, both atomically. -/
@[expose] def widths : List Ev :=
  [ .spawn 0 1 0, .access ⟨0, 0, true⟩ (ev 1 .write 0 .rlx 1 none ⟨0, 4⟩) none 0,
    .access ⟨0, 0, true⟩ (ev 0 .write 0 .rlx 1 none) none 0 ]

/-- Every event of `widths` is quiet, and only event `0` spawns. -/
theorem widths_quiet (i : Nat) (e : Ev) (h : widths[i]? = some e) :
    quiet e = true ∧ ∀ c c' d, e = .spawn c c' d → i = 0 := by
  match i, h with
  | 0, h =>
    cases h
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | 1, h | 2, h =>
    cases h
    exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | n + 3, h => cases h

/-- Two accesses of the program to a common byte with different ranges race although both are atomic. -/
theorem widths_race : ¬ RaceFree (ofList widths) := by
  intro hr
  have hh : ∀ {i j : Nat}, Hb (ofList widths) i j → i ≠ 0 → ∃ a b, widths[i]? = some a ∧ widths[j]? = some b ∧
      a.ctx = b.ctx := fun h hi =>
    ((hb_quiet (fun i s h => (widths_quiet i s h).1)
      (fun i c c' d h => (widths_quiet i _ h).2 c c' d rfl) h).2).resolve_left hi
  have hs : (ofList widths).StartedAt 1 1 := Or.inr ⟨0, 0, 0, rfl, by omega, fun k h1 h2 => by omega⟩
  rcases hr.1 1 2 _ _ _ _ _ _ _ _ rfl rfl (by decide) rfl (Or.inl rfl) (by decide)
    (Or.inr (Or.inr ⟨fun h => (by cases h), hs, Or.inl rfl⟩)) with h | h
  · obtain ⟨a, b, ha, hb, hab⟩ := hh h (by omega)
    cases ha
    cases hb
    cases hab
  · obtain ⟨a, b, ha, hb, hab⟩ := hh h (by omega)
    cases ha
    cases hb
    cases hab

/-- A context the race rule for different ranges speaks of is never an outside party: no outside party is spawned
    (`OutsideCleared`), so none makes an access of the program race by its width. -/
theorem startedAt_program {x : Execution} {outside : Ctx → Bool} (hz : outside 0 = false)
    (hs : ∀ i c c' d, x.event i = some (.spawn c c' d) → outside c' = false) {c : Ctx} {i : Nat} (h : x.StartedAt c i) :
    outside c = false := by
  rcases h with rfl | ⟨s, c₀, d, h, -⟩
  · exact hz
  · exact hs s c₀ c d h

end Gabbro.Core.Axiomatic.MemoryOrder
