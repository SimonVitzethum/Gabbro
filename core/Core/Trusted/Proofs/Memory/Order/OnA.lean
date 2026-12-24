module

public import Core.Trusted.Properties2

/-
  The order of memory on machine A, on runs that use it: a buffer handed over through a word of a device by the two
  fences, the same run without the fences (a race), two accesses of different ranges (a race although both are atomic),
  an interrupt that keeps the order of the writes before it, and that no outside party ever makes an access mixed.
-/

public section

namespace Gabbro.Core.Ref.MemoryOrder

/-- The plain whole-word access of a context to a word, as an event. -/
@[expose] def ev (c : Ctx) (k : AccessKind) (l : Loc) (o : Order) (v : Nat) (rf : Option Nat) (p : Bytes := {}) : Event
    :=
  { ctx := c, kind := k, loc := l, order := o, value := v, rf := rf, width := 1, ty := 0, part := p }

/-- A step of the runs below whose synchronisation is known: a creation, an access that releases nothing, or a spawn. -/
@[expose] def quiet : Step → Bool
  | .alloc .. => true
  | .access _ _ e _ _ => !e.order.releases
  | .spawn .. => true
  | _ => false

/-- In a run of quiet steps only a spawn synchronises. -/
theorem stepSync_quiet {run : Run} (hq : ∀ (i : Nat) s, run[i]? = some s → quiet s = true) {i j : Nat}
    (h : stepSync run i j) : ∃ c c' d, run[i]? = some (.spawn c c' d) := by
  have no : ∀ {k : Nat} {s : Step}, run[k]? = some s → quiet s = false → False := fun hk hs => by
    rw [hq _ _ hk] at hs
    cases hs
  obtain ⟨-, h⟩ := h
  rcases h with ⟨_, _, _, _, h, -⟩ | ⟨c, c', d, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h | h⟩ | ⟨h | h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, e1, _, _, _, _, _, _, _, h, -, -, ho, -⟩ |
    ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | h
  · exact (no h rfl).elim
  · exact ⟨c, c', d, h⟩
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · exact (no h rfl).elim
  · have hs := hq _ _ h
    simp only [quiet, ho, Bool.not_true, Bool.false_eq_true] at hs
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
  · exact (no h rfl).elim
  · obtain ⟨w, r, c1, v1, e1, a1, d1, _, _, _, _, _, hw, -, -, -, -, -, -, -, -, -, h | h, -⟩ := h
    · have hs := hq _ _ hw
      simp only [quiet, h.2, Order.releases, Bool.not_true, Bool.false_eq_true] at hs
    · exact (no h.2 rfl).elim

/-- In a run of quiet steps that spawns at step `0` at most, happens-before relates steps of one context, or starts at
    the spawn. -/
theorem stepHb_quiet {run : Run} (hq : ∀ (i : Nat) s, run[i]? = some s → quiet s = true)
    (h0 : ∀ (i : Nat) c c' d, run[i]? = some (.spawn c c' d) → i = 0) {i j : Nat} (h : StepHb run i j) :
    i < j ∧ (i = 0 ∨ ∃ a b, run[i]? = some a ∧ run[j]? = some b ∧ a.ctx = b.ctx) := by
  induction h with
  | po hl ha hb hc _ _ => exact ⟨hl, Or.inr ⟨_, _, ha, hb, hc⟩⟩
  | sync hs =>
    obtain ⟨c, c', d, hi⟩ := stepSync_quiet hq hs
    exact ⟨hs.1, Or.inl (h0 _ _ _ _ hi)⟩
  | trans _ _ h1 h2 =>
    refine ⟨h1.1.trans h2.1, ?_⟩
    rcases h1.2 with h | ⟨a, b, ha, hb, hab⟩
    · exact Or.inl h
    · rcases h2.2 with h | ⟨a', b', ha', hb', hab'⟩
      · exact absurd h1.1 (by omega)
      · rw [hb] at ha'
        cases ha'
        exact Or.inr ⟨a, b', ha, hb', hab.trans hab'⟩

/-- A buffer (word 512, normal memory) handed over through a word of a device (word 0) with both fences. -/
@[expose] def fenced : Run :=
  [ .alloc 0 0 512 0 .device 0 0 (rawLayout 512) false 0, .alloc 0 512 512 0 .data 0 0 (rawLayout 512) false 0,
    .access 0 ⟨512, 0, true⟩ (ev 0 .write 512 .na 7 none) none 0, .fence 0 .beforeDevice,
    .access 0 ⟨0, 0, true⟩ (ev 0 .write 0 .rlx 1 none) none 0,
    .access 1 ⟨0, 0, true⟩ (ev 1 .read 0 .rlx 1 (some 1)) none 0, .fence 1 .afterDevice,
    .access 1 ⟨512, 0, true⟩ (ev 1 .read 512 .na 7 (some 0)) none 0 ]

/-- Word 0 is device memory from its creation on. -/
theorem fenced_device : DeviceCell fenced 4 0 := by
  refine ⟨0, by omega, rfl, fun k h1 h2 kd => ?_⟩
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    cases h

/-- The order through a device is met by a run: the two fences order the buffer. -/
theorem deviceSync_erfuellbar : deviceSync fenced 3 6 ∧ StepHb fenced 2 7 := by
  have hd : deviceSync fenced 3 6 := by
    refine ⟨4, 5, _, _, _, _, _, _, _, _, _, _, rfl, rfl, by omega, fenced_device, rfl, ?_, rfl, rfl, rfl, ?_,
      Or.inr ⟨by omega, rfl⟩, Or.inr ⟨by omega, rfl⟩⟩
    · intro h
      cases h
    · intro k h1 h2
      omega
  refine ⟨hd, .trans (.po (i := 2) (j := 3) (by omega) rfl rfl rfl rfl rfl) (.trans (.sync ⟨by omega, ?_⟩)
    (.po (i := 6) (j := 7) (by omega) rfl rfl rfl rfl rfl))⟩
  iterate 20 apply Or.inr
  exact hd

/-- The same hand-over without the fences; the write and the read of the device even release and acquire nothing. -/
@[expose] def unfenced : Run :=
  [ .alloc 0 0 512 0 .device 0 0 (rawLayout 512) false 0, .alloc 0 512 512 0 .data 0 0 (rawLayout 512) false 0,
    .access 0 ⟨512, 0, true⟩ (ev 0 .write 512 .na 7 none) none 0,
    .access 0 ⟨0, 0, true⟩ (ev 0 .write 0 .rlx 1 none) none 0,
    .access 1 ⟨0, 0, true⟩ (ev 1 .read 0 .rlx 1 (some 1)) none 0,
    .access 1 ⟨512, 0, true⟩ (ev 1 .read 512 .na 7 (some 0)) none 0 ]

/-- Every step of `unfenced` is quiet and none is a spawn. -/
theorem unfenced_quiet (i : Nat) (s : Step) (h : unfenced[i]? = some s) :
    quiet s = true ∧ ∀ c c' d, s ≠ .spawn c c' d := by
  match i, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h =>
    cases h
    exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | n + 6, h => cases h

/-- A missing fence is a race with the device. -/
theorem unfenced_races (init : State) : StepRace init unfenced 2 5 := by
  have hh : ∀ {i j : Nat}, StepHb unfenced i j → i ≠ 0 → ∃ a b, unfenced[i]? = some a ∧ unfenced[j]? = some b ∧
      a.ctx = b.ctx := fun h hi =>
    ((stepHb_quiet (fun i s h => (unfenced_quiet i s h).1)
      (fun i c c' d h => absurd rfl ((unfenced_quiet i _ h).2 c c' d)) h).2).resolve_left hi
  refine Or.inl ⟨0, _, _, _, _, 1, _, _, _, _, rfl, rfl, ⟨rfl, ?_, Or.inl rfl, by decide⟩, Or.inl rfl, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := hh h (by omega)
    cases ha
    cases hb
    cases hab
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := hh h (by omega)
    cases ha
    cases hb
    cases hab

/-- Context `1` writes the first four bytes of a word, context `0` the whole word, both atomically. -/
@[expose] def widths : Run :=
  [ .spawn 0 1 0, .access 1 ⟨0, 0, true⟩ (ev 1 .write 0 .rlx 1 none ⟨0, 4⟩) none 0,
    .access 0 ⟨0, 0, true⟩ (ev 0 .write 0 .rlx 1 none) none 0 ]

/-- Every step of `widths` is quiet, and only step `0` spawns. -/
theorem widths_quiet (i : Nat) (s : Step) (h : widths[i]? = some s) :
    quiet s = true ∧ ∀ c c' d, s = .spawn c c' d → i = 0 := by
  match i, h with
  | 0, h =>
    cases h
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | 1, h | 2, h =>
    cases h
    exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | n + 3, h => cases h

/-- Two accesses of the program to a common byte with different ranges race although both are atomic. -/
theorem mixed_erfuellbar : Mixed (State.empty fun _ => 0) widths 1 2 (ev 1 .write 0 .rlx 1 none ⟨0, 4⟩)
      (ev 0 .write 0 .rlx 1 none) ∧ StepRace (State.empty fun _ => 0) widths 1 2 := by
  have hm : Mixed (State.empty fun _ => 0) widths 1 2 (ev 1 .write 0 .rlx 1 none ⟨0, 4⟩)
      (ev 0 .write 0 .rlx 1 none) := by
    refine ⟨?_, rfl, rfl⟩
    intro h
    cases h
  have hh : ∀ {i j : Nat}, StepHb widths i j → i ≠ 0 → ∃ a b, widths[i]? = some a ∧ widths[j]? = some b ∧
      a.ctx = b.ctx := fun h hi =>
    ((stepHb_quiet (fun i s h => (widths_quiet i s h).1)
      (fun i c c' d h => (widths_quiet i _ h).2 c c' d rfl) h).2).resolve_left hi
  refine ⟨hm, Or.inl ⟨1, _, _, _, _, 0, _, _, _, _, rfl, rfl, ⟨rfl, ?_, Or.inl rfl, by decide⟩, Or.inr (Or.inr hm),
    ?_, ?_⟩⟩
  · intro h
    cases h
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := hh h (by omega)
    cases ha
    cases hb
    cases hab
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := hh h (by omega)
    cases ha
    cases hb
    cases hab

/-- An outside party is never started, so it never makes an access of the program mixed: whatever it writes and reads,
    at whatever width, both contexts of a mixed pair are contexts of the program. A run restored from a snapshot
    (row 27 excludes it for every accepted text) is left out. -/
theorem mixed_program {decl : Decl} {hw : Hw} {init : State} {run : Run} (hc : OutsideCleared decl hw init run)
    (h0 : ∀ c, init.started c = true → decl.outside c = false) (hz : decl.outside 0 = false)
    (hr : ∀ (k : Nat) snap, run[k]? ≠ some (.restore snap)) {i j : Nat} {e1 e2 : Event} (h : Mixed init run i j e1 e2) :
    decl.outside e1.ctx = false ∧ decl.outside e2.ctx = false := by
  have key : ∀ k c, (init.after (run.take k)).started c = true → decl.outside c = false := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro c hs
      cases hk : run[k]? with
      | none =>
        rw [List.take_succ, hk] at hs
        exact ih c (by simpa only [Option.toList_none, List.append_nil] using hs)
      | some st =>
        have hs' : (Step.apply (init.after (run.take k)) st).started c = true := by
          rw [List.take_succ, hk] at hs
          simpa only [State.after, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil] using hs
        have hcl := hc k st hk
        cases st with
        | spawn a c' d =>
          by_cases hcc : c = c'
          · rw [hcc]
            exact hcl
          · refine ih c ?_
            simpa only [Step.apply, upd, if_neg hcc] using hs'
        | crash | crashWarm =>
          have : c = 0 := by simpa only [Step.apply, decide_eq_true_eq] using hs'
          rw [this]
          exact hz
        | restore snap => exact absurd hk (hr k snap)
        | _ => exact ih c hs'
  exact ⟨key i _ h.2.1, key j _ h.2.2⟩

/-- A raise that keeps the order of the writes before it (row 45) and the taking of the line, a word of the interrupt
    controller: the order holds in a run. -/
theorem messageOrdered_erfuellbar : StepHb
    [ .alloc 0 0 512 0 .device 0 0 (rawLayout 512) false 0,
      .alloc 0 512 512 0 .data 0 0 (rawLayout 512) false 0,
      .access 1 ⟨512, 0, true⟩ (ev 1 .write 512 .na 7 none) none 0,
      .access 1 ⟨0, 0, true⟩ (ev 1 .write 0 .beforeDevice 1 none) none 0,
      .access 2 ⟨0, 0, true⟩ (ev 2 .rmw 0 .afterDevice 0 (some 1)) none 0,
      .access 2 ⟨512, 0, true⟩ (ev 2 .read 512 .na 7 (some 0)) none 0 ] 2 5 := by
  refine .trans (.po (j := 3) (by omega) rfl rfl rfl rfl rfl) (.trans (.sync (j := 4) ⟨by omega, ?_⟩)
    (.po (by omega) rfl rfl rfl rfl rfl))
  iterate 20 apply Or.inr
  refine ⟨3, 4, _, _, _, _, _, _, _, _, _, _, rfl, rfl, by omega, ⟨0, by omega, rfl, fun k h1 h2 kd => ?_⟩, rfl, ?_,
    rfl, rfl, rfl, fun k h1 h2 => by omega, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · intro h
      cases h
    · intro h
      cases h
  · intro h
    cases h

end Gabbro.Core.Ref.MemoryOrder
