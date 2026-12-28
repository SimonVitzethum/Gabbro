module

public import Core.Trusted.Proofs.Ref.Independent.Tools

/-
  What a memory-safe step does to one word: nothing, a write, a setting of the word together with its
  durable contents (allocation, erasure, fault), a persist, or a crash. Each case says how the word, its
  durable contents and the values a cache may write back change.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- What the step `r` from `s` to `s'` does to the word `l`. -/
inductive WordEffect (s s' : State) (r : Step) (l : Loc) : Prop
  | none : s'.word l = s.word l → s'.durable l = s.durable l → (∀ v, (l, v) ∈ s'.dirty → (l, v) ∈ s.dirty) →
      ¬ r.writesWord l → ¬ r.setsWord s l → ¬ r.persistsWord s l → (r ≠ Step.crash ∧ r ≠ Step.crashWarm) → WordEffect s s' r l
  | write (v : Nat) : s'.word l = v → s'.durable l = s.durable l →
      (∀ v', (l, v') ∈ s'.dirty → v' = v ∨ (l, v') ∈ s.dirty) → r.writesWord l → r.updateValue s l v →
      ¬ r.setsWord s l → ¬ r.persistsWord s l → r ≠ Step.crash → WordEffect s s' r l
  | set (v : Nat) : s'.word l = v → s'.durable l = v → (∀ v', (l, v') ∉ s'.dirty) → r.setsWord s l →
      r.updateValue s l v → ¬ r.persistsWord s l → r ≠ Step.crash → WordEffect s s' r l
  | persist : s'.word l = s.word l → s'.durable l = s.word l → (∀ v', (l, v') ∉ s'.dirty) → ¬ r.writesWord l →
      ¬ r.setsWord s l → r.persistsWord s l → r ≠ Step.crash → WordEffect s s' r l
  | crash : (r = Step.crash ∨ r = Step.crashWarm) → s'.word l = s.durable l → s'.durable l = s.durable l → s'.dirty = [] →
      WordEffect s s' r l

theorem not_mem_filter_of {xs : List (Loc × Nat)} {c : Loc × Nat → Prop} [DecidablePred c] {x : Loc × Nat}
    (hc : c x) : x ∉ xs.filter fun p => !decide (c p) := by
  intro h
  have h2 : (!decide (c x)) = true := (List.mem_filter.mp h).2
  rw [decide_eq_true hc] at h2
  cases h2

theorem mem_of_mem_filter' {xs : List (Loc × Nat)} {f : Loc × Nat → Bool} {x : Loc × Nat}
    (h : x ∈ xs.filter f) : x ∈ xs :=
  (List.mem_filter.mp h).1

theorem effect_of {s : State} {r : Step} (hm : memorySafeAt s r) (hr : ∀ snap : Snap, r ≠ .restore snap) (l : Loc) : WordEffect s (r.apply s) r l := by
  cases r with
  | access c via ev a d =>
    cases hw : ev.kind.writes with
    | false =>
      refine WordEffect.none ?_ rfl ?_ ?_ (fun h => h) (fun h => h) ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · show (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) l = s.word l
        rw [hw]
        rfl
      · intro v hv
        have hv' : (l, v) ∈ (if ev.kind.writes = true then (ev.loc, ev.value) :: s.dirty else s.dirty) := hv
        rw [hw] at hv'
        exact hv'
      · intro h
        have h1 : ev.kind.writes = true := h.1
        rw [hw] at h1
        cases h1
    | true =>
      by_cases hl : ev.loc = l
      · refine WordEffect.write ev.value ?_ rfl ?_ ⟨hw, hl⟩ rfl (fun h => h) (fun h => h) (fun h => by cases h)
        · show (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) l = ev.value
          rw [hw]
          show (if l = ev.loc then ev.value else s.word l) = ev.value
          exact if_pos hl.symm
        · intro v hv
          have hv' : (l, v) ∈ (if ev.kind.writes = true then (ev.loc, ev.value) :: s.dirty else s.dirty) := hv
          rw [hw] at hv'
          rcases List.mem_cons.mp hv' with e | e
          · exact Or.inl (Prod.mk.inj e).2
          · exact Or.inr e
      · refine WordEffect.none ?_ rfl ?_ (fun h => hl h.2) (fun h => h) (fun h => h) ⟨(fun h => by cases h), (fun h => by cases h)⟩
        · show (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) l = s.word l
          rw [hw]
          show (if l = ev.loc then ev.value else s.word l) = s.word l
          exact if_neg fun e => hl e.symm
        · intro v hv
          have hv' : (l, v) ∈ (if ev.kind.writes = true then (ev.loc, ev.value) :: s.dirty else s.dirty) := hv
          rw [hw] at hv'
          rcases List.mem_cons.mp hv' with e | e
          · exact absurd (Prod.mk.inj e).1.symm hl
          · exact e
  | alloc c base size label kind purpose dur layout exec shp =>
    by_cases hc : s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size
    · refine WordEffect.set 0 ?_ ?_ (fun v hv => ?_) hc rfl (fun h => h) (fun h => by cases h)
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l) = 0
        exact if_pos hc
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l) = 0
        exact if_pos hc
      · have h2 := (List.mem_filter.mp hv).2
        change (s.keeps c base size label kind exec || !decide (base ≤ l ∧ l < base + size)) = true at h2
        rw [hc.1, decide_eq_true hc.2, Bool.not_true, Bool.false_or] at h2
        cases h2
    · refine WordEffect.none ?_ ?_ (fun v hv => mem_of_mem_filter' hv) (fun h => h) hc (fun h => h) ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l) = s.word l
        exact if_neg hc
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l) = s.durable l
        exact if_neg hc
  | allocFresh c base size label kind purpose dur layout exec shape content =>
    by_cases hc : s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size
    · refine WordEffect.set (content l) ?_ ?_ (fun v hv => ?_) hc ⟨hc.2.1, hc.2.2, rfl⟩ (fun h => h) (fun h => by cases h)
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.word l) = content l
        exact if_pos hc
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.durable l) = content l
        exact if_pos hc
      · have h2 := (List.mem_filter.mp hv).2
        change (s.keeps c base size label kind exec || !decide (base ≤ l ∧ l < base + size)) = true at h2
        rw [hc.1, decide_eq_true hc.2, Bool.not_true, Bool.false_or] at h2
        cases h2
    · refine WordEffect.none ?_ ?_ (fun v hv => mem_of_mem_filter' hv) (fun h => h) hc (fun h => h) ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.word l) = s.word l
        exact if_neg hc
      · show (if s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size then content l else s.durable l) = s.durable l
        exact if_neg hc
  | erase c via =>
    obtain ⟨x, hx, _⟩ := AB.erasable_cell hm.1
    have hsize : (s.cells via.loc).elim 1 (fun cell => cell.size) = x.size := by rw [hx]; rfl
    by_cases hc : via.loc ≤ l ∧ l < via.loc + x.size
    · have hc' : via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) := by
        rw [hsize]; exact hc
      refine WordEffect.set 0 ?_ ?_
        (fun v => not_mem_filter_of (c := fun p => via.loc ≤ p.1 ∧ p.1 < via.loc + (s.cells via.loc).elim 1
          (fun cell => cell.size)) hc') ⟨x, hx, hc⟩ rfl (fun h => h) (fun h => by cases h)
      · show (if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) then 0 else s.word l) = 0
        exact if_pos hc'
      · show (if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) then 0
          else s.durable l) = 0
        exact if_pos hc'
    · have hc' : ¬ (via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size)) := by
        rw [hsize]; exact hc
      refine WordEffect.none ?_ ?_ (fun v hv => mem_of_mem_filter' hv) (fun h => h) ?_ (fun h => h) ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · show (if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) then 0
          else s.word l) = s.word l
        exact if_neg hc'
      · show (if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) then 0
          else s.durable l) = s.durable l
        exact if_neg hc'
      · rintro ⟨y, hy, hr⟩
        rw [hx] at hy
        cases hy
        exact hc hr
  | persist c via =>
    obtain ⟨_, x, hx, _⟩ := hm
    have hsize : (s.cells via.loc).elim 1 (fun cell => cell.size) = x.size := by rw [hx]; rfl
    by_cases hc : via.loc ≤ l ∧ l < via.loc + x.size
    · have hc' : via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) := by
        rw [hsize]; exact hc
      refine WordEffect.persist rfl ?_
        (fun v => not_mem_filter_of (c := fun p => via.loc ≤ p.1 ∧ p.1 < via.loc + (s.cells via.loc).elim 1
          (fun cell => cell.size)) hc') (fun h => h) (fun h => h) ⟨x, hx, hc⟩ (fun h => by cases h)
      show (if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) then s.word l
        else s.durable l) = s.word l
      exact if_pos hc'
    · have hc' : ¬ (via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size)) := by
        rw [hsize]; exact hc
      refine WordEffect.none rfl ?_ (fun v hv => mem_of_mem_filter' hv) (fun h => h) (fun h => h) ?_ ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · show (if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) then s.word l
          else s.durable l) = s.durable l
        exact if_neg hc'
      · rintro ⟨y, hy, hr⟩
        rw [hx] at hy
        cases hy
        exact hc hr
  | fault l' v =>
    by_cases hl : l' = l
    · refine WordEffect.set v ?_ ?_ (fun v' => not_mem_filter_of (c := fun p => p.1 = l') hl.symm) hl rfl
        (fun h => h) (fun h => by cases h)
      · show (if l = l' then v else s.word l) = v
        exact if_pos hl.symm
      · show (if l = l' then v else s.durable l) = v
        exact if_pos hl.symm
    · refine WordEffect.none ?_ ?_ (fun v hv => mem_of_mem_filter' hv) (fun h => h) hl (fun h => h) ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · show (if l = l' then v else s.word l) = s.word l
        exact if_neg fun e => hl e.symm
      · show (if l = l' then v else s.durable l) = s.durable l
        exact if_neg fun e => hl e.symm
  | crash => exact WordEffect.crash (Or.inl rfl) rfl rfl rfl
  | crashWarm => exact WordEffect.crash (Or.inr rfl) rfl rfl rfl
  | writeBack l' =>
    by_cases hl : l' = l
    · refine WordEffect.persist rfl ?_ (fun v => not_mem_filter_of (c := fun p => p.1 = l') hl.symm) (fun h => h)
        (fun h => h) hl (fun h => by cases h)
      show (if l = l' then s.word l' else s.durable l) = s.word l
      rw [if_pos hl.symm, hl]
    · refine WordEffect.none rfl ?_ (fun v hv => mem_of_mem_filter' hv) (fun h => h) (fun h => h) hl
        ⟨(fun h => by cases h), (fun h => by cases h)⟩
      show (if l = l' then s.word l' else s.durable l) = s.durable l
      exact if_neg fun e => hl e.symm
  | drainDev l' =>
    by_cases hl : l' = l
    · obtain ⟨c0, v0, e0, hp, hloc0, _⟩ := hm
      obtain ⟨p0, hp0⟩ : ∃ p0, s.devPending.find? (fun p => p.2.2.loc = l') = some p0 :=
        Option.isSome_iff_exists.mp
          ((List.find?_isSome (p := fun p : Ctx × Cap × Event => decide (p.2.2.loc = l'))).mpr
            ⟨(c0, v0, e0), List.mem_of_find?_eq_some hp, decide_eq_true hloc0⟩)
      obtain ⟨c1, _, E1⟩ := p0
      refine WordEffect.write E1.value ?_ rfl (by
        intro v' hv
        have hv' : (l, v') ∈ (s.devPending.find? (fun p => p.2.2.loc = l')).elim s.dirty
            (fun p => (l', p.2.2.value) :: s.dirty) := hv
        rw [hp0] at hv'
        exact (List.mem_cons.mp hv').elim (fun h => Or.inl (Prod.mk.inj h).2) Or.inr) hl ?_
        (fun h => h) (fun h => h)
        (fun h => by cases h)
      · show (if l = l' then ((s.devPending.find? (fun p => p.2.2.loc = l')).elim (s.word l)
          (fun p => p.2.2.value)) else s.word l) = E1.value
        rw [if_pos hl.symm, hp0]
        rfl
      · show ((s.devPending.find? (fun p => p.2.2.loc = l')).elim (s.word l') (fun p => p.2.2.value)) = E1.value
        rw [hp0]
        rfl
    · refine WordEffect.none ?_ rfl (by
        intro v hv
        have hv' : (l, v) ∈ (s.devPending.find? (fun p => p.2.2.loc = l')).elim s.dirty
            (fun p => (l', p.2.2.value) :: s.dirty) := hv
        cases hf : s.devPending.find? (fun p => p.2.2.loc = l') with
        | none => rw [hf] at hv'; simpa only [Option.elim_none] using hv'
        | some p0 =>
          rw [hf] at hv'
          rcases List.mem_cons.mp hv' with h | h
          · exact absurd (Prod.mk.inj h).1 (fun hh => hl hh.symm)
          · exact h) (fun h => hl h) (fun h => h) (fun h => h)
        ⟨(fun h => by cases h), (fun h => by cases h)⟩
      show (if l = l' then ((s.devPending.find? (fun p => p.2.2.loc = l')).elim (s.word l)
        (fun p => p.2.2.value)) else s.word l) = s.word l
      exact if_neg (fun h => hl h.symm)
  | undWrite l' v' => exact False.elim hm
  | restore snap => exact absurd rfl (hr snap)
  | resetDev d =>
    by_cases hsets : ∃ b cell, s.cells b = some cell ∧ s.creator b cell.gen = d ∧ b ≤ l ∧ l < b + cell.size
    · obtain ⟨b, cell, hb, hcreator, hle, hlt⟩ := hsets
      have hdev : (List.range (l + 1)).any (fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size) | none => false) = true :=
        List.any_eq_true.mpr ⟨b, List.mem_range.mpr (Nat.lt_succ_of_le hle), by simp only [hb]; exact decide_eq_true ⟨hcreator, hlt⟩⟩
      refine WordEffect.set 0 ?_ ?_ (fun v hv => not_mem_filter_of (c := fun p => (List.range (p.1 + 1)).any (fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ p.1 < b + cell.size) | none => false)) hdev hv)
        ⟨b, cell, hb, hcreator, hle, hlt⟩ rfl (fun h => by cases h) (fun h => by cases h)
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size) | none => false) then 0 else s.word l) = 0
        exact if_pos hdev
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size) | none => false) then 0 else s.durable l) = 0
        exact if_pos hdev
    · have hdev : ¬ (List.range (l + 1)).any (fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size) | none => false) := by
        intro hdev
        apply hsets
        obtain ⟨b, hb, hbtrue⟩ := List.any_eq_true.mp hdev
        cases hc : s.cells b with
        | none => simp only [hc] at hbtrue; cases hbtrue
        | some cell =>
          simp only [hc] at hbtrue
          exact ⟨b, cell, hc, (decide_eq_true_eq.mp hbtrue).1,
            Nat.le_of_lt_succ (List.mem_range.mp hb), (decide_eq_true_eq.mp hbtrue).2⟩
      refine WordEffect.none ?_ ?_ (fun v hv => mem_of_mem_filter' hv) (fun h => h) hsets (fun h => by cases h) ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size) | none => false) then 0 else s.word l) = s.word l
        exact if_neg hdev
      · show (if (List.range (l + 1)).any (fun b => match s.cells b with
            | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size) | none => false) then 0 else s.durable l) = s.durable l
        exact if_neg hdev
  | drainDevTo c via ev v =>
    by_cases hl : l = ev.loc
    · subst hl
      refine WordEffect.write v (by dsimp only [Step.apply, upd]; exact if_pos rfl) rfl ?_ rfl rfl (fun h => h) (fun h => h) (fun h => by cases h)
      intro v' hv'
      rcases List.mem_cons.mp hv' with h | h
      · exact Or.inl (Prod.mk.inj h).2
      · exact Or.inr h
    · refine WordEffect.none ?_ rfl (fun v hv => (List.mem_cons.mp hv).elim
        (fun h => absurd (Prod.mk.inj h).1 hl) id) (fun h => hl h.symm) (fun h => h) (fun h => h)
        ⟨(fun h => by cases h), (fun h => by cases h)⟩
      show (upd s.word ev.loc v) l = s.word l
      exact if_neg hl
  | _ => exact WordEffect.none rfl rfl (fun _ h => h) (fun h => h) (fun h => h) (fun h => h) ⟨(fun h => by cases h), (fun h => by cases h)⟩

end Gabbro.Core.Ref
