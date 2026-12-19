module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemRunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Allocation helpers for the classification of `p_mem` over machine B: a cell
  recorded live at an index was allocated earlier with no crash since
  (`cellsAt_live`), the memory shape before an index whose earlier events are
  all classified is `0` (`shapeAt_eq_zero_mem`), and no allocation of a
  512-word cell at label `0` can fail at such an index when an earlier
  allocation of the acting context in the same segment is excluded
  (`mem_allocFail_absurd`).
-/

/-- A cell recorded at `i` and not freed was allocated at some earlier index,
    with no crash between that allocation and `i` (a crash frees every cell, and
    no free, quarantine or revoke at the base occurs before `i`). -/
theorem cellsAt_live {x : Execution} :
    ∀ (i b sz gen : Nat) (st : CellState),
      x.cellsAt i b = some (sz, gen, st) → st ≠ CellState.freed →
      (∀ j, j < i → (∀ c h d shp, x.event j ≠ some (.free c h d shp)) ∧
        (∀ c h shp, x.event j ≠ some (.quarantine c h shp)) ∧
        (∀ c h shp, x.event j ≠ some (.revoke c h shp))) →
      ∃ a c' owner label kind purpose dur ly shp,
        x.event a = some (.alloc c' b sz gen owner label kind purpose dur ly shp) ∧ a < i ∧
        ∀ k, a < k → k < i → x.event k ≠ some .crash := by
  intro i
  induction i with
  | zero =>
    intro b sz gen st h _ _
    simp only [Execution.cellsAt] at h
    cases h
  | succ i ih =>
    intro b sz gen st h hst hends
    have hstep : Execution.cellsStep (x.event i) (x.cellsAt i) b = some (sz, gen, st) := h
    have hendsi := hends i (Nat.lt_succ_self i)
    have hrestr : ∀ j, j < i → (∀ c h d shp, x.event j ≠ some (.free c h d shp)) ∧
        (∀ c h shp, x.event j ≠ some (.quarantine c h shp)) ∧
        (∀ c h shp, x.event j ≠ some (.revoke c h shp)) :=
      fun j hj => hends j (lt_trans hj (Nat.lt_succ_self i))
    have ihStep : ∀ {e0 : Ev}, x.event i = some e0 → e0 ≠ .crash →
        Execution.cellsStep (some e0) (x.cellsAt i) b = x.cellsAt i b →
        ∃ a c' owner label kind purpose dur ly shp,
          x.event a = some (.alloc c' b sz gen owner label kind purpose dur ly shp) ∧ a < i + 1 ∧
          ∀ k, a < k → k < i + 1 → x.event k ≠ some .crash := by
      intro e0 hev0 he0crash hstepEq
      have hstepi : x.cellsAt i b = some (sz, gen, st) := by
        have h2 := hstep
        rw [hev0, hstepEq] at h2
        exact h2
      obtain ⟨a, c', owner, label, kind, purpose, dur, ly, shp, ha, hai, hnc⟩ :=
        ih b sz gen st hstepi hst hrestr
      refine ⟨a, c', owner, label, kind, purpose, dur, ly, shp, ha,
        lt_trans hai (Nat.lt_succ_self i), ?_⟩
      intro k hak hki hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hki) with h | h
      · exact hnc k hak h hk
      · rw [h] at hk
        rw [hev0] at hk
        exact he0crash (Option.some.inj hk)
    cases hev : x.event i with
    | none =>
      simp only [Execution.cellsStep, hev] at hstep
      obtain ⟨a, c', owner, label, kind, purpose, dur, ly, shp, ha, hai, hnc⟩ :=
        ih b sz gen st hstep hst hrestr
      refine ⟨a, c', owner, label, kind, purpose, dur, ly, shp, ha, lt_trans hai (Nat.lt_succ_self i), ?_⟩
      intro k hak hki hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hki) with h | h
      · exact hnc k hak h hk
      · rw [h] at hk
        rw [hev] at hk
        cases hk
    | some e =>
      cases e with
      | alloc c' base0 sz0 gen0 owner label kind purpose dur ly shp =>
        by_cases hb : b = base0
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at hstep
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, -⟩ := hstep
          refine ⟨i, c', owner, label, kind, purpose, dur, ly, shp, ?_, Nat.lt_succ_self i,
            fun k hak hki _ => by omega⟩
          rw [hb]
          exact hev
        · exact ihStep hev (by intro hcr; cases hcr)
            (by simp only [Execution.cellsStep, hev, hb, ↓reduceIte])
      | free c h d shp =>
        exact (hendsi.1 c h d shp hev).elim
      | access h e a d =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | quarantine c h shp =>
        exact (hendsi.2.1 c h shp hev).elim
      | revoke c h shp =>
        exact (hendsi.2.2 c h shp hev).elim
      | crash =>
        exfalso
        cases hc : x.cellsAt i b with
        | none =>
          simp only [Execution.cellsStep, hev, hc, Option.map_none] at hstep
          cases hstep
        | some v =>
          obtain ⟨sz0, gen0, st0⟩ := v
          simp only [Execution.cellsStep, hev, hc, Option.map_some] at hstep
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          exact hst hstep.2.2.symm
      | send c m ch rel au =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | recv c m =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | grant c d h au =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | endCtx c =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | spawn c c' d =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | join c c' =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | switchDomain c d =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | clockRead c v =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | crypto c key nonce purpose algo dur nf =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | wrap c key dest =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | lockAcquire c l rank =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | lockRelease c l =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | ask c q =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | protect c h =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | ctEq c a b' dur' fa fb =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | fence c order =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | erase c h =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | mark c p =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | require c p =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | persist c h =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | clause c holds =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | share c d h =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | fault l v =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | lockWait c l =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | tick c dur' rd =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | touch c cell w =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | spec c pc n cell w sc ds =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | noise cell w =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | writeBack l =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | glitch c pc r v h =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | preempt c c' hs =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | allocFail c sz0 lb kd pu dur' ly exb =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | devWrite hh ev =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | drainDev l =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])
      | flushDev c l g =>
        exact ihStep hev (by intro hcr; cases hcr) (by simp only [Execution.cellsStep, hev])

/-- The memory shape before an index whose earlier events are all classified is
    `0`: classified allocations carry shape `0`, no classified event frees, and
    every other classified event leaves the shape unchanged. -/
theorem shapeAt_eq_zero_mem {base : Nat} {x : Execution} {i : Nat}
    (hup : ∀ j e, j < i → x.event j = some e → BEventFormMem base e) :
    x.shapeAt i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hih : x.shapeAt i = 0 :=
      ih (fun j e hj he => hup j e (Nat.lt_succ_of_lt hj) he)
    show (match x.event i with
      | some (.alloc _ _ _ _ _ _ _ _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.free _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.grant _ _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.share _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.quarantine _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.revoke _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.endCtx _ sh) => joinLabel (x.shapeAt i) sh
      | some (.switchDomain _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.preempt _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | _ => x.shapeAt i) = 0
    cases hev : x.event i with
    | none =>
      exact hih
    | some e =>
      have hform := hup i e (Nat.lt_succ_self i) hev
      rcases hform with ⟨b, gen, owner, d, rfl, -⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ |
        ⟨b, g, rf, v, d, rfl⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl |
        ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
        ⟨l, rfl⟩ | ⟨l', rfl⟩
      · show joinLabel (x.shapeAt i) 0 = 0
        rw [hih]
        exact joinLabel_zero_zero
      · exact hih
      · exact hih
      · exact hih
      · exact hih
      · exact hih
      · exact hih
      · exact hih
      · exact hih
      · exact hih
      · exact hih
      · exact hih
      · exact hih

/-- No allocation of a 512-word cell at label `0` can fail at index `i` in an
    execution whose earlier events are classified (`hup`) and in which an
    earlier allocation of the acting context in the same segment is excluded
    (`hcapContra`, from the empty handle register): the base `0` admits, the
    durable region is empty, and every live cell before `i` was allocated by
    context `0` in an earlier segment or after `512`, contradicting the failure
    hypothesis of `Emits.allocFail`. -/
theorem mem_allocFail_absurd {base : Nat} {x : Execution} {hw : Hw} (hdur : x.durRegion = none)
    {c : Ctx} (hc0 : c = 0) {i : Nat}
    (hfail : ¬ ∃ b0, (0 < 512 → 512 % hw.pageWords = 0 → b0 % hw.pageWords = 0) ∧
      b0 + 512 ≤ 2 ^ 64 ∧
      (∀ b sz gen st, x.cellsAt i b = some (sz, gen, st) → st ≠ CellState.freed →
        b + sz ≤ b0 ∨ b0 + 512 ≤ b) ∧
      (∀ gen, ¬ ∃ sz st, x.cellsAt i b0 = some (sz, gen, st) ∧ st ≠ CellState.freed) ∧
      (∀ b n, x.durRegion = some (b, n) → b0 + 512 ≤ b ∨ b + n ≤ b0 ∨ (b0 = b ∧ 512 = n)))
    (hup : ∀ j e, j < i → x.event j = some e → BEventFormMem base e)
    (hcapContra : ∀ b g owner d shp a,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) → a < i →
      (∀ k, a < k → k < i → x.event k ≠ some .crash) → False) : False := by
  have hcontra : ∀ b sz gen st, x.cellsAt i b = some (sz, gen, st) →
      st ≠ CellState.freed → b < 512 → False := by
    intro b sz gen st hcell hst hb512
    have hends : ∀ j, j < i → (∀ c h d shp, x.event j ≠ some (.free c h d shp)) ∧
        (∀ c h shp, x.event j ≠ some (.quarantine c h shp)) ∧
        (∀ c h shp, x.event j ≠ some (.revoke c h shp)) := by
      intro j hj
      refine ⟨?_, ?_, ?_⟩
      · intro c2 h d shp heq
        rcases hup j _ hj heq with ⟨b1, g1, o1, d1, heq1, -⟩ | ⟨d1, heq1⟩ | ⟨b1, g1, d1, heq1⟩ |
          ⟨b1, g1, rf, v, d1, heq1⟩ | ⟨d1, _rd, heq1⟩ | ⟨cell, w, heq1⟩ | heq1 |
          ⟨m, heq1, -, -⟩ | heq1 | ⟨pc, n, cell, w, sc, ds, heq1, -⟩ | ⟨cell, w, heq1⟩ |
          ⟨l, heq1⟩ | ⟨l', heq1⟩ <;> cases heq1
      · intro c2 h shp heq
        rcases hup j _ hj heq with ⟨b1, g1, o1, d1, heq1, -⟩ | ⟨d1, heq1⟩ | ⟨b1, g1, d1, heq1⟩ |
          ⟨b1, g1, rf, v, d1, heq1⟩ | ⟨d1, _rd, heq1⟩ | ⟨cell, w, heq1⟩ | heq1 |
          ⟨m, heq1, -, -⟩ | heq1 | ⟨pc, n, cell, w, sc, ds, heq1, -⟩ | ⟨cell, w, heq1⟩ |
          ⟨l, heq1⟩ | ⟨l', heq1⟩ <;> cases heq1
      · intro c2 h shp heq
        rcases hup j _ hj heq with ⟨b1, g1, o1, d1, heq1, -⟩ | ⟨d1, heq1⟩ | ⟨b1, g1, d1, heq1⟩ |
          ⟨b1, g1, rf, v, d1, heq1⟩ | ⟨d1, _rd, heq1⟩ | ⟨cell, w, heq1⟩ | heq1 |
          ⟨m, heq1, -, -⟩ | heq1 | ⟨pc, n, cell, w, sc, ds, heq1, -⟩ | ⟨cell, w, heq1⟩ |
          ⟨l, heq1⟩ | ⟨l', heq1⟩ <;> cases heq1
    obtain ⟨a, c', owner, label, kind, purpose, dur, ly, shp, ha, hai, hnc⟩ :=
      cellsAt_live i b sz gen st hcell hst hends
    rcases hup a _ hai ha with ⟨b1, g1, o1, d1, heq1, -⟩ | ⟨d1, heq1⟩ | ⟨b1, g1, d1, heq1⟩ |
      ⟨b1, g1, rf, v, d1, heq1⟩ | ⟨d1, _rd, heq1⟩ | ⟨cell, w, heq1⟩ | heq1 |
      ⟨m, heq1, -, -⟩ | heq1 | ⟨pc, n, cell, w, sc, ds, heq1, -⟩ | ⟨cell, w, heq1⟩ |
      ⟨l, heq1⟩ | ⟨l', heq1⟩
    · cases heq1
      exact hcapContra _ _ _ _ _ a (by rw [hc0]; exact ha) hai hnc
    · cases heq1
    · cases heq1
    · cases heq1
    · cases heq1
    · cases heq1
    · cases heq1
    · cases heq1
    · cases heq1
    · cases heq1
    · cases heq1
    · cases heq1
    · cases heq1
  apply hfail
  refine ⟨0, fun _ _ => Nat.zero_mod _, ?_, ?_, ?_, ?_⟩
  · show 0 + 512 ≤ 2 ^ 64
    calc 0 + 512 = 2 ^ 9 := rfl
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  · intro b sz gen st hcell hst
    by_cases hb : 512 ≤ b
    · exact Or.inr (by omega)
    · exact (hcontra b sz gen st hcell hst (by omega)).elim
  · intro gen hblocked
    obtain ⟨sz, st, hcell, hst⟩ := hblocked
    exact hcontra 0 sz gen st hcell hst (by omega)
  · intro b n hdn
    rw [hdur] at hdn
    cases hdn

end Gabbro.Core.Goal.M1.Inout
