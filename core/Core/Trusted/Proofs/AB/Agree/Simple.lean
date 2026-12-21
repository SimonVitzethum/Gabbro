module

public import Core.Trusted.Proofs.AB.Run.Theorem
public import Core.Trusted.Proofs.AB.Runtime.Alloc
public import Core.Trusted.Proofs.AB.Runtime.Lock
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Reach

/-
  The two machines agree on the legs they both state: where a run of A keeps a leg as A states it, the reading
  of the run keeps the leg as B states it. A wrong statement on one side shows as an agreement that cannot be
  proved. Here the legs whose B form reads a single event: the declared clauses, the declared releases, the
  declared reach, typed memory, spatial safety, constant time and no downward flow of sends.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Every declared clause holds in the reading of a run in which every clause holds. -/
theorem agree_clauses {dom : Ctx → Domain} {run : Run} (h : ClausesHold (State.empty dom dR) run) :
    ClausesKept (readX dom dR run) := by
  intro i c holds he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have h' := allSteps_at h hk
  generalize run[i] = r at hstep h'
  cases r with
  | clause c' b =>
    cases hstep
    exact h'
  | _ => cases hstep

/-- Every release of the reading of a run that releases only where it declares is declared. -/
theorem agree_releases {decl : Decl} {dom : Ctx → Domain} {run : Run}
    (h : ReleasesDeclared decl (State.empty dom dR) run) : (readX dom dR run).ReleasesDeclared decl.release := by
  intro i c m ch a he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have h' := allSteps_at h hk
  generalize run[i] = r at hstep h'
  cases r with
  | send c' m' ch' rel a' =>
    cases hstep
    exact h' rfl
  | _ => cases hstep

/-- The reading of a run that keeps the declared reach keeps it. -/
theorem agree_reach {decl : Decl} {dom : Ctx → Domain} {run : Run} (h : ReachKept decl (State.empty dom dR) run) :
    (readX dom dR run).ReachKept decl.reach decl.outside := by
  intro i e he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have h' := allSteps_at h hk
  subst hstep
  generalize run[i] = r at h'
  cases r <;> first | exact h' | trivial

/-- One step leaves the creator of a creation recorded, unless it creates the cell
    at that base and generation (the creator step of `NoLeakParts`, restated here
    to keep the import order). -/
theorem creator_apply_step (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (base g : Nat) :
    (Step.apply s r).creator base g = s.creator base g ∨
      (∃ c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂,
        r = .alloc c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ ∧
        (s.cells base).elim 0 (fun cell => cell.gen + 1) = g) ∨
      ∃ c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ cv,
        r = .allocFresh c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ cv ∧
        (s.cells base).elim 0 (fun cell => cell.gen + 1) = g := by
  cases r with
  | access c via ev a' d' => exact Or.inl rfl
  | alloc c₂ b₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ =>
    show (if base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1) then c₂
      else s.creator base g) = _ ∨ _
    by_cases h : base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1)
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, shp₂, rfl, rfl⟩)
    · rw [if_neg h]
      exact Or.inl rfl
  | allocFresh c₂ b₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ cv =>
    show (if base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1) then c₂
      else s.creator base g) = _ ∨ _ ∨ _
    by_cases h : base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1)
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, shp₂, cv, rfl, rfl⟩)
    · rw [if_neg h]
      exact Or.inl rfl
  | restore snap => exact (hr snap rfl).elim
  | _ => exact Or.inl rfl

/-- A live cell after one step was already there with the same generation before it, or the
    step is the allocation that created it at that base. -/
theorem cells_before_of_after {s : State} {r : Step} {loc : Nat} {cell : Cell}
    (hr : ∀ snap : Snap, r ≠ .restore snap)
    (h : (Step.apply s r).cells loc = some cell) (hlive : cell.state = .live) :
    (∃ cell0, s.cells loc = some cell0 ∧ cell0.gen = cell.gen ∧ cell0.state = .live) ∨
    (∃ c₂ sz lb kd p du ly ex shp, r = .alloc c₂ loc sz lb kd p du ly ex shp ∧
      (s.cells loc).elim 0 (fun c0 => c0.gen + 1) = cell.gen) ∨
    (∃ c₂ sz lb kd p du ly ex shp cv, r = .allocFresh c₂ loc sz lb kd p du ly ex shp cv ∧
      (s.cells loc).elim 0 (fun c0 => c0.gen + 1) = cell.gen) := by
  cases ht : touchesCells r with
  | false =>
    rw [apply_cells_other _ _ ht] at h
    exact Or.inl ⟨cell, h, rfl, hlive⟩
  | true =>
    cases r with
    | alloc c b sz lb kd p du ly ex shp =>
      rw [apply_alloc_cells] at h
      split at h
      · next hb =>
        subst hb
        cases h
        exact Or.inr (Or.inl ⟨c, sz, lb, kd, p, du, ly, ex, shp, rfl, rfl⟩)
      · exact Or.inl ⟨cell, h, rfl, hlive⟩
    | free c via dur shp =>
      rw [apply_free_cells] at h
      split at h
      · next hb =>
        subst hb
        cases hc : s.cells via.loc with
        | none =>
          rw [hc] at h
          cases h
        | some cell' =>
          rw [hc] at h
          cases h
          cases hlive
      · exact Or.inl ⟨cell, h, rfl, hlive⟩
    | quarantine c via =>
      rw [apply_quarantine_cells] at h
      split at h
      · next hb =>
        cases hc : s.cells via.loc with
        | none =>
          rw [hc] at h
          cases h
        | some cell' =>
          rw [hc] at h
          cases h
          cases hlive
      · exact Or.inl ⟨cell, h, rfl, hlive⟩
    | revoke c via =>
      rw [apply_revoke_cells] at h
      split at h
      · next hb =>
        cases hc : s.cells via.loc with
        | none =>
          rw [hc] at h
          cases h
        | some cell' =>
          rw [hc] at h
          cases h
          cases hlive
      · exact Or.inl ⟨cell, h, rfl, hlive⟩
    | crash =>
      rw [apply_crash_cells] at h
      cases hc : s.cells loc with
      | none =>
        rw [hc] at h
        cases h
      | some cell' =>
        rw [hc] at h
        cases h
        cases hlive
    | allocFresh c b sz lb kd p du ly ex shp cv =>
      rw [apply_allocFresh_cells] at h
      split at h
      · next hb =>
        subst hb
        cases h
        exact Or.inr (Or.inr ⟨c, sz, lb, kd, p, du, ly, ex, shp, cv, rfl, rfl⟩)
      · exact Or.inl ⟨cell, h, rfl, hlive⟩
    | crashWarm =>
      rw [apply_crashWarm_cells] at h
      cases hc : s.cells loc with
      | none =>
        rw [hc] at h
        cases h
      | some cell' =>
        rw [hc] at h
        cases h
        cases hlive
    | restore snap => exact (hr snap rfl).elim
    | _ => cases ht
/-- The creator of a live cell recorded at `i` allocated it in the reading, by that
    context and with that generation. -/
theorem creator_reading_alloc {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ {i : Nat}, i ≤ run.length → ∀ {c : Ctx} {via : Cap},
      ((State.empty dom dR).after (run.take i)).creator via.loc via.gen = c →
      (∃ cell, ((State.empty dom dR).after (run.take i)).cells via.loc = some cell ∧
        cell.gen = via.gen ∧ cell.state = .live) →
      ∃ a size owner label kind purpose dur ly shp, a < i ∧
        ((readX dom dR run).event a =
          some (.alloc c via.loc size via.gen owner label kind purpose dur ly shp) ∨
        ∃ cv, (readX dom dR run).event a =
          some (.allocFresh c via.loc size via.gen owner label kind purpose dur ly shp cv)) := by
  intro i
  induction i with
  | zero =>
    intro _ c via _ hcell
    obtain ⟨cell, hcell, -, -⟩ := hcell
    cases hcell
  | succ i ih =>
    intro hi c via hcr hcell
    have hnl : i < run.length := by omega
    obtain ⟨cell, hcell, hgen, hlive⟩ := hcell
    rw [after_succ _ run hnl] at hcr hcell
    have halloc_ev : ∀ {c₂ : Ctx} {sz : Nat} {lb : Label} {kd : Kind} {p du : Nat}
        {ly : Nat → Option (Nat × Nat)} {ex : Bool} {shp : Nat},
        run[i]? = some (.alloc c₂ via.loc sz lb kd p du ly ex shp) →
        (((State.empty dom dR).after (run.take i)).cells via.loc).elim 0
          (fun c0 => c0.gen + 1) = via.gen → c₂ = c →
        ∃ a size owner label kind purpose dur ly shp, a < i + 1 ∧
          ((readX dom dR run).event a =
            some (.alloc c via.loc size via.gen owner label kind purpose dur ly shp) ∨
          ∃ cv, (readX dom dR run).event a =
            some (.allocFresh c via.loc size via.gen owner label kind purpose dur ly shp cv)) := by
      intro c₂ sz lb kd p du ly ex shp hri helim hc2
      refine ⟨i, sz, ((State.empty dom dR).after (run.take i)).dom c₂, lb, toCellKind kd ex, p, du, ly,
        shp, by omega, Or.inl ?_⟩
      subst hc2
      show (readRun (State.empty dom dR) [] run)[i]? =
        some (.alloc c₂ via.loc sz via.gen
          (((State.empty dom dR).after (run.take i)).dom c₂) lb (toCellKind kd ex) p du ly shp)
      rw [reading_at_step hri]
      simp only [readStep, helim]
    have hallocFresh_ev : ∀ {c₂ : Ctx} {sz : Nat} {lb : Label} {kd : Kind} {p du : Nat}
        {ly : Nat → Option (Nat × Nat)} {ex : Bool} {shp : Nat} {cv : Loc → Nat},
        run[i]? = some (.allocFresh c₂ via.loc sz lb kd p du ly ex shp cv) →
        (((State.empty dom dR).after (run.take i)).cells via.loc).elim 0
          (fun c0 => c0.gen + 1) = via.gen → c₂ = c →
        ∃ a size owner label kind purpose dur ly shp, a < i + 1 ∧
          ((readX dom dR run).event a =
            some (.alloc c via.loc size via.gen owner label kind purpose dur ly shp) ∨
          ∃ cv, (readX dom dR run).event a =
            some (.allocFresh c via.loc size via.gen owner label kind purpose dur ly shp cv)) := by
      intro c₂ sz lb kd p du ly ex shp cv hri helim hc2
      refine ⟨i, sz, ((State.empty dom dR).after (run.take i)).dom c₂, lb, toCellKind kd ex, p, du, ly,
        shp, by omega, Or.inr ⟨cv, ?_⟩⟩
      subst hc2
      show (readRun (State.empty dom dR) [] run)[i]? =
        some (.allocFresh c₂ via.loc sz via.gen
          (((State.empty dom dR).after (run.take i)).dom c₂) lb (toCellKind kd ex) p du ly shp cv)
      rw [reading_at_step hri]
      simp only [readStep, helim]
    rcases creator_apply_step ((State.empty dom dR).after (run.take i)) run[i]
        (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) via.loc via.gen with
      hleft | ⟨c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, hr, helim⟩ |
      ⟨c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, cv₂, hr, helim⟩
    · -- creator before the step, and the cell was already there or the step created it
      have hcri : ((State.empty dom dR).after (run.take i)).creator via.loc via.gen = c :=
        hleft.symm.trans hcr
      rcases cells_before_of_after (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) hcell hlive with
        ⟨cell0, hc0, hg0, hl0⟩ |
        ⟨c₂, sz, lb, kd, p, du, ly, ex, shp, hr, helim⟩ |
        ⟨c₂, sz, lb, kd, p, du, ly, ex, shp, cv, hr, helim⟩
      · obtain ⟨a, size, owner, label, kind, purpose, dur, ly, shp, ha, hev⟩ :=
          ih (by omega) hcri ⟨cell0, hc0, hg0.trans hgen, hl0⟩
        exact ⟨a, size, owner, label, kind, purpose, dur, ly, shp, by omega, hev⟩
      · have hri : run[i]? = some (.alloc c₂ via.loc sz lb kd p du ly ex shp) := by
          rw [List.getElem?_eq_getElem hnl, hr]
        have hc2 : c₂ = c := by
          have hcc : (Step.apply ((State.empty dom dR).after (run.take i))
              (Step.alloc c₂ via.loc sz lb kd p du ly ex shp)).creator via.loc via.gen = c₂ := by
            show (if via.loc = via.loc ∧ via.gen =
                (((State.empty dom dR).after (run.take i)).cells via.loc).elim 0
                  (fun c0 => c0.gen + 1) then c₂ else _) = c₂
            rw [if_pos ⟨rfl, hgen.symm.trans helim.symm⟩]
          rw [← hr] at hcc
          exact hcc.symm.trans hcr
        exact halloc_ev hri (helim.trans hgen) hc2
      · have hri : run[i]? = some (.allocFresh c₂ via.loc sz lb kd p du ly ex shp cv) := by
          rw [List.getElem?_eq_getElem hnl, hr]
        have hc2 : c₂ = c := by
          have hcc : (Step.apply ((State.empty dom dR).after (run.take i))
              (Step.allocFresh c₂ via.loc sz lb kd p du ly ex shp cv)).creator via.loc via.gen = c₂ := by
            show (if via.loc = via.loc ∧ via.gen =
                (((State.empty dom dR).after (run.take i)).cells via.loc).elim 0
                  (fun c0 => c0.gen + 1) then c₂ else _) = c₂
            rw [if_pos ⟨rfl, hgen.symm.trans helim.symm⟩]
          rw [← hr] at hcc
          exact hcc.symm.trans hcr
        exact hallocFresh_ev hri (helim.trans hgen) hc2
    · -- the step is the creating allocation
      have hri : run[i]? = some (.alloc c₂ via.loc s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂) := by
        rw [List.getElem?_eq_getElem hnl, hr]
      have hc2 : c₂ = c := by
        have hcc : (Step.apply ((State.empty dom dR).after (run.take i))
            (Step.alloc c₂ via.loc s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂)).creator via.loc via.gen = c₂ := by
          show (if via.loc = via.loc ∧ via.gen =
              (((State.empty dom dR).after (run.take i)).cells via.loc).elim 0
                (fun c0 => c0.gen + 1) then c₂ else _) = c₂
          rw [if_pos ⟨rfl, helim.symm⟩]
        rw [← hr] at hcc
        exact hcc.symm.trans hcr
      exact halloc_ev hri helim hc2
    · -- the step is the creating allocation with free contents
      have hri : run[i]? = some (.allocFresh c₂ via.loc s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ cv₂) := by
        rw [List.getElem?_eq_getElem hnl, hr]
      have hc2 : c₂ = c := by
        have hcc : (Step.apply ((State.empty dom dR).after (run.take i))
            (Step.allocFresh c₂ via.loc s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ cv₂)).creator via.loc via.gen = c₂ := by
          show (if via.loc = via.loc ∧ via.gen =
              (((State.empty dom dR).after (run.take i)).cells via.loc).elim 0
                (fun c0 => c0.gen + 1) then c₂ else _) = c₂
          rw [if_pos ⟨rfl, helim.symm⟩]
        rw [← hr] at hcc
        exact hcc.symm.trans hcr
      exact hallocFresh_ev hri helim hc2

/-- Every access of the reading of a memory-safe run lies in the extent of the cell its handle names, and
    writes only through a writable handle. -/
theorem agree_spatial {dom : Ctx → Domain} {run : Run} (h : MemorySafe (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    Spatial (readX dom dR run) := by
  refine ⟨⟨fun i hd e a d he => ?_, fun i hd e he => ?_⟩,
    fun i c a b dur fa fb he hx hhx => ?_⟩
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | access c via ev a' d' =>
      cases hstep
      obtain ⟨⟨_, cell, hcell, _, hgen⟩, hloc, cell', hcell', hlo, hhi, hw, _, hexec, _⟩ := hms
      rw [hcell] at hcell'
      cases hcell'
      obtain ⟨n, c', du, shp', hnlt, hev⟩ := cells_created_kind dom run hres i (Nat.le_of_lt hk) via.loc cell hcell
      have hbdd : via.loc + cell.size ≤ 2 ^ 64 := by
        rcases hev with hev | ⟨cv, hev⟩
        · obtain ⟨hnl, hsn⟩ := reading_at hev
          have hmsn := allSteps_at h hnl
          revert hsn hmsn
          generalize run[n] = rn
          intro hsn hmsn
          cases rn with
          | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
            injection hsn with _ hb0 hs0 _ _ _ _ _ _ _
            rw [hb0, hs0]
            exact hmsn.2.2.2.2.1
          | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp cv0 =>
            cases hsn
          | _ => cases hsn
        · obtain ⟨hnl, hsn⟩ := reading_at hev
          have hmsn := allSteps_at h hnl
          revert hsn hmsn
          generalize run[n] = rn
          intro hsn hmsn
          cases rn with
          | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
            cases hsn
          | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp cv0 =>
            simp only [readStep] at hsn
            injection hsn with _ hb0 hs0 _ _ _ _ _ _ _ _
            rw [hb0, hs0]
            exact hmsn.2.2.2.2.1
          | _ => cases hsn
      refine ⟨hw, hloc, n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
        ?_, hlo, hhi, hnlt, hbdd, fun hw2 hk => ?_⟩
      · rcases hev with hev | ⟨cv, hev⟩
        · refine Or.inl ⟨c', du, cell.layout, shp', ?_⟩
          show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hev]
          show some (Ev.alloc c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp') =
            some (Ev.alloc c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp')
          rw [hgen]
        · refine Or.inr ⟨c', du, cell.layout, shp', cv, ?_⟩
          show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hev]
          show some (Ev.allocFresh c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp' cv) =
            some (Ev.allocFresh c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp' cv)
          rw [hgen]
      · cases hkind : cell.kind <;> cases hex : cell.exec
        · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
          cases hk
        · have hbad := hexec hw2
          rw [hex] at hbad
          cases hbad
        · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
          cases hk
        · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
          cases hk
        · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
          cases hk
        · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
          cases hk
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | devWrite c via ev =>
      cases hstep
      obtain ⟨_, ⟨_, cell, hcell, _, hgen⟩, hloclt, cell', hcell', hlo, hhi, hwr, _, hexec, hfit⟩ := hms
      rw [hcell] at hcell'
      cases hcell'
      obtain ⟨n, c', du, shp', hnlt, hev⟩ := cells_created_kind dom run hres i (Nat.le_of_lt hk) via.loc cell hcell
      have hbdd : via.loc + cell.size ≤ 2 ^ 64 := by
        rcases hev with hev | ⟨cv, hev⟩
        · obtain ⟨hnl, hsn⟩ := reading_at hev
          have hmsn := allSteps_at h hnl
          revert hsn hmsn
          generalize run[n] = rn
          intro hsn hmsn
          cases rn with
          | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
            simp only [readStep, Option.some.injEq, Ev.alloc.injEq] at hsn
            obtain ⟨_, hb0, hs0, -⟩ := hsn
            rw [hb0, hs0]
            exact hmsn.2.2.2.2.1
          | _ => simp only [readStep, Option.some.injEq, reduceCtorEq] at hsn
        · obtain ⟨hnl, hsn⟩ := reading_at hev
          have hmsn := allSteps_at h hnl
          revert hsn hmsn
          generalize run[n] = rn
          intro hsn hmsn
          cases rn with
          | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp cv0 =>
            simp only [readStep, Option.some.injEq, Ev.allocFresh.injEq] at hsn
            obtain ⟨_, hb0, hs0, -⟩ := hsn
            rw [hb0, hs0]
            exact hmsn.2.2.2.2.1
          | _ => simp only [readStep, Option.some.injEq, reduceCtorEq] at hsn
      rcases hev with hev | ⟨cv, hev⟩
      · refine ⟨fun _ => hwr, hloclt, n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
          Or.inl ⟨c', du, cell.layout, shp', ?_⟩, hlo, hhi, hnlt, hbdd, fun hw2 hk => ?_⟩
        · show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hev]
          show some (Ev.alloc c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec)
              cell.purpose du cell.layout shp') =
            some (Ev.alloc c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec)
              cell.purpose du cell.layout shp')
          rw [hgen]
        · cases hkind : cell.kind <;> cases hex : cell.exec
          · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
            cases hk
          · rw [hex] at hexec
            cases hexec
          · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
            cases hk
          · rw [hex] at hexec
            cases hexec
          · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
            cases hk
          · rw [hex] at hexec
            cases hexec
      · refine ⟨fun _ => hwr, hloclt, n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
          Or.inr ⟨c', du, cell.layout, shp', cv, ?_⟩, hlo, hhi, hnlt, hbdd, fun hw2 hk => ?_⟩
        · show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hev]
          show some (Ev.allocFresh c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec)
              cell.purpose du cell.layout shp' cv) =
            some (Ev.allocFresh c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec)
              cell.purpose du cell.layout shp' cv)
          rw [hgen]
        · cases hkind : cell.kind <;> cases hex : cell.exec
          · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
            cases hk
          · rw [hex] at hexec
            cases hexec
          · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
            cases hk
          · rw [hex] at hexec
            cases hexec
          · simp only [toCellKind, CellKind.withExec, hkind, hex] at hk
            cases hk
          · rw [hex] at hexec
            cases hexec
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at h hk
    have sized : ∀ x : Cap, Usable ((State.empty dom dR).after (run.take i)) c x →
        (∃ cell, ((State.empty dom dR).after (run.take i)).cells x.loc = some cell ∧ 0 < cell.size) →
        ∃ n size owner label kind purpose, (readX dom dR run).Created n (toHandle x).base size (toHandle x).gen
          owner label kind purpose ∧ 0 < size ∧ n < i := by
      intro x hu hpos
      obtain ⟨_, cell, hcell, _, hgen⟩ := hu
      obtain ⟨cell', hcell', hpos'⟩ := hpos
      rw [hcell] at hcell'
      cases hcell'
      obtain ⟨n, c', o, k, p, du, shp, hnlt, hev⟩ := cells_created dom run hres i (Nat.le_of_lt hk) x.loc cell hcell
      refine ⟨n, cell.size, o, cell.label, k, p, ?_, hpos', hnlt⟩
      rcases hev with hev | ⟨cv, hev⟩
      · refine Or.inl ⟨c', du, cell.layout, shp, ?_⟩
        show (readRun (State.empty dom dR) [] run)[n]? = _
        rw [hev]
        show some (Ev.alloc c' x.loc cell.size cell.gen o cell.label k p du cell.layout shp) =
          some (Ev.alloc c' x.loc cell.size x.gen o cell.label k p du cell.layout shp)
        rw [hgen]
      · refine Or.inr ⟨c', du, cell.layout, shp, cv, ?_⟩
        show (readRun (State.empty dom dR) [] run)[n]? = _
        rw [hev]
        show some (Ev.allocFresh c' x.loc cell.size cell.gen o cell.label k p du cell.layout shp cv) =
          some (Ev.allocFresh c' x.loc cell.size x.gen o cell.label k p du cell.layout shp cv)
      obtain ⟨n, c', o, k, p, du, shp, hnlt, hev⟩ := cells_created dom run hres i (Nat.le_of_lt hk) x.loc cell hcell
      refine ⟨n, cell.size, o, cell.label, k, p, ⟨c', du, cell.layout, shp, ?_⟩, hpos', hnlt⟩
      show (readRun (State.empty dom dR) [] run)[n]? = _
      rw [hev]
      show some (Ev.alloc c' x.loc cell.size cell.gen o cell.label k p du cell.layout shp) =
        some (Ev.alloc c' x.loc cell.size x.gen o cell.label k p du cell.layout shp)
      rw [hgen]
    generalize run[i] = r at hstep hms
    cases r with
    | ctEq c' a' b' d' =>
      cases hstep
      obtain ⟨hua, hub, hpa, hpb⟩ := hms
      rcases hhx with rfl | rfl
      · exact sized a' hua hpa
      · exact sized b' hub hpb
    | _ => cases hstep

/-- Every comparison of the reading of a run whose comparisons take the declared duration takes it. -/
theorem agree_constTime {d : Option Nat} {dom : Ctx → Domain} {run : Run}
    (h : Gabbro.Core.Ref.ConstTime d (State.empty dom dR) run) : Gabbro.Core.Axiomatic.ConstTime (readX dom dR run) d := by
  intro i c a b dur fa fb n he hn
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have h' := allSteps_at h hk
  generalize run[i] = r at hstep h'
  cases r with
  | ctEq c' a' b' dur' =>
    cases hstep
    exact h' n hn
  | _ => cases hstep

/-- Every send of the reading of a run without downward flow is a release or keeps its label within its
    channel. -/
theorem agree_noDownFlow {dom : Ctx → Domain} {run : Run}
    (h : Gabbro.Core.Ref.NoDownFlow (State.empty dom dR) run) : Gabbro.Core.Axiomatic.NoDownFlow (readX dom dR run) := by
  intro i c m ch rel a he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have h' := allSteps_at h hk
  generalize run[i] = r at hstep h'
  cases r with
  | send c' m' ch' rel' a' =>
    cases hstep
    exact h'
  | _ => cases hstep

end Gabbro.Core.AB
