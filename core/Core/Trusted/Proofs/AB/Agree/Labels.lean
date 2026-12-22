module

public import Core.Trusted.Proofs.AB.Agree.Once
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Proofs.AB.Run.Facts
public import Core.Trusted.Proofs.AB.Inv.Cells

/-
  A and B agree on the labels of cells: the label B finds for the handle of a usable cell is the label A
  keeps for the cell, since the reading creates every cell once. So a write of A within the label of its cell
  is one in B, and a handle A passes to an outside party within its clearance is one in B.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The label B finds for a handle of a cell A keeps in its generation is the cell's label. -/
theorem cellLabel_read {dom : Ctx → Domain} {run : Run} {τ : Nat} (hτ : τ ≤ run.length)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {via : Cap} {cell : Cell}
    (hcell : ((State.empty dom dR).after (run.take τ)).cells via.loc = some cell) (hgen : via.gen = cell.gen)
    (hst : cell.state ≠ CellState.freed) :
    ∀ lb, (readX dom dR run).CellLabel τ (toHandle via) lb → lb = cell.label := by
  obtain ⟨n, c', o, k, p, du, shp, hnlt, hev⟩ := cells_created dom run hres τ hτ via.loc cell hcell
  have hCreated : (readX dom dR run).Created n (toHandle via).base cell.size (toHandle via).gen
      o cell.label k p := by
    rcases hev with hev | ⟨cv, hev⟩
    · refine Or.inl ⟨c', du, cell.layout, shp, ?_⟩
      show (readRun (State.empty dom dR) [] run)[n]? =
        some (.alloc c' via.loc cell.size via.gen o cell.label k p du cell.layout shp)
      rw [hgen]
      exact hev
    · refine Or.inr ⟨c', du, cell.layout, shp, cv, ?_⟩
      show (readRun (State.empty dom dR) [] run)[n]? =
        some (.allocFresh c' via.loc cell.size via.gen o cell.label k p du cell.layout shp cv)
      rw [hgen]
      exact hev
  intro lb hlb
  rcases hlb with ⟨a, size, owner, kind, purpose, st, halt, hcr, -, -⟩ | ⟨hnone, -⟩
  · by_cases hna : a = n
    · subst hna
      rcases hev with hev | ⟨cv, hev⟩ <;>
        rcases hcr with ⟨c₁, d₁, y₁, shp₁, ha⟩ | ⟨c₁, d₁, y₁, shp₁, cv₁, ha⟩
      · have hn : (readX dom dR run).event a =
            some (.alloc c' via.loc cell.size via.gen o cell.label k p du cell.layout shp) := by
          show (readRun (State.empty dom dR) [] run)[a]? = _
          rw [hgen]; exact hev
        rw [hn] at ha; cases ha; rfl
      · have hn : (readX dom dR run).event a =
            some (.alloc c' via.loc cell.size via.gen o cell.label k p du cell.layout shp) := by
          show (readRun (State.empty dom dR) [] run)[a]? = _
          rw [hgen]; exact hev
        rw [hn] at ha; cases ha
      · have hn : (readX dom dR run).event a =
            some (.allocFresh c' via.loc cell.size via.gen o cell.label k p du cell.layout shp cv) := by
          show (readRun (State.empty dom dR) [] run)[a]? = _
          rw [hgen]; exact hev
        rw [hn] at ha; cases ha
      · have hn : (readX dom dR run).event a =
            some (.allocFresh c' via.loc cell.size via.gen o cell.label k p du cell.layout shp cv) := by
          show (readRun (State.empty dom dR) [] run)[a]? = _
          rw [hgen]; exact hev
        rw [hn] at ha; cases ha; rfl
    · exfalso
      rcases hev with hev | ⟨cv, hev⟩ <;>
        rcases hcr with ⟨c₁, d₁, y₁, shp₁, ha⟩ | ⟨c₁, d₁, y₁, shp₁, cv₁, ha⟩
      · have hn : (readX dom dR run).event n =
            some (.alloc c' via.loc cell.size via.gen o cell.label k p du cell.layout shp) := by
          show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hgen]; exact hev
        exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) hna
          (Or.inl ha) (Or.inl hn)).elim
      · have hn : (readX dom dR run).event n =
            some (.alloc c' via.loc cell.size via.gen o cell.label k p du cell.layout shp) := by
          show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hgen]; exact hev
        exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv₁ (fun _ => 0) hna
          (Or.inr ha) (Or.inl hn)).elim
      · have hn : (readX dom dR run).event n =
            some (.allocFresh c' via.loc cell.size via.gen o cell.label k p du cell.layout shp cv) := by
          show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hgen]; exact hev
        exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv hna
          (Or.inl ha) (Or.inr hn)).elim
      · have hn : (readX dom dR run).event n =
            some (.allocFresh c' via.loc cell.size via.gen o cell.label k p du cell.layout shp cv) := by
          show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hgen]; exact hev
        exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv₁ cv hna
          (Or.inr ha) (Or.inr hn)).elim
  · exact (hnone n cell.size o cell.label k p cell.state ⟨hnlt, hCreated, by
      show (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).cellsAt τ via.loc =
        some (cell.size, via.gen, cell.state)
      rw [cellsAt_after dom dom run hres τ hτ via.loc, hcell]
      simp only [Option.map_some, hgen], hst⟩).elim

/-- No write of the reading of a memory-safe run without downward flow stores data above the label of its
    cell. -/
theorem agree_storesWithinLabel {dom : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom dR) run)
    (hnd : Gabbro.Core.Ref.NoDownFlow (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) : StoresWithinLabel (readX dom dR run) := by
  refine ⟨fun i hd e a d he hw lb hlb => ?_, fun i hd e he hw lb hlb => ?_⟩
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hs := allSteps_at hms hk
    have hn := allSteps_at hnd hk
    generalize run[i] = r at hstep hs hn
    cases r with
    | access c via ev a' d' =>
      cases hstep
      obtain ⟨⟨_, cell, hcell, hstL, hgen⟩, _⟩ := hs
      have hf := hn hw
      have hcl : cellLabel ((State.empty dom dR).after (run.take i)) via =
          cell.label := by
        simp only [cellLabel, hcell,
          if_pos (show cell.gen = via.gen ∧ cell.state ≠ .freed from ⟨hgen.symm, by rw [hstL]; decide⟩)]
      rw [hcl] at hf
      rw [cellLabel_read (Nat.le_of_lt hk) hres hcell hgen (by rw [hstL]; decide) lb hlb]
      exact hf
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hs := allSteps_at hms hk
    have hn := allSteps_at hnd hk
    generalize run[i] = r at hstep hs hn
    cases r with
    | devWrite c via ev =>
      cases hstep
      obtain ⟨_, ⟨_, cell, hcell, hstL, hgen⟩, _, _⟩ := hs
      have hf := hn hw
      have hcl : cellLabel ((State.empty dom dR).after (run.take i)) via =
          cell.label := by
        simp only [cellLabel, hcell,
          if_pos (show cell.gen = via.gen ∧ cell.state ≠ .freed from ⟨hgen.symm, by rw [hstL]; decide⟩)]
      rw [hcl] at hf
      rw [cellLabel_read (Nat.le_of_lt hk) hres hcell hgen (by rw [hstL]; decide) lb hlb]
      exact hf
    | _ => cases hstep

/-- A cell A records under a handle of its generation has the size B creates it with. -/
theorem size_read {dom : Ctx → Domain} {run : Run} {τ : Nat} (hτ : τ ≤ run.length)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {via : Cap} {cell : Cell}
    (hcell : ((State.empty dom dR).after (run.take τ)).cells via.loc = some cell) (hgen : via.gen = cell.gen)
    {a size owner l : Nat} {k : CellKind} {purpose : Nat}
    (hcr : (readX dom dR run).Created a via.loc size via.gen owner l k purpose) :
    size = cell.size := by
  obtain ⟨n, c', du, shp, hnlt, hev⟩ := cells_created_kind dom run hres τ hτ via.loc cell hcell
  rcases hev with hev | ⟨cv, hev⟩
  · have hn : (readX dom dR run).event n = some (.alloc c' via.loc cell.size via.gen cell.owner
        cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp) := by
      show (readRun (State.empty dom dR) [] run)[n]? = _
      rw [hgen]; exact hev
    rcases hcr with ⟨c₁, d₁, y₁, shp₁, ha⟩ | ⟨c₁, d₁, y₁, shp₁, cv₁, ha⟩
    · by_cases hna : a = n
      · subst hna; rw [hn] at ha
        exact (Ev.alloc.inj (Option.some.inj ha)).2.2.1.symm
      · exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) hna
          (Or.inl ha) (Or.inl hn)).elim
    · by_cases hna : a = n
      · subst hna; rw [hn] at ha; cases ha
      · exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv₁ (fun _ => 0) hna
          (Or.inr ha) (Or.inl hn)).elim
  · have hn : (readX dom dR run).event n = some (.allocFresh c' via.loc cell.size via.gen cell.owner
        cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp cv) := by
      show (readRun (State.empty dom dR) [] run)[n]? = _
      rw [hgen]; exact hev
    rcases hcr with ⟨c₁, d₁, y₁, shp₁, ha⟩ | ⟨c₁, d₁, y₁, shp₁, cv₁, ha⟩
    · by_cases hna : a = n
      · subst hna; rw [hn] at ha; cases ha
      · exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv hna
          (Or.inl ha) (Or.inr hn)).elim
    · by_cases hna : a = n
      · subst hna; rw [hn] at ha
        exact (Ev.allocFresh.inj (Option.some.inj ha)).2.2.1.symm
      · exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv₁ cv hna
          (Or.inr ha) (Or.inr hn)).elim

/-- A cell A records under a handle of its generation is a key when B creates it as a key. -/
theorem key_read {dom : Ctx → Domain} {run : Run} {τ : Nat} (hτ : τ ≤ run.length)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {via : Cap} {cell : Cell}
    (hcell : ((State.empty dom dR).after (run.take τ)).cells via.loc = some cell) (hgen : via.gen = cell.gen)
    {a size owner l purpose : Nat} (hcr : (readX dom dR run).Created a via.loc size via.gen owner l .key purpose) :
    cell.kind = .key := by
  obtain ⟨n, c', du, shp, hnlt, hev⟩ := cells_created_kind dom run hres τ hτ via.loc cell hcell
  rcases hev with hev | ⟨cv, hev⟩
  · have hn : (readX dom dR run).event n = some (.alloc c' via.loc cell.size via.gen cell.owner
        cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp) := by
      show (readRun (State.empty dom dR) [] run)[n]? = _
      rw [hgen]; exact hev
    rcases hcr with ⟨c₁, d₁, y₁, shp₁, ha⟩ | ⟨c₁, d₁, y₁, shp₁, cv₁, ha⟩
    · by_cases hna : a = n
      · subst hna; rw [hn] at ha
        have hk := (Ev.alloc.inj (Option.some.inj ha)).2.2.2.2.2.2.1
        exact ((toCellKind_eq_iff cell.kind .key cell.exec false).mp hk).1
      · exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) hna
          (Or.inl ha) (Or.inl hn)).elim
    · by_cases hna : a = n
      · subst hna; rw [hn] at ha; cases ha
      · exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv₁ (fun _ => 0) hna
          (Or.inr ha) (Or.inl hn)).elim
  · have hn : (readX dom dR run).event n = some (.allocFresh c' via.loc cell.size via.gen cell.owner
        cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp cv) := by
      show (readRun (State.empty dom dR) [] run)[n]? = _
      rw [hgen]; exact hev
    rcases hcr with ⟨c₁, d₁, y₁, shp₁, ha⟩ | ⟨c₁, d₁, y₁, shp₁, cv₁, ha⟩
    · by_cases hna : a = n
      · subst hna; rw [hn] at ha; cases ha
      · exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv hna
          (Or.inl ha) (Or.inr hn)).elim
    · by_cases hna : a = n
      · subst hna; rw [hn] at ha
        have hk := (Ev.allocFresh.inj (Option.some.inj ha)).2.2.2.2.2.2.1
        exact ((toCellKind_eq_iff cell.kind .key cell.exec false).mp hk).1
      · exact (reading_freshGen _ run dom hres a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv₁ cv hna
          (Or.inr ha) (Or.inr hn)).elim

/-- A grant of the reading to a context of the program goes to one that runs: context `0` or one spawned
    before with no crash since, and not ended since its last crash, as A requires. -/
theorem agree_grantRuns {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hoc : Gabbro.Core.Ref.OutsideCleared decl hw (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ i c d h a shp, (readX dom dR run).event i = some (.grant c d h a shp) → decl.outside c = false →
      decl.outside d = false →
      (d = 0 ∨ ∃ s c₀ dm, (readX dom dR run).event s = some (.spawn c₀ d dm) ∧ s < i ∧
        ∀ k, s < k → k < i → (readX dom dR run).event k ≠ some .crash ∧
          (readX dom dR run).event k ≠ some .crashWarm) ∧
      ∀ e shp, e < i → ((readX dom dR run).event e = some (.endCtx d shp) ∨
          ∃ c₀ hs shp, (readX dom dR run).event e = some (.preempt c₀ d hs shp)) →
        ∃ k, e ≤ k ∧ k < i ∧ ((readX dom dR run).event k = some .crash ∨
          (readX dom dR run).event k = some .crashWarm) := by
  intro i c d h a shp hev houtc hout
  obtain ⟨hk, hstep⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at hoc hk
  generalize run[i] = r at hstep ho
  obtain ⟨cap, auth, hr, _⟩ := readStep_grant_inv hstep.symm
  subst hr
  obtain ⟨hst, hend⟩ := (ho houtc).2 hout
  refine ⟨?_, fun e _shp he hee => ?_⟩
  · by_cases hd0 : d = 0
    · exact Or.inl hd0
    · right
      obtain ⟨k, c0, dm, hki, hrk, hnk⟩ := started_origin dom run d hd0 hres i (Nat.le_of_lt hk) hst
      refine ⟨k, c0, dm, reading_at_step hrk, hki, fun m h1 h2 => ⟨fun hm => ?_, fun hm => ?_⟩⟩
      · obtain ⟨hml, hme⟩ := reading_at hm
        exact (hnk m h1 h2).1 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])
      · obtain ⟨hml, hme⟩ := reading_at hm
        exact (hnk m h1 h2).2 (by rw [List.getElem?_eq_getElem hml, readStep_crashWarm_inv hme.symm])
  · have hended : ((State.empty dom dR).after (run.take (e + 1))).ended d = true := by
      rcases hee with hee | ⟨c₀, hs, _shp, hee⟩
      · obtain ⟨hel, hee'⟩ := reading_at (hee : (readRun (State.empty dom dR) [] run)[e]? = _)
        have hre := readStep_endCtx hee'.symm
        rw [after_succ _ run hel, hre]
        show (if d = d then true else _) = true
        rw [if_pos rfl]
      · obtain ⟨hel, hee'⟩ := reading_at (hee : (readRun (State.empty dom dR) [] run)[e]? = _)
        obtain ⟨hre, _⟩ := readStep_preempt_inv hee'.symm
        rw [after_succ _ run hel, hre]
        show (if d = d then true else _) = true
        rw [if_pos rfl]
    obtain ⟨k, h1, h2, h3⟩ := crash_between_of_ended hres hended (i - (e + 1)) (by omega)
      (by rw [show e + 1 + (i - (e + 1)) = i by omega]; exact hend)
    refine ⟨k, by omega, by omega, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl (reading_at_step h3)
    · exact Or.inr (reading_at_step h3)

/-- No cell of the reading of a confined run that keeps outside clearance reaches an outside party above its
    clearance through a grant or a share; a device recipient is judged by the level of its current
    domain at the grant index (`domainAtIdx`, A's `dom` there). -/
theorem agree_outsideCleared {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hcf : Confinement (State.empty dom dR) run) (hoc : Gabbro.Core.Ref.OutsideCleared decl hw (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    Gabbro.Core.Axiomatic.OutsideCleared (readX dom dR run) hw decl.outside decl.clearance
      decl.device decl.level := by
  refine ⟨?_, agree_grantRuns hoc hres, ?_, fun i c c' d he => ?_⟩
  rotate_left
  rotate_left
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have ho := allSteps_at hoc hk
    generalize run[i] = r at hstep ho
    cases r with
    | spawn a b dd =>
      cases hstep
      exact ho
    | _ => cases hstep
  intro i c d h hev houtc hout
  have hev' : ∃ e, (readX dom dR run).event i = some e ∧
      ((∃ a shp, e = .grant c d h a shp) ∨ ∃ shp, e = .share c d h shp) := by
    rcases hev with ⟨a, shp, ha⟩ | ⟨shp, ha⟩
    · exact ⟨_, ha, Or.inl ⟨a, shp, rfl⟩⟩
    · exact ⟨_, ha, Or.inr ⟨shp, rfl⟩⟩
  obtain ⟨e, he, hform⟩ := hev'
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hc := allSteps_at hcf hk
  have ho := allSteps_at hoc hk
  generalize run[i] = r at hstep hc ho
  subst hstep
  cases r with
  | grant c' d' cap a' shp' =>
    rcases hform with ⟨a, shp, ha⟩ | ⟨shp, ha⟩
    · cases ha
      obtain ⟨_, cell, hcell, hstL, hgen⟩ := hc
      rcases hout with hout | hout
      · obtain ⟨_, hf, hkey, hpage⟩ := (ho houtc).1 (Or.inl hout)
        refine ⟨?_, fun lb hlb => ⟨fun _ => ?_, fun hne => by rw [hout] at hne; cases hne⟩,
          fun a size owner l purpose hcr => hkey cell hcell (key_read (Nat.le_of_lt hk) hres hcell hgen hcr),
          fun a size owner l k purpose hcr => (by
            rw [size_read (Nat.le_of_lt hk) hres hcell hgen hcr]
            exact hpage cell hcell)⟩
        · obtain ⟨n, c', o, k, p, du, shp, _, hev⟩ := cells_created dom run hres i (Nat.le_of_lt hk) cap.loc cell hcell
          rw [← hgen] at hev
          have hcr : (readX dom dR run).Created n cap.loc cell.size cap.gen o cell.label k p := by
            rcases hev with hev | ⟨cv, hev⟩
            · exact Or.inl ⟨c', du, cell.layout, shp, hev⟩
            · exact Or.inr ⟨c', du, cell.layout, shp, cv, hev⟩
          exact ⟨n, cell.size, o, cell.label, k, p, hcr⟩
        rw [hcell] at hf
        rw [cellLabel_read (Nat.le_of_lt hk) hres hcell hgen (by rw [hstL]; decide) lb hlb]
        rwa [if_pos hout] at hf
      · obtain ⟨_, hf, hkey, hpage⟩ := (ho houtc).1 (Or.inr hout)
        refine ⟨?_, fun lb hlb => ⟨fun ho2 => ?_, fun hne => ?_⟩,
          fun a size owner l purpose hcr => hkey cell hcell (key_read (Nat.le_of_lt hk) hres hcell hgen hcr),
          fun a size owner l k purpose hcr => (by
            rw [size_read (Nat.le_of_lt hk) hres hcell hgen hcr]
            exact hpage cell hcell)⟩
        · obtain ⟨n, c', o, k, p, du, shp, _, hev⟩ := cells_created dom run hres i (Nat.le_of_lt hk) cap.loc cell hcell
          rw [← hgen] at hev
          have hcr : (readX dom dR run).Created n cap.loc cell.size cap.gen o cell.label k p := by
            rcases hev with hev | ⟨cv, hev⟩
            · exact Or.inl ⟨c', du, cell.layout, shp, hev⟩
            · exact Or.inr ⟨c', du, cell.layout, shp, cv, hev⟩
          exact ⟨n, cell.size, o, cell.label, k, p, hcr⟩
        · rw [hcell] at hf
          rw [cellLabel_read (Nat.le_of_lt hk) hres hcell hgen (by rw [hstL]; decide) lb hlb]
          rwa [if_pos ho2] at hf
        · rw [hcell] at hf
          rw [cellLabel_read (Nat.le_of_lt hk) hres hcell hgen (by rw [hstL]; decide) lb hlb,
            domainAtIdx_readX hres i (Nat.le_of_lt hk) d]
          rwa [if_neg (fun h => by rw [h] at hne; cases hne)] at hf
    · cases ha
  | share c' d' cap shp' =>
    rcases hform with ⟨a, shp, ha⟩ | ⟨shp, ha⟩
    · cases ha
    · cases ha
      obtain ⟨_, cell, hcell, hstL, hgen⟩ := hc
      rcases hout with hout | hout
      · obtain ⟨_, hf, hkey, hpage⟩ := (ho houtc).1 (Or.inl hout)
        refine ⟨?_, fun lb hlb => ⟨fun _ => ?_, fun hne => by rw [hout] at hne; cases hne⟩,
          fun a size owner l purpose hcr => hkey cell hcell (key_read (Nat.le_of_lt hk) hres hcell hgen hcr),
          fun a size owner l k purpose hcr => (by
            rw [size_read (Nat.le_of_lt hk) hres hcell hgen hcr]
            exact hpage cell hcell)⟩
        · obtain ⟨n, c', o, k, p, du, shp, _, hev⟩ := cells_created dom run hres i (Nat.le_of_lt hk) cap.loc cell hcell
          rw [← hgen] at hev
          have hcr : (readX dom dR run).Created n cap.loc cell.size cap.gen o cell.label k p := by
            rcases hev with hev | ⟨cv, hev⟩
            · exact Or.inl ⟨c', du, cell.layout, shp, hev⟩
            · exact Or.inr ⟨c', du, cell.layout, shp, cv, hev⟩
          exact ⟨n, cell.size, o, cell.label, k, p, hcr⟩
        rw [hcell] at hf
        rw [cellLabel_read (Nat.le_of_lt hk) hres hcell hgen (by rw [hstL]; decide) lb hlb]
        rwa [if_pos hout] at hf
      · obtain ⟨_, hf, hkey, hpage⟩ := (ho houtc).1 (Or.inr hout)
        refine ⟨?_, fun lb hlb => ⟨fun ho2 => ?_, fun hne => ?_⟩,
          fun a size owner l purpose hcr => hkey cell hcell (key_read (Nat.le_of_lt hk) hres hcell hgen hcr),
          fun a size owner l k purpose hcr => (by
            rw [size_read (Nat.le_of_lt hk) hres hcell hgen hcr]
            exact hpage cell hcell)⟩
        · obtain ⟨n, c', o, k, p, du, shp, _, hev⟩ := cells_created dom run hres i (Nat.le_of_lt hk) cap.loc cell hcell
          rw [← hgen] at hev
          have hcr : (readX dom dR run).Created n cap.loc cell.size cap.gen o cell.label k p := by
            rcases hev with hev | ⟨cv, hev⟩
            · exact Or.inl ⟨c', du, cell.layout, shp, hev⟩
            · exact Or.inr ⟨c', du, cell.layout, shp, cv, hev⟩
          exact ⟨n, cell.size, o, cell.label, k, p, hcr⟩
        · rw [hcell] at hf
          rw [cellLabel_read (Nat.le_of_lt hk) hres hcell hgen (by rw [hstL]; decide) lb hlb]
          rwa [if_pos ho2] at hf
        · rw [hcell] at hf
          rw [cellLabel_read (Nat.le_of_lt hk) hres hcell hgen (by rw [hstL]; decide) lb hlb,
            domainAtIdx_readX hres i (Nat.le_of_lt hk) d]
          rwa [if_neg (fun h => by rw [h] at hne; cases hne)] at hf
  | _ => rcases hform with ⟨a, shp, ha⟩ | ⟨shp, ha⟩ <;> cases ha
  intro i c d h shp he houtc hout
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at hoc hk
  generalize run[i] = r at hstep ho
  cases r with
  | share c' d' cap shp' =>
    cases hstep
    obtain ⟨hst, hend⟩ := (ho houtc).2 hout
    refine ⟨?_, fun e _shp helt hee => ?_⟩
    · by_cases hd0 : d = 0
      · exact Or.inl hd0
      · right
        obtain ⟨k, c0, dm, hki, hrk, hnk⟩ := started_origin dom run d hd0 hres i (Nat.le_of_lt hk) hst
        refine ⟨k, c0, dm, reading_at_step hrk, hki, fun m h1 h2 => ⟨fun hm => ?_, fun hm => ?_⟩⟩
        · obtain ⟨hml, hme⟩ := reading_at hm
          exact (hnk m h1 h2).1 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])
        · obtain ⟨hml, hme⟩ := reading_at hm
          exact (hnk m h1 h2).2 (by rw [List.getElem?_eq_getElem hml, readStep_crashWarm_inv hme.symm])
    · have hended : ((State.empty dom dR).after (run.take (e + 1))).ended d = true := by
        rcases hee with hee | ⟨c₀, hs, _shp, hee⟩
        · obtain ⟨hel, hee'⟩ := reading_at (hee : (readRun (State.empty dom dR) [] run)[e]? = _)
          have hre := readStep_endCtx hee'.symm
          rw [after_succ _ run hel, hre]
          show (if d = d then true else _) = true
          rw [if_pos rfl]
        · obtain ⟨hel, hee'⟩ := reading_at (hee : (readRun (State.empty dom dR) [] run)[e]? = _)
          obtain ⟨hre, _⟩ := readStep_preempt_inv hee'.symm
          rw [after_succ _ run hel, hre]
          show (if d = d then true else _) = true
          rw [if_pos rfl]
      obtain ⟨k, h1, h2, h3⟩ := crash_between_of_ended hres hended (i - (e + 1)) (by omega)
        (by rw [show e + 1 + (i - (e + 1)) = i by omega]; exact hend)
      refine ⟨k, by omega, by omega, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl (reading_at_step h3)
      · exact Or.inr (reading_at_step h3)
  | _ => cases hstep

end Gabbro.Core.AB
