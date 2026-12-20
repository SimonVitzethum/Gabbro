module

public import Core.Trusted.Proofs.AB.Run.Theorem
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

/-- Every access of the reading of a memory-safe run goes to a slot its cell declares, with its type and
    width. -/
theorem agree_typed {dom : Ctx → Domain} {run : Run} (h : MemorySafe (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    Typed (readX dom dR run) := by
  refine ⟨?_, fun i c hd d shp he => ?_, fun i c hd he => ?_,
    fun i c base size gen owner label kind purpose du ly shp he b n hdr => ?_,
    fun i l v he => ?_, fun i l v he => ?_, fun i c pc r v hh npc he => ?_,
    fun i l v he => ?_, fun i l v he => ?_, ?_, ?_⟩
  rotate_left
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | free c' via d' shp =>
      cases hstep
      exact hms.2
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | erase c' via =>
      cases hstep
      exact hms.2
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
      injection hstep with _ hb0 hs0
      subst hb0
      subst hs0
      exact hms.2.2.2.2.2.2 b n (by rw [empty_after_durRegion _ _ _ (fun snap hmem => hres snap (List.mem_of_mem_take hmem))]; exact hdr)
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | undRead l' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | undWrite l' v' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | undReg c' pc' r' v' cap' npc' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | copyOut l' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | physObs l' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · intro i hd e he
    obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | devWrite c via ev =>
      cases hstep
      obtain ⟨_, ⟨_, cell, hcell, _, hgen⟩, _, cell', hcell', hlo, hhi, _, hly, hexec, hfit⟩ := hms
      rw [hcell] at hcell'
      cases hcell'
      obtain ⟨n, c', du, shp', hnlt, hev⟩ := cells_created_kind dom run i (Nat.le_of_lt hk) via.loc cell hcell
      have hposw : ∀ off ty w, off < cell.size → cell.layout off = some (ty, w) → 0 < w := by
        obtain ⟨hnl, hsn⟩ := reading_at hev
        have hmsn := allSteps_at h hnl
        revert hsn hmsn
        generalize run[n] = rn
        intro hsn hmsn
        cases rn with
        | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _
          rw [hs0, hly0]
          intro off ty w hoff hl
          exact (hmsn.2.2.2.2.2.1 off ty w hoff hl).1
        | _ => cases hsn
      refine ⟨n, c', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose, du, cell.layout, shp', ?_, hnlt, hlo,
        hly, hposw _ _ _ ((Nat.sub_lt_iff_lt_add' hlo).mpr hhi) hly, hfit, fun hw => ?_⟩
      · show (readRun (State.empty dom dR) [] run)[n]? = _
        rw [hev]
        show some (Ev.alloc c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
            cell.layout shp') =
          some (Ev.alloc c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
            cell.layout shp')
        rw [hgen]
      · rw [hexec]
        cases cell.kind <;> exact fun h => CellKind.noConfusion h
    | _ => cases hstep
  · intro i c base size gen owner label kind purpose du ly shp he
    obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at h hk
    generalize run[i] = r at hstep hms
    cases r with
    | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
      cases hstep
      exact hms.2.2.2.2.2.1
    | _ => cases hstep
  intro i hd e a d he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hms := allSteps_at h hk
  generalize run[i] = r at hstep hms
  cases r with
  | access c via ev a' d' =>
    cases hstep
    obtain ⟨⟨_, cell, hcell, _, hgen⟩, _, cell', hcell', hlo, hhi, _, hly, hexec, hfit⟩ := hms
    rw [hcell] at hcell'
    cases hcell'
    obtain ⟨n, c', du, shp', hnlt, hev⟩ := cells_created_kind dom run hres i (Nat.le_of_lt hk) via.loc cell hcell
    have hposw : ∀ off ty w, off < cell.size → cell.layout off = some (ty, w) → 0 < w ∧ off + w ≤ cell.size := by
      obtain ⟨hnl, hsn⟩ := reading_at hev
      have hmsn := allSteps_at h hnl
      revert hsn hmsn
      generalize run[n] = rn
      intro hsn hmsn
      cases rn with
      | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
        injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _
        rw [hs0, hly0]
        intro off ty w hoff hl
        exact (hmsn.2.2.2.2.2.1 off ty w hoff hl).1
      | _ => cases hsn
    refine ⟨n, c', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose, du, cell.layout, shp', ?_, hnlt, hlo,
        hly, hposw _ _ _ ((Nat.sub_lt_iff_lt_add' hlo).mpr hhi) hly, hfit, fun hw => ?_⟩
    · show (readRun (State.empty dom dR) [] run)[n]? = _
      rw [hev]
      show some (Ev.alloc c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
          cell.layout shp') =
        some (Ev.alloc c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
          cell.layout shp')
      rw [hgen]
    · rw [hexec hw]
      cases cell.kind <;> exact fun h => CellKind.noConfusion h
  | _ => cases hstep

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
        obtain ⟨hnl, hsn⟩ := reading_at hev
        have hmsn := allSteps_at h hnl
        revert hsn hmsn
        generalize run[n] = rn
        intro hsn hmsn
        cases rn with
        | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
          injection hsn with _ hb0 hs0 _ _ _ _ _ _ _
          rw [hb0, hs0]
          exact hmsn.2.2.2.2.1
        | _ => cases hsn
      refine ⟨hw, hloc, n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
        ⟨c', du, cell.layout, shp', ?_⟩, hlo, hhi, hnlt, hbdd, fun hw2 hk => ?_⟩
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
      obtain ⟨n, c', du, shp', hnlt, hev⟩ := cells_created_kind dom run i (Nat.le_of_lt hk) via.loc cell hcell
      have hbdd : via.loc + cell.size ≤ 2 ^ 64 := by
        obtain ⟨hnl, hsn⟩ := reading_at hev
        have hmsn := allSteps_at h hnl
        revert hsn hmsn
        generalize run[n] = rn
        intro hsn hmsn
        cases rn with
        | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
          injection hsn with _ hb0 hs0 _ _ _ _ _ _ _
          rw [hb0, hs0]
          exact hmsn.2.2.2.2.1
        | _ => cases hsn
      refine ⟨fun _ => hwr, hloclt, n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
        ⟨c', du, cell.layout, shp', ?_⟩, hlo, hhi, hnlt, hbdd, fun hw2 hk => ?_⟩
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
