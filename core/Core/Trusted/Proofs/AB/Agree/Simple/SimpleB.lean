module

public import Core.Trusted.Proofs.AB.Run.Theorem
public import Core.Trusted.Proofs.AB.Runtime.Alloc
public import Core.Trusted.Proofs.AB.Runtime.Lock
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Proofs.AB.Agree.Simple.SimpleA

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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Every access of the reading of a memory-safe run lies in the extent of the cell its handle names, and
    writes only through a writable handle. -/
theorem agree_spatial {dom : Ctx → Domain} {run : Run} (h : MemorySafe (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    Spatial (readX dom dR ua run) := by
  refine ⟨⟨fun i hd e a d he => ?_, fun i hd e he => ?_⟩,
    fun i c a b dur fa fb told he hx hhx => ?_⟩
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
      obtain ⟨hkindw, ⟨_, cell, hcell, _, hgen⟩, hloclt, cell', hcell', hlo, hhi, hwr, _, hexec, hfit⟩ := hms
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
      · refine ⟨hkindw, fun _ => hwr, hloclt, n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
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
      · refine ⟨hkindw, fun _ => hwr, hloclt, n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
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
        ∃ n size owner label kind purpose, (readX dom dR ua run).Created n (toHandle x).base size (toHandle x).gen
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
        rw [hgen]
    generalize run[i] = r at hstep hms
    cases r with
    | ctEq c' a' b' d' t' =>
      cases hstep
      obtain ⟨hua, hub, hpa, hpb⟩ := hms
      rcases hhx with rfl | rfl
      · exact sized a' hua hpa
      · exact sized b' hub hpb
    | _ => cases hstep

/-- Every comparison of the reading of a run whose comparisons take the declared duration takes it. -/
theorem agree_constTime {d : Option Nat} {dom : Ctx → Domain} {run : Run}
    (h : Gabbro.Core.Ref.ConstTime d (State.empty dom dR) run) : Gabbro.Core.Axiomatic.ConstTime (readX dom dR ua run) d := by
  intro i c a b dur fa fb told n he hn
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have h' := allSteps_at h hk
  generalize run[i] = r at hstep h'
  cases r with
  | ctEq c' a' b' dur' t' =>
    cases hstep
    exact h' n hn
  | _ => cases hstep

/-- Every send of the reading of a run without downward flow is a release or keeps its label within its
    channel. -/
theorem agree_noDownFlow {chan : Nat → Nat} {dom : Ctx → Domain} {run : Run}
    (h : Gabbro.Core.Ref.NoDownFlow chan (State.empty dom dR) run) :
    Gabbro.Core.Axiomatic.NoDownFlow (readX dom dR ua run) chan := by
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
