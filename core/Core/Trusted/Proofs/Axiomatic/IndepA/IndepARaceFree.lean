module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  Race freedom is independent: two unordered conflicting accesses of different contexts break
  race freedom, while every other single-run guarantee holds. Both accesses share one live
  cell: context zero allocates it, spawns context one and shares its handle with it, which
  orders the share before the read. A share keeps the handle with context zero,
  which writes through it. The two accesses are unordered
  because nothing synchronises from the read to the write or back.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The run that breaks race freedom alone: a shared cell, an unordered read and write. -/
def runRaceFree : Execution :=
  Execution.ofList
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0,
     Ev.spawn 0 1 0,
     Ev.share 0 1 ⟨0, 0, true⟩ 0,
     Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0,
     Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0]
    (fun _ => 0)

/-- Every event of the run is one of the five listed events. -/
theorem runRaceFree_event : ∀ i v, runRaceFree.event i = some v →
    (i = 0 ∧ v = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ v = Ev.spawn 0 1 0) ∨
    (i = 2 ∧ v = Ev.share 0 1 ⟨0, 0, true⟩ 0) ∨
    (i = 3 ∧ v = Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) ∨
    (i = 4 ∧ v = Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) := by
  intro i v h
  have he : (([Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0,
    Ev.spawn 0 1 0,
    Ev.share 0 1 ⟨0, 0, true⟩ 0,
    Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0,
    Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0] : List Ev)[i]? =
    some v) := h
  have hlen : i < 5 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runRaceFree.event 0 =
        some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
    rw [e0] at h
    cases h
    exact Or.inl (And.intro rfl rfl)
  · by_cases h1 : i = 1
    · subst h1
      have e1 : runRaceFree.event 1 =
          some (Ev.spawn 0 1 0) := rfl
      rw [e1] at h
      cases h
      exact Or.inr (Or.inl (And.intro rfl rfl))
    · by_cases h2 : i = 2
      · subst h2
        have e2 : runRaceFree.event 2 = some (Ev.share 0 1 ⟨0, 0, true⟩ 0) := rfl
        rw [e2] at h
        cases h
        exact Or.inr (Or.inr (Or.inl (And.intro rfl rfl)))
      · by_cases h3 : i = 3
        · subst h3
          have e3 : runRaceFree.event 3 =
              some (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) := rfl
          rw [e3] at h
          cases h
          exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro rfl rfl))))
        · by_cases h4 : i = 4
          · subst h4
            have e4 : runRaceFree.event 4 =
                some (Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) := rfl
            rw [e4] at h
            cases h
            exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro rfl rfl))))
          · exfalso
            omega

/-- No cell ever ends in the run. -/
theorem runRaceFree_noEnds : ∀ f base gen, ¬ runRaceFree.Ends f base gen := by
  intro f base gen hends
  rcases hends with ⟨c, h, d, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩
  · rcases runRaceFree_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runRaceFree_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runRaceFree_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The only created cell of the run is the allocation at index zero. -/
theorem runRaceFree_allocAt : ∀ a base size gen owner label kind purpose,
    runRaceFree.Created a base size gen owner label kind purpose →
    a = 0 ∧ base = 0 ∧ gen = 0 := by
  intro a base size gen owner label kind purpose hcr
  rcases hcr with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
    rcases runRaceFree_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  exact ⟨rfl, rfl, rfl⟩

/-- Synchronisation of the run goes forward. -/
theorem runRaceFree_sw : ∀ i j, Sw runRaceFree i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      exact hrf.2.2
    · cases heq
      cases hr1
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, _, hi, hj, hctx, _⟩ := h
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      rcases runRaceFree_event j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ |
        ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
      · cases heq2
        cases hctx
      · cases heq2
        cases hctx
      · cases heq2
        cases hctx
      · cases heq2
        omega
      · cases heq2
        cases hctx
    · cases heq
    · cases heq
    · cases heq
  · obtain ⟨c, c', _shp, hi, hj⟩ := h
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · exact h.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨hh, ee, ll, hp, hj⟩ := h
    rcases runRaceFree_event i _ hp.1 with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨_, _, _, _, _, hpdr⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
theorem runRaceFree_wf : runRaceFree.WellFormed := by
  have w := ofList_wf
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0,
     Ev.spawn 0 1 0,
     Ev.share 0 1 ⟨0, 0, true⟩ 0,
     Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0,
     Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0]
    (fun _ => 0) runRaceFree_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runRaceFree_fwd : ∀ i j, Hb runRaceFree i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runRaceFree.po a b) => hh.1) runRaceFree_sw h

theorem runRaceFree_hb01 : Hb runRaceFree 0 1 := by
  have hpo : runRaceFree.po 0 1 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runRaceFree_hb12 : Hb runRaceFree 1 2 := by
  have hpo : runRaceFree.po 1 2 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runRaceFree_hb23 : Hb runRaceFree 2 3 :=
  Hb.sw (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, ⟨0, 0, true⟩, _, _, rfl, rfl, rfl, rfl⟩)))⟩))

theorem runRaceFree_hb03 : Hb runRaceFree 0 3 :=
  Hb.trans runRaceFree_hb01 (Hb.trans runRaceFree_hb12 runRaceFree_hb23)

theorem runRaceFree_hb04 : Hb runRaceFree 0 4 := by
  have hpo : runRaceFree.po 0 4 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runRaceFree_hb13 : Hb runRaceFree 1 3 :=
  Hb.trans runRaceFree_hb12 runRaceFree_hb23

/-- There is no happens-before edge out of the read. -/
theorem runRaceFree_noHb3 (k : Nat) (hb : Hb runRaceFree 3 k) : False := by
  have gen : ∀ (m k : Nat), Hb runRaceFree m k → m = 3 → False := by
    intro m k hb hm
    revert hm
    induction hb with
    | @po i j h =>
      intro hm
      subst hm
      obtain ⟨hlt, a, b, ha, hb', hctx, _, _⟩ := h
      have ea : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) = a :=
        Option.some.inj ha
      subst ea
      have hb2 : runRaceFree.event j = some b := hb'
      rcases runRaceFree_event j b hb2 with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · subst heq
        have hc : (1 : Nat) = 0 := hctx
        omega
      · subst heq
        have hc : (1 : Nat) = 0 := hctx
        omega
      · subst heq
        have hc : (1 : Nat) = 0 := hctx
        omega
      · subst heq
        omega
      · subst heq
        have hc : (1 : Nat) = 0 := hctx
        omega
    | @sw i j h =>
      intro hm
      subst hm
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h
      · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
        have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
            Ev.access h1 e1 a1 d1 := Option.some.inj hi
        cases e3eq
        cases hr1
      · rcases h with ⟨hlt, ⟨c, c', l, rank, hi, hj, _⟩ | ⟨c, d, h, a, shp, e, hi, hj, _⟩ |
          ⟨_, hj⟩ | ⟨c, d, h, shp, e, hi, hj, _⟩ | ⟨c, h, d, _, _, shp, _, _, _, _, _, _, _, _, _, _, hi, _⟩ |
          ⟨c, q, _, hi, _⟩ | ⟨hi, _⟩ | ⟨cw, _, lw, hi, _⟩⟩
        · have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
              Ev.lockRelease c l := Option.some.inj hi
          exact Ev.noConfusion e3eq
        · have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
              Ev.grant c d h a shp := Option.some.inj hi
          exact Ev.noConfusion e3eq
        · rcases hj with hj | hj <;>
            rcases runRaceFree_event j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
            cases heq
        · have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
              Ev.share c d h shp := Option.some.inj hi
          exact Ev.noConfusion e3eq
        · have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
              Ev.free c h d shp := Option.some.inj hi
          exact Ev.noConfusion e3eq
        · have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
              Ev.ask c q := Option.some.inj hi
          exact Ev.noConfusion e3eq
        · rcases hi with hi | hi
          · have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
                Ev.crash := Option.some.inj hi
            exact Ev.noConfusion e3eq
          · have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
                Ev.crashWarm := Option.some.inj hi
            exact Ev.noConfusion e3eq
        · have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
              Ev.lockWait cw lw := Option.some.inj hi
          exact Ev.noConfusion e3eq
      · obtain ⟨c, c', d, e, _, hi, hj, _⟩ := h
        have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
            Ev.spawn c c' d := Option.some.inj hi
        exact Ev.noConfusion e3eq
      · obtain ⟨c, c', shp, hi, hj⟩ := h
        have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
            Ev.endCtx c' shp := Option.some.inj hi
        exact Ev.noConfusion e3eq
      · rcases h with ⟨_, ⟨_, _, _, _, _, hj, _⟩ | ⟨_, _, _, _, shp, hi, _⟩⟩
        · rcases runRaceFree_event _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
            cases heq
        · have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
              Ev.preempt _ _ _ shp := Option.some.inj hi
          exact Ev.noConfusion e3eq
      · obtain ⟨h1, e1, a1, d1, c, h2, _shp, hi, hj, -, -, -, -⟩ := h
        rcases runRaceFree_event _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
          cases heq
      · obtain ⟨h1, e1, c, h2, _shp, hi, hj, -, -, -, -⟩ := h
        have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
            Ev.devWrite h1 e1 := Option.some.inj hi
        exact Ev.noConfusion e3eq
      · obtain ⟨hh, cg, ddg, ag, shpg, cg', h2, _shp2, hi, hj, -, -, -, -, -, -⟩ := h
        have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
            Ev.grant cg ddg hh ag shpg := Option.some.inj hi
        exact Ev.noConfusion e3eq
      · obtain ⟨hh, csh, ddsh, shpsh, csh', h2, _shp2, hi, hj, -, -, -, -, -, -⟩ := h
        have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
            Ev.share csh ddsh hh shpsh := Option.some.inj hi
        exact Ev.noConfusion e3eq
      · obtain ⟨hh, ee, ll, hp, hj⟩ := h
        have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
            Ev.devWrite hh ee := Option.some.inj hp.1
        exact Ev.noConfusion e3eq
      · obtain ⟨hh, ee, vv, hi, -, -⟩ := h
        have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
            Ev.devWrite hh ee := Option.some.inj hi
        exact Ev.noConfusion e3eq
      · obtain ⟨cc, cc', hs, hh, shp, shp₂, hi, -, -, -⟩ := h
        have e3eq : (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) =
            Ev.preempt (busSide cc) cc hs shp := Option.some.inj hi
        exact Ev.noConfusion e3eq
    | trans h1 h2 ih1 ih2 =>
      intro hm
      exact ih1 hm
  exact gen 3 k hb rfl

/-- There is no happens-before edge from the read to the write. -/
theorem runRaceFree_noHb34 : ¬ Hb runRaceFree 3 4 :=
  fun hb => runRaceFree_noHb3 4 hb

/-- There is no happens-before edge from the write to the read. -/
theorem runRaceFree_noHb43 : ¬ Hb runRaceFree 4 3 := by
  intro hb
  have hlt := runRaceFree_fwd _ _ hb
  omega

theorem runRaceFree_spatial : Spatial runRaceFree := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hacc
  rcases runRaceFree_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
    refine ⟨?_, ?_, ?_⟩
    · intro _
      rfl
    · show (5 : Nat) < 2 ^ 64
      omega
    · refine ⟨0, 10, 0, 0, CellKind.data, 0, ?_, ?_⟩
      · exact Or.inl ⟨0, 0, _, _, rfl⟩
      · have hb1 : (0 : Nat) ≤ 5 := by omega
        have hb2 : (5 : Nat) < 0 + 10 := by omega
        exact ⟨hb1, hb2, by omega, by show (0 : Nat) + 10 ≤ 2 ^ 64; omega, fun _ h => by cases h⟩
  · cases heq
    refine ⟨?_, ?_, ?_⟩
    · intro hw
      rfl
    · show (5 : Nat) < 2 ^ 64
      omega
    · refine ⟨0, 10, 0, 0, CellKind.data, 0, ?_, ?_⟩
      · exact Or.inl ⟨0, 0, _, _, rfl⟩
      · have hb1 : (0 : Nat) ≤ 5 := by omega
        have hb2 : (5 : Nat) < 0 + 10 := by omega
        exact ⟨hb1, hb2, by omega, by show (0 : Nat) + 10 ≤ 2 ^ 64; omega, fun _ h => by cases h⟩

  · intro i h e hev
    rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_temporal : Temporal runRaceFree := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
      cases huses
    · cases heq
      cases huses
    · cases heq
      cases huses
    · cases heq
      obtain ⟨rfl, hctx⟩ := huses
      subst hctx
      refine Or.inl ⟨?_, ?_⟩
      · have eGrant : runRaceFree.event 2 =
            some (Ev.share 0 1 ⟨0, 0, true⟩ 0) := rfl
        have hg : Execution.Gives runRaceFree 1 ⟨0, 0, true⟩ 2 := Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 0, eGrant⟩)))
        refine ⟨2, runRaceFree_hb23, hg, ?_⟩
        intro l h1l h2l
        have l1 := runRaceFree_fwd _ _ h1l
        have l2 := runRaceFree_fwd _ _ h2l
        have hl : l = 2 := by omega
        subst hl
        intro hlos
        have e2eq : runRaceFree.event 2 = some (Ev.share 0 1 ⟨0, 0, true⟩ 0) := rfl
        rcases hlos with ⟨d, a, _, hev2⟩ | ⟨d, _, hev2⟩ | ⟨_, hev2⟩ | ⟨_, hev2⟩ | ⟨_, _, hev2, -, -⟩
          | ⟨_, hev2⟩ | hev2 | hev2 | hev2 | ⟨_, _, _, hev2⟩ | ⟨d, _, hev2⟩ <;>
          (rw [e2eq] at hev2; cases hev2)
      · have eAlloc : runRaceFree.event 0 =
            some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
        have hc : Execution.Created runRaceFree 0 0 10 0 0 0 CellKind.data 0 :=
          created_of eAlloc
        refine ⟨0, 10, 0, 0, CellKind.data, 0, hc, runRaceFree_hb03, noCrashBetween_ofList rfl, ?_⟩
        intro f hf
        exact False.elim (runRaceFree_noEnds f 0 0 hf)
    · cases heq
      obtain ⟨rfl, hctx⟩ := huses
      subst hctx
      refine Or.inl ⟨?_, ?_⟩
      · have eAlloc : runRaceFree.event 0 =
            some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
        have hg : Execution.Gives runRaceFree 0 ⟨0, 0, true⟩ 0 :=
          gives_alloc_of eAlloc rfl
        refine ⟨0, runRaceFree_hb04, hg, ?_⟩
        intro l h1l h2l
        have l1 := runRaceFree_fwd _ _ h1l
        have l2 := runRaceFree_fwd _ _ h2l
        have hl : l = 1 ∨ l = 2 ∨ l = 3 := by omega
        have e1eq : runRaceFree.event 1 =
            some (Ev.spawn 0 1 0) := rfl
        have e2eq : runRaceFree.event 2 = some (Ev.share 0 1 ⟨0, 0, true⟩ 0) := rfl
        have e3eq : runRaceFree.event 3 =
            some (Ev.access ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0⟩ none 0) := rfl
        rcases hl with rfl | rfl | rfl <;> intro hlos
        · rcases hlos with ⟨d, a, _, hev1⟩ | ⟨d, _, hev1⟩ | ⟨_, hev1⟩ | ⟨_, hev1⟩ | ⟨_, _, hev1, -, -⟩
          | ⟨_, hev1⟩ | hev1 | hev1 | hev1 | ⟨_, _, _, hev1⟩ | ⟨d, _, hev1⟩ <;>
            (rw [e1eq] at hev1; cases hev1)
        · rcases hlos with ⟨d, a, _, hev2⟩ | ⟨d, _, hev2⟩ | ⟨_, hev2⟩ | ⟨_, hev2⟩ | ⟨_, _, hev2, -, -⟩
          | ⟨_, hev2⟩ | hev2 | hev2 | hev2 | ⟨_, _, _, hev2⟩ | ⟨d, _, hev2⟩ <;>
            (rw [e2eq] at hev2; cases hev2)
        · rcases hlos with ⟨d, a, _, hev3⟩ | ⟨d, _, hev3⟩ | ⟨_, hev3⟩ | ⟨_, hev3⟩ | ⟨_, _, hev3, -, -⟩
          | ⟨_, hev3⟩ | hev3 | hev3 | hev3 | ⟨_, _, _, hev3⟩ | ⟨d, _, hev3⟩ <;>
            (rw [e3eq] at hev3; cases hev3)
      · have eAlloc : runRaceFree.event 0 =
            some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
        have hc : Execution.Created runRaceFree 0 0 10 0 0 0 CellKind.data 0 :=
          created_of eAlloc
        refine ⟨0, 10, 0, 0, CellKind.data, 0, hc, runRaceFree_hb04, noCrashBetween_ofList rfl, ?_⟩
        intro f hf
        exact False.elim (runRaceFree_noEnds f 0 0 hf)
  · intro i c key dest hev
    rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact False.elim (runRaceFree_noEnds f base gen hf)
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨rfl, _, _⟩ := runRaceFree_allocAt a base size1 gen o1 l1 k1 p1 ha
    obtain ⟨rfl, _, _⟩ := runRaceFree_allocAt b base size2 gen o2 l2 k2 p2 hb
    rfl
  · intro i l w h e hi _
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_disjoint : Disjoint runRaceFree := by
  have hsize : ∀ a b s g o l k p, runRaceFree.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      rcases runRaceFree_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    exact ⟨by omega, by omega⟩
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨rfl, _, _⟩ := runRaceFree_allocAt a b1 s1 g1 o1 l1 k1 p1 ha
  obtain ⟨rfl, _, _⟩ := runRaceFree_allocAt b b2 s2 g2 o2 l2 k2 p2 hb
  exact absurd rfl hne


end Gabbro.Core.Axiomatic
