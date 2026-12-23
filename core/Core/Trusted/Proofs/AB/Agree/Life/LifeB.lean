module

public import Core.Trusted.Proofs.AB.Agree.Step.StepHb
public import Core.Trusted.Proofs.AB.Agree.Step.StepHb2
public import Core.Trusted.Proofs.AB.Run.Spec
public import Core.Trusted.Proofs.AB.Run.Theorem
public import Core.Trusted.Proofs.AB.Agree.Life.LifeA

/-
  A and B agree on the life of cells. A step that uses a handle uses one its context holds, of a live cell:
  B finds the handle held, the cell created before the step in happens-before (the handle reached the
  context from the creation through grants, shares and protections, each of which the giver could make
  only holding the handle), and every end of the cell after the step in happens-before (A's race freedom
  orders every end of a cell after every earlier use of it, and a memory-safe run ends no cell before a
  use of it).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- No crash lies between the creation of a cell and a step of A that uses a handle of it: a crash ends every
    cell, and A uses only live cells. -/
theorem noCrash_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap)
    (hnr : ¬ Reclaiming ((State.empty dom dR).after (run.take k)) r)
    {a size o lb : Nat} {kd : CellKind} {p : Nat} (hcr : (readX dom dR ua run).Created a cap.loc size cap.gen o lb kd p) :
    ¬ (readX dom dR ua run).CrashBetween a k := by
  have hk : k < run.length := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨_, cell, hcell, hlive, hgen⟩ := usable_of_use hR h hu hnr
  rw [hgen] at hcr
  exact noCrash_of_live hR (Nat.le_of_lt hk) hcell hlive hcr

/-- The cell of a handle a step of A uses is alive at the step as B reads life. -/
theorem live_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap)
    (hnr : ¬ Reclaiming ((State.empty dom dR).after (run.take k)) r := by exact id) :
    (readX dom dR ua run).LiveAt k cap.loc cap.gen := by
  have hk : k < run.length := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨a, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (k + 1) k (Nat.lt_succ_self k) r cap h hu hnr
  obtain ⟨_, cell, hcell, hlive, hgen⟩ := usable_of_use hR h hu hnr
  have hnc := noCrash_of_use hR h hu hnr hcr
  refine ⟨a, size, o, lb, kd, p, hcr, hb, hnc, fun f hf => ?_⟩
  rcases Nat.lt_trichotomy f k with hlt | heq | hgt
  · exact (noEnds dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hk) hcell hgen.symm hlive f hlt hf).elim
  · exact Or.inl heq
  · right
    obtain ⟨hfl, c', via, hb', hg', hr'⟩ := ends_step hf
    have hend : (run[f]?).bind Step.capEnded = some via := by
      rw [List.getElem?_eq_getElem hfl]
      rcases hr' with ⟨d, _shp, hr'⟩ | ⟨_shp, hr'⟩ | ⟨_shp, hr'⟩ <;> rw [hr'] <;> rfl
    have huse : (run[k]?).bind Step.capUsed = some cap := by rw [h]; exact hu
    by_cases hkf : StepHb run k f
    · exact stepHb_read hR hkf
    · exact (hR.guar.raceFree.1 k f (Or.inr (Or.inl ⟨cap, via, huse, hend, hb'.symm, hg'.symm, hgt, hkf⟩))).elim

/-- Every access of the reading of a memory-safe run goes to a slot its cell declares, with its type and
    width. -/
theorem agree_typed {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) (hres : ∀ snap : Snap, .restore snap ∉ run) :
    Typed (readX dom dR ua run) := by
  have hmsafe : MemorySafe (State.empty dom dR) run := hR.guar.memorySafe
  refine ⟨?_, fun i c hd d shp he => ?_, fun i c hd he => ?_,
    fun i c base size gen owner label kind purpose du ly shp he b n hdr => ?_,
    fun i c base size gen owner label kind purpose du ly shp content he b n hdr => ?_,
    fun i l v he => ?_, fun i l v he => ?_, fun i c pc r v hh npc he => ?_,
    (fun i c r v he => by
      obtain ⟨hk, hstep⟩ := reading_at he
      have hms := allSteps_at hmsafe hk
      generalize run[i] = r at hstep hms
      cases r with
      | undRegRead c' r' v' => cases hstep; exact False.elim hms
      | _ => cases hstep),
    (fun i virt phys size he => by
      obtain ⟨hk, hstep⟩ := reading_at he
      have hms := allSteps_at hmsafe hk
      generalize run[i] = r at hstep hms
      cases r with
      | aliasPage virt' phys' size' => cases hstep; exact False.elim hms
      | _ => cases hstep),
    (fun i hh e a d he j vp ps sz hj _ _ _ _ => by
      obtain ⟨hk, hstep⟩ := reading_at hj
      have hms := allSteps_at hmsafe hk
      generalize run[j] = r at hstep hms
      cases r with
      | aliasPage virt' phys' size' => cases hstep; exact False.elim hms
      | _ => cases hstep),
    (fun i hh e he j vp ps sz hj _ _ _ _ => by
      obtain ⟨hk, hstep⟩ := reading_at hj
      have hms := allSteps_at hmsafe hk
      generalize run[j] = r at hstep hms
      cases r with
      | aliasPage virt' phys' size' => cases hstep; exact False.elim hms
      | _ => cases hstep),
    (fun i l hi j vp ps sz hj _ _ _ _ => by
      obtain ⟨hk, hstep⟩ := reading_at hj
      have hms := allSteps_at hmsafe hk
      generalize run[j] = r at hstep hms
      cases r with
      | aliasPage virt' phys' size' => cases hstep; exact False.elim hms
      | _ => cases hstep),
    (fun i h e v hi j vp ps sz hj _ _ _ _ => by
      obtain ⟨hk, hstep⟩ := reading_at hj
      have hms := allSteps_at hmsafe hk
      generalize run[j] = r at hstep hms
      cases r with
      | aliasPage virt' phys' size' => cases hstep; exact False.elim hms
      | _ => cases hstep),
    fun i l v he => ?_, fun i l v he => ?_,
    (fun i c pc nxt he => by
      obtain ⟨hk, hstep⟩ := reading_at he
      have hms := allSteps_at hmsafe hk
      generalize run[i] = r at hstep hms
      cases r with
      | physObsCF c' pc' nxt' => cases hstep; exact False.elim hms
      | _ => cases hstep), ?_, ?_, ?_, ?_⟩
  rotate_left
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at hmsafe hk
    generalize hr : run[i] = r at hstep hms
    cases r with
    | free c' via d' shp =>
      cases hstep
      have hri : run[i]? = some (.free c via d shp) := by
        rw [List.getElem?_eq_getElem hk, hr]
      rcases hms with ⟨hus, hw | hcr⟩ | hrec
      · exact Or.inl hw
      · obtain ⟨cell, hcell, hlive, hgen⟩ := hus.2
        have hnr : ¬ Reclaiming ((State.empty dom dR).after (run.take i)) (.free c via d shp) := by
          rintro ⟨_, _, cell', hc', hq, _⟩
          rw [hcell] at hc'
          cases hc'
          rw [hlive] at hq
          cases hq
        obtain ⟨a, size, owner, label, kind, purpose, dur, ly, shpA, ha, hev⟩ :=
          creator_reading_alloc hres (by omega) hcr ⟨cell, hcell, hgen.symm, hlive⟩
        have hevi : (readX dom dR ua run).event i = some (.free c (toHandle via) d shp) := by
          show (readRun (State.empty dom dR) [] run)[i]? = _
          rw [reading_at_step hri, readStep_free]
        obtain ⟨-, -, -, -, -, -, -, -, -, hends⟩ := live_of_use hR hri rfl hnr
        rcases hev with hev | ⟨cv, hev⟩
        · refine Or.inr ⟨a, size, owner, label, kind, purpose, dur, ly, shpA, Or.inl hev, ?_, ?_, hends⟩
          · exact Hb.po ⟨ha, .alloc c via.loc size via.gen owner label kind purpose dur ly shpA,
              .free c (toHandle via) d shp, hev, hevi, rfl, rfl, rfl⟩
          · exact noCrash_of_use hR hri rfl hnr (Or.inl ⟨c, dur, ly, shpA, hev⟩)
        · refine Or.inr ⟨a, size, owner, label, kind, purpose, dur, ly, shpA, Or.inr ⟨cv, hev⟩, ?_, ?_, hends⟩
          · exact Hb.po ⟨ha, .allocFresh c via.loc size via.gen owner label kind purpose dur ly shpA cv,
              .free c (toHandle via) d shp, hev, hevi, rfl, rfl, rfl⟩
          · exact noCrash_of_use hR hri rfl hnr (Or.inr ⟨c, dur, ly, shpA, cv, hev⟩)
      · exact Or.inl hrec.1
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | erase c' via =>
      cases hstep
      exact hms.2
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
      injection hstep with _ hb0 hs0
      subst hb0
      subst hs0
      exact hms.2.2.2.2.2.2 b n (by
        rw [empty_after_durRegion _ _ _ (fun snap hmem => hres snap (List.mem_of_mem_take hmem))]
        exact hdr)
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp cv =>
      injection hstep with _ hb0 hs0
      subst hb0
      subst hs0
      exact hms.2.2.2.2.2.2 b n (by
        rw [empty_after_durRegion _ _ _ (fun snap hmem => hres snap (List.mem_of_mem_take hmem))]
        exact hdr)
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | undRead l' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | undWrite l' v' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | undReg c' pc' r' v' cap' npc' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | copyOut l' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | physObs l' =>
      cases hstep
      exact False.elim hms
    | _ => cases hstep
  · intro i hd e he
    obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | devWrite c via ev =>
      cases hstep
      obtain ⟨_, ⟨_, cell, hcell, _, hgen⟩, _, cell', hcell', hlo, hhi, _, hly, hexec, hfit, _⟩ := hms
      rw [hcell] at hcell'
      cases hcell'
      obtain ⟨n, c', du, shp', hnlt, hev⟩ := cells_created_kind dom run hres i (Nat.le_of_lt hk) via.loc cell hcell
      have hposw : ∀ off ty w, off < cell.size → cell.layout off = some (ty, w) → 0 < w := by
        rcases hev with hev | ⟨cv, hev⟩
        · obtain ⟨hnl, hsn⟩ := reading_at hev
          have hmsn := allSteps_at hmsafe hnl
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
        · obtain ⟨hnl, hsn⟩ := reading_at hev
          have hmsn := allSteps_at hmsafe hnl
          revert hsn hmsn
          generalize run[n] = rn
          intro hsn hmsn
          cases rn with
          | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp cv0 =>
            injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _ _
            rw [hs0, hly0]
            intro off ty w hoff hl
            exact (hmsn.2.2.2.2.2.1 off ty w hoff hl).1
          | _ => cases hsn
      refine ⟨n, c', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose, du, cell.layout, shp', ?_, hnlt, hlo,
        hly, hposw _ _ _ ((Nat.sub_lt_iff_lt_add' hlo).mpr hhi) hly, hfit, fun hw => ?_⟩
      · rcases hev with hev | ⟨cv, hev⟩
        · refine Or.inl ?_
          show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hev]
          show some (Ev.alloc c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
              cell.layout shp') =
            some (Ev.alloc c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
              cell.layout shp')
          rw [hgen]
        · refine Or.inr ⟨cv, ?_⟩
          show (readRun (State.empty dom dR) [] run)[n]? = _
          rw [hev]
          show some (Ev.allocFresh c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
              cell.layout shp' cv) =
            some (Ev.allocFresh c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
              cell.layout shp' cv)
          rw [hgen]
      · rw [hexec]
        cases cell.kind <;> exact fun h => CellKind.noConfusion h
    | _ => cases hstep
  · intro i c base size gen owner label kind purpose du ly shp he
    obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | alloc c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp =>
      cases hstep
      exact hms.2.2.2.2.2.1
    | _ => cases hstep
  · intro i c base size gen owner label kind purpose du ly shp content he
    obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp cv =>
      cases hstep
      exact hms.2.2.2.2.2.1
    | _ => cases hstep
  · intro i k v he
    obtain ⟨hk, hstep⟩ := reading_at he
    have hms := allSteps_at hmsafe hk
    generalize run[i] = r at hstep hms
    cases r with
    | hwFlip k' v' =>
      cases hstep
      exact (hms : False).elim
    | _ => cases hstep
  intro i hd e a d he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hms := allSteps_at hmsafe hk
  generalize run[i] = r at hstep hms
  cases r with
  | access c via ev a' d' =>
    cases hstep
    obtain ⟨⟨_, cell, hcell, _, hgen⟩, _, cell', hcell', hlo, hhi, _, hly, hexec, hfit, _⟩ := hms
    rw [hcell] at hcell'
    cases hcell'
    obtain ⟨n, c', du, shp', hnlt, hev⟩ := cells_created_kind dom run hres i (Nat.le_of_lt hk) via.loc cell hcell
    have hposw : ∀ off ty w, off < cell.size → cell.layout off = some (ty, w) → 0 < w := by
      rcases hev with hev | ⟨cv, hev⟩
      · obtain ⟨hnl, hsn⟩ := reading_at hev
        have hmsn := allSteps_at hmsafe hnl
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
      · obtain ⟨hnl, hsn⟩ := reading_at hev
        have hmsn := allSteps_at hmsafe hnl
        revert hsn hmsn
        generalize run[n] = rn
        intro hsn hmsn
        cases rn with
        | allocFresh c0 b0 s0 l0 k0 p0 d0 ly0 e0 shp cv0 =>
          injection hsn with _ _ hs0 _ _ _ _ _ _ hly0 _ _
          rw [hs0, hly0]
          intro off ty w hoff hl
          exact (hmsn.2.2.2.2.2.1 off ty w (hs0.symm ▸ hoff) hl).1
        | _ => cases hsn
    refine ⟨n, c', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose, du, cell.layout, shp', ?_, hnlt, hlo,
        hly, hposw _ _ _ ((Nat.sub_lt_iff_lt_add' hlo).mpr hhi) hly, hfit, fun hw => ?_⟩
    · rcases hev with hev | ⟨cv, hev⟩
      · refine Or.inl ?_
        show (readRun (State.empty dom dR) [] run)[n]? = _
        rw [hev]
        show some (Ev.alloc c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
            cell.layout shp') =
          some (Ev.alloc c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
            cell.layout shp')
        rw [hgen]
      · refine Or.inr ⟨cv, ?_⟩
        show (readRun (State.empty dom dR) [] run)[n]? = _
        rw [hev]
        show some (Ev.allocFresh c' via.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
            cell.layout shp' cv) =
          some (Ev.allocFresh c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
            cell.layout shp' cv)
        rw [hgen]
    · rw [hexec hw]
      cases cell.kind <;> exact fun h => CellKind.noConfusion h
  | _ => cases hstep


end Gabbro.Core.AB
