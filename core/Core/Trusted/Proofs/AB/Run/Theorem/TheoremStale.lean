module

public import Core.Trusted.Proofs.AB.Run.Theorem
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremB2

/- The confined outside access/device-write transport of `readX_executionOf`, factored out of
   `TheoremMain` (used for both `access` and `devWrite`): A's confined disjunction (held handles,
   or a stale cached translation in `devCache`) reads in B as `Holds ∨ StaleBefore` with the write
   right read from the step's handle, the revocation/flush clause, and the creating allocation. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Layout fact at an outside access/write step, from memory safety (the live cell at the handle's
    base at index `n` has this generation and slot layout at `ev.loc`). -/
def LayoutAt (dR : Option (Nat × Nat)) (dom : Ctx → Domain) (run : Run) (n : Nat) (hnd : Cap) (ev : Event) : Prop :=
  ∃ cellNow : Cell, ((State.empty dom dR).after (run.take n)).cells hnd.loc = some cellNow ∧
    hnd.gen = cellNow.gen ∧
    cellNow.layout (ev.loc - hnd.loc) = some (ev.ty, ev.width)

/-- The A-side confined condition for an outside access/devWrite step at index `n` (held writable
    handle, or stale `devCache` entry with the write right from the step's handle), as in
    `OutsideStep.access`/`.devWrite` at the state after `run.take n`. -/
def ConfinedA (hw : Hw) (s : State) (o : Ctx) (hnd : Cap) (ev : Event) : Prop :=
  ((hnd ∈ s.held o ∧ (ev.kind = .write → hnd.write = true) ∧
    ((((hnd.loc, hnd.gen) ∉ s.revoked ∧
      ∃ cell, s.cells hnd.loc = some cell ∧ hnd.gen = cell.gen ∧ OnPages hw hnd.loc cell.size ev.loc ∧
        (hnd.loc ≤ ev.loc → ev.loc < hnd.loc + cell.size →
          cell.layout (ev.loc - hnd.loc) = none ∨
            cell.layout (ev.loc - hnd.loc) = some (ev.ty, ev.width))) ∨
    ((hw.iommuFlushOnRevoke = false ∨ (hnd.loc, hnd.gen) ∉ s.revoked) ∧
      ∃ sz, (o, hnd.loc, hnd.gen, sz) ∈ s.devCache ∧ OnPages hw hnd.loc sz ev.loc ∧
        ∀ cell, s.cells hnd.loc = some cell → cell.state = .live → hnd.gen = cell.gen →
          hnd.loc ≤ ev.loc → ev.loc < hnd.loc + cell.size →
            cell.layout (ev.loc - hnd.loc) = none ∨
              cell.layout (ev.loc - hnd.loc) = some (ev.ty, ev.width))))) ∨
  ((ev.kind = .write → hnd.write = true) ∧
    ((hw.iommuFlushOnRevoke = false ∨ (hnd.loc, hnd.gen) ∉ s.revoked) ∧
      ∃ sz, (o, hnd.loc, hnd.gen, sz) ∈ s.devCache ∧ OnPages hw hnd.loc sz ev.loc ∧
        ∀ cell, s.cells hnd.loc = some cell → cell.state = .live → hnd.gen = cell.gen →
          hnd.loc ≤ ev.loc → ev.loc < hnd.loc + cell.size →
            cell.layout (ev.loc - hnd.loc) = none ∨
              cell.layout (ev.loc - hnd.loc) = some (ev.ty, ev.width))))

/-- Transport of `ConfinedA` at an outside step of a run of A to the B-side confined conjunction
    over the reading (`Holds ∨ StaleBefore`, write right, revocation/flush clause, creation). -/
theorem confined_transport {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hg : RunGuarantees decl (State.empty dom dR) run hw)
    (hR : RunOk decl hw dom dR run)
    {n : Nat} {o : Ctx} {hnd : Cap} {ev : Event} {e : Ev}
    (hn : n < run.length)
    (hpe : (readRun (State.empty dom dR) [] run)[n]? = some e)
    (hmine : Mine o e)
    (hout : decl.outside o = true)
    (hmem : LayoutAt dR dom run n hnd ev)
    (hconfA : ConfinedA hw ((State.empty dom dR).after (run.take n)) o hnd ev) :
    ((readX dom dR run).Holds o (toHandle hnd) n ∨
      (readX dom dR run).StaleBefore hw o (toHandle hnd) n) ∧
    (ev.kind = .write → hnd.write = true) ∧
    ((∀ r c' h' shp, r < n → (readX dom dR run).event r = some (.revoke c' h' shp) →
        ¬(h'.base = hnd.loc ∧ h'.gen = hnd.gen)) ∨
      (readX dom dR run).StaleBefore hw o (toHandle hnd) n ∨
      (hw.iommuFlushOnRevoke = false ∧
        ∃ r c' h' shp, r < n ∧ (readX dom dR run).event r = some (.revoke c' h' shp) ∧
          h'.base = hnd.loc ∧ h'.gen = hnd.gen ∧
          ∀ f, r < f → f < n → (readX dom dR run).event f ≠ some (.flushDev o hnd.loc hnd.gen))) ∧
    ∃ nn c' size oo lb k pu du ly shp, ((readX dom dR run).event nn =
        some (.alloc c' hnd.loc size hnd.gen oo lb k pu du ly shp) ∨
      ∃ content, (readX dom dR run).event nn =
        some (.allocFresh c' hnd.loc size hnd.gen oo lb k pu du ly shp content)) ∧
      OnPages hw hnd.loc size ev.loc ∧
      (¬ (readX dom dR run).EndedBefore hnd.loc hnd.gen n →
        hnd.loc ≤ ev.loc → ev.loc < hnd.loc + size →
          ly (ev.loc - hnd.loc) = none ∨ ly (ev.loc - hnd.loc) = some (ev.ty, ev.width)) := by
  have hres := not_mem_restore_of_cryptoHygienic hg.cryptoHygienic
  have hle : n ≤ run.length := Nat.le_of_lt hn
  rcases hconfA with ⟨hheld, hwr, hrev⟩ | ⟨hwr, hflush, sz, hcache, hpg, -⟩
  · obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom run dom hres n hle o hnd hheld
      (outside_not_ended hR hout n hle)
    refine ⟨Or.inl (holds_of_given hR.sw (Nat.le_refl _) hpe hmine
      (fun l _ h1 h2 _ => absurd h2 (by omega)) hg' hgive hnone), hwr, ?_, ?_⟩
    · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
      · left
        intro r c' h' shp hrp hev hbg
        obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
        obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
        have hin := revoked_mem_of_reading (dom := dom) (dR := dR) hres hle hrp hr0
        obtain ⟨hb, hg2⟩ := hbg
        rw [hh] at hb hg2
        have hl : cap0.loc = hnd.loc := hb
        have hgg : cap0.gen = hnd.gen := hg2
        rw [hl, hgg] at hin
        exact hnotrev hin
      · rcases hflush with hio | hnotrev
        · right
          obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, hfree,
            hnocr⟩ :=
            devCache_mem_revoke hres (run := run) n hle o hnd.loc hnd.gen sz hcache
          refine Or.inl ⟨r, hrlt, ?_, ?_, ?_, ?_⟩
          · rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp, hfreestep⟩ | ⟨_, hquarstep⟩ |
              ⟨d, a, shp, hgrantstep⟩ | ⟨_, hendstep⟩ | ⟨d, _, hswitchstep⟩
            · exact Or.inl (Or.inr (Or.inr ⟨c', toHandle via', _, reading_at_step (s₀ :=
                State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
                  (congrArg some hrevstep)), hloc', hgen'⟩))
            · exact Or.inl (Or.inl ⟨c', toHandle via', d, shp, reading_at_step (s₀ :=
                State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
                  (congrArg some hfreestep)), hloc', hgen'⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨c', toHandle via', _, reading_at_step (s₀ :=
                State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
                  (congrArg some hquarstep)), hloc', hgen'⟩))
            · exact Or.inr (Or.inl ⟨d, _, shp, _, reading_at_step (s₀ := State.empty dom dR)
                ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
                  (congrArg some hgrantstep)), hloc', hgen'⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨_, reading_at_step (s₀ := State.empty dom dR)
                ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
                  (congrArg some hendstep))⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨d, _, reading_at_step (s₀ := State.empty dom dR)
                ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
                  (congrArg some hswitchstep))⟩))
          · intro f hf1 hf2 hcon
            obtain ⟨_, hfstep⟩ := reading_at (hcon : (readRun (State.empty dom dR) [] run)[f]? = _)
            cases hrf : run[f] with
            | flushDev cf l g =>
              simp only [hrf, readStep] at hfstep
              cases hfstep
              exact hfree f hf1 hf2 (by omega) hrf
            | _ =>
              simp only [hrf, readStep] at hfstep
              cases hfstep
          · intro k hk1 hk2 hkcon
            obtain ⟨_, hkstep⟩ := reading_at (hkcon : (readRun (State.empty dom dR) [] run)[k]? = _)
            cases hrk : run[k] with
            | crash => exact hnocr k hk1 hk2 (by omega) hrk
            | _ =>
              simp only [hrk, readStep] at hkstep
              cases hkstep
          · intro hrevk
            rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp, hfreestep⟩ | ⟨_, hquarstep⟩ |
              ⟨d, a, shp, hgrantstep⟩ | ⟨_, hendstep⟩ | ⟨d, _, hswitchstep⟩
            · exact hio
            · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
              obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
              obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
              have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
              rw [h1] at hfreestep
              simp only [Option.some.injEq, ↓reduceCtorEq] at hfreestep
            · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
              obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
              obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
              have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
              rw [h1] at hquarstep
              simp only [Option.some.injEq, ↓reduceCtorEq] at hquarstep
            · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
              obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
              obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
              have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
              rw [h1] at hgrantstep
              simp only [Option.some.injEq, ↓reduceCtorEq] at hgrantstep
            · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
              obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
              obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
              have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
              rw [h1] at hendstep
              simp only [Option.some.injEq, ↓reduceCtorEq] at hendstep
            · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
              obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
              obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
              have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
              rw [h1] at hswitchstep
              simp only [Option.some.injEq, ↓reduceCtorEq] at hswitchstep
        · left
          intro r c' h' shp hrp hev hbg
          obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
          obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
          have hin := revoked_mem_of_reading (dom := dom) (dR := dR) hres hle hrp hr0
          obtain ⟨hb, hg2⟩ := hbg
          rw [hh] at hb hg2
          have hl : cap0.loc = hnd.loc := hb
          have hgg : cap0.gen = hnd.gen := hg2
          rw [hl, hgg] at hin
          exact hnotrev hin
    · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg, -⟩
      · obtain ⟨a, c', du, shp, _, he⟩ :=
          cells_created_kind dom run hres n hle hnd.loc cellU hcellU
        refine ⟨a, c', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
          cellU.purpose, du, cellU.layout, shp, ?_, ⟨hpg.1, fun _ => hpg.2⟩⟩
        rw [hgenU]
        rcases he with he | ⟨cv, he⟩
        · exact Or.inl he
        · exact Or.inr ⟨cv, he⟩
      · obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, -, -⟩ :=
          devCache_mem_revoke hres (run := run) n hle o hnd.loc hnd.gen sz hcache
        obtain ⟨a, c'', du, shp, _, he⟩ :=
          cells_created_kind dom run hres r (by omega) hnd.loc cellU hcellU
        refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
          cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
        · rw [← hgenU]
          rcases he with he | ⟨cv, he⟩
          · exact Or.inl he
          · exact Or.inr ⟨cv, he⟩
        · rw [hszU]
          refine ⟨hpg, ?_⟩
          intro hno hb1 hb2
          have hlayoutLoss : cellU.layout (ev.loc - hnd.loc) = none ∨
                cellU.layout (ev.loc - hnd.loc) = some (ev.ty, ev.width) := by
            obtain ⟨cellNow, hcellNow, hgenNow, hlayoutEq⟩ := hmem
            obtain ⟨a2, c2, du2, shp3, _, he2⟩ := cells_created_kind dom run hres n hle hnd.loc
              cellNow hcellNow
            have haa : a2 = a := by
              by_contra hne
              rw [hgenU] at he
              rw [← hgenNow] at he2
              have hev : (readX dom dR run).event a =
                    some (.alloc c'' hnd.loc cellU.size hnd.gen cellU.owner cellU.label
                      (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp) ∨
                  ∃ content, (readX dom dR run).event a =
                    some (.allocFresh c'' hnd.loc cellU.size hnd.gen cellU.owner cellU.label
                      (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp content) := he
              have hev2 : (readX dom dR run).event a2 =
                    some (.alloc c2 hnd.loc cellNow.size hnd.gen cellNow.owner cellNow.label
                      (toCellKind cellNow.kind cellNow.exec) cellNow.purpose du2 cellNow.layout shp3) ∨
                  ∃ content, (readX dom dR run).event a2 =
                    some (.allocFresh c2 hnd.loc cellNow.size hnd.gen cellNow.owner cellNow.label
                      (toCellKind cellNow.kind cellNow.exec) cellNow.purpose du2 cellNow.layout shp3 content) := he2
              rcases hev with hev | ⟨cv1, hev⟩ <;> rcases hev2 with hev2 | ⟨cv2, hev2⟩
              · exact reading_freshGen (dR := dR) (State.empty dom dR) run dom hres a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) (fun h : a = a2 => hne h.symm) (Or.inl hev) (Or.inl hev2)
              · exact reading_freshGen (dR := dR) (State.empty dom dR) run dom hres a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv2 (fun h : a = a2 => hne h.symm) (Or.inl hev) (Or.inr hev2)
              · exact reading_freshGen (dR := dR) (State.empty dom dR) run dom hres a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 (fun _ => 0) (fun h : a = a2 => hne h.symm) (Or.inr hev) (Or.inl hev2)
              · exact reading_freshGen (dR := dR) (State.empty dom dR) run dom hres a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 cv2 (fun h : a = a2 => hne h.symm) (Or.inr hev) (Or.inr hev2)
            subst haa
            have hly : cellU.layout = cellNow.layout := by
              rcases he with he | ⟨cv, he⟩ <;> rcases he2 with he2 | ⟨cv2, he2⟩
              · have h := he.symm.trans he2
                simp only [Option.some.injEq, Ev.alloc.injEq] at h
                obtain ⟨_, _, _, _, _, _, _, _, _, hly, _⟩ := h
                exact hly
              · have h := he.symm.trans he2
                cases h
              · have h := he.symm.trans he2
                cases h
              · have h := he.symm.trans he2
                simp only [Option.some.injEq, Ev.allocFresh.injEq] at h
                obtain ⟨_, _, _, _, _, _, _, _, _, hly, _, _, _⟩ := h
                exact hly
            exact Or.inr (by rw [hly]; exact hlayoutEq)
          rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp2, hfreestep⟩ | ⟨_, hquarstep⟩ |
            ⟨d, a3, shp2, hgrantstep⟩ | ⟨_, hendstep⟩ | ⟨d, _, hswitchstep⟩
          · exact absurd ⟨r, hrlt, Or.inr (Or.inr ⟨c', toHandle via', _, reading_at_step (s₀ :=
              State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
                (congrArg some hrevstep)), hloc', hgen'⟩)⟩ hno
          · exact absurd ⟨r, hrlt, Or.inl ⟨c', toHandle via', d, shp2, reading_at_step (s₀ :=
              State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
                (congrArg some hfreestep)), hloc', hgen'⟩⟩ hno
          · exact absurd ⟨r, hrlt, Or.inr (Or.inl ⟨c', toHandle via', _, reading_at_step (s₀ :=
              State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
                (congrArg some hquarstep)), hloc', hgen'⟩)⟩ hno
          · exact hlayoutLoss
          · exact hlayoutLoss
          · exact hlayoutLoss
  · have hstale : (readX dom dR run).StaleBefore hw o (toHandle hnd) n := by
      obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, hfree,
        hnocr⟩ :=
        devCache_mem_revoke hres (run := run) n hle o hnd.loc hnd.gen sz hcache
      refine ⟨r, hrlt, ?_, ?_, ?_, ?_⟩
      · rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp, hfreestep⟩ | ⟨_, hquarstep⟩ |
          ⟨d, a, shp, hgrantstep⟩ | ⟨_, hendstep⟩ | ⟨d, _, hswitchstep⟩
        · exact Or.inl (Or.inr (Or.inr ⟨c', toHandle via', _, reading_at_step (s₀ :=
            State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
              (congrArg some hrevstep)), hloc', hgen'⟩))
        · exact Or.inl (Or.inl ⟨c', toHandle via', d, shp, reading_at_step (s₀ :=
            State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
              (congrArg some hfreestep)), hloc', hgen'⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨c', toHandle via', _, reading_at_step (s₀ :=
            State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
              (congrArg some hquarstep)), hloc', hgen'⟩))
        · exact Or.inr (Or.inl ⟨d, _, shp, _, reading_at_step (s₀ := State.empty dom dR)
            ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
              (congrArg some hgrantstep)), hloc', hgen'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨_, reading_at_step (s₀ := State.empty dom dR)
            ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
              (congrArg some hendstep))⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨d, _, reading_at_step (s₀ := State.empty dom dR)
            ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
              (congrArg some hswitchstep))⟩))
      · intro f hf1 hf2 hcon
        obtain ⟨_, hfstep⟩ := reading_at (hcon : (readRun (State.empty dom dR) [] run)[f]? = _)
        cases hrf : run[f] with
        | flushDev cf l g =>
          simp only [hrf, readStep] at hfstep
          cases hfstep
          exact hfree f hf1 hf2 (by omega) hrf
        | _ =>
          simp only [hrf, readStep] at hfstep
          cases hfstep
      · intro k hk1 hk2 hkcon
        obtain ⟨_, hkstep⟩ := reading_at (hkcon : (readRun (State.empty dom dR) [] run)[k]? = _)
        cases hrk : run[k] with
        | crash => exact hnocr k hk1 hk2 (by omega) hrk
        | _ =>
          simp only [hrk, readStep] at hkstep
          cases hkstep
      · intro hrevk
        rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp, hfreestep⟩ | ⟨_, hquarstep⟩ |
          ⟨d, a, shp, hgrantstep⟩ | ⟨_, hendstep⟩ | ⟨d, _, hswitchstep⟩
        · rcases hflush with hio | hnotrev
          · exact hio
          · have hin := revoked_kept (State.empty dom dR) run hres n hle r c' via' _ hrlt
              ((List.getElem?_eq_getElem (by omega : r < run.length)).trans (congrArg some hrevstep))
            rw [hloc', hgen'] at hin
            exact absurd hin hnotrev
        · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
          obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
          obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
          have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
          rw [h1] at hfreestep
          simp only [Option.some.injEq, ↓reduceCtorEq] at hfreestep
        · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
          obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
          obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
          have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
          rw [h1] at hquarstep
          simp only [Option.some.injEq, ↓reduceCtorEq] at hquarstep
        · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
          obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
          obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
          have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
          rw [h1] at hgrantstep
          simp only [Option.some.injEq, ↓reduceCtorEq] at hgrantstep
        · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
          obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
          obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
          have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
          rw [h1] at hendstep
          simp only [Option.some.injEq, ↓reduceCtorEq] at hendstep
        · obtain ⟨c'', h'', shp'', hev⟩ := hrevk
          obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[r]? = _)
          obtain ⟨cap0, shp0, hr0, hh⟩ := readStep_revoke_inv hs.symm
          have h1 : run[r] = .revoke c'' cap0 shp0 := hr0
          rw [h1] at hswitchstep
          simp only [Option.some.injEq, ↓reduceCtorEq] at hswitchstep
    have halloc : ∃ nn c' size oo lb k pu du ly shp, ((readX dom dR run).event nn =
          some (.alloc c' hnd.loc size hnd.gen oo lb k pu du ly shp) ∨
        ∃ content, (readX dom dR run).event nn =
          some (.allocFresh c' hnd.loc size hnd.gen oo lb k pu du ly shp content)) ∧
        OnPages hw hnd.loc size ev.loc ∧
        (¬ (readX dom dR run).EndedBefore hnd.loc hnd.gen n →
          hnd.loc ≤ ev.loc → ev.loc < hnd.loc + size →
            ly (ev.loc - hnd.loc) = none ∨ ly (ev.loc - hnd.loc) = some (ev.ty, ev.width)) := by
      obtain ⟨r, _, c', via', cellU, hrlt, hstep, hloc', hgen', hcellU, hgenU, hszU, -, -, -, -⟩ :=
        devCache_mem_revoke hres (run := run) n hle o hnd.loc hnd.gen sz hcache
      obtain ⟨a, c'', du, shp, _, he⟩ :=
        cells_created_kind dom run hres r (by omega) hnd.loc cellU hcellU
      refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
        cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
      · rw [← hgenU]
        rcases he with he | ⟨cv, he⟩
        · exact Or.inl he
        · exact Or.inr ⟨cv, he⟩
      · rw [hszU]
        refine ⟨hpg, ?_⟩
        intro hno hb1 hb2
        have hlayoutLoss : cellU.layout (ev.loc - hnd.loc) = none ∨
              cellU.layout (ev.loc - hnd.loc) = some (ev.ty, ev.width) := by
          obtain ⟨cellNow, hcellNow, hgenNow, hlayoutEq⟩ := hmem
          obtain ⟨a2, c2, du2, shp3, _, he2⟩ := cells_created_kind dom run hres n hle hnd.loc
            cellNow hcellNow
          have haa : a2 = a := by
            by_contra hne
            rw [hgenU] at he
            rw [← hgenNow] at he2
            have hev : (readX dom dR run).event a =
                  some (.alloc c'' hnd.loc cellU.size hnd.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp) ∨
                ∃ content, (readX dom dR run).event a =
                  some (.allocFresh c'' hnd.loc cellU.size hnd.gen cellU.owner cellU.label
                    (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp content) := he
            have hev2 : (readX dom dR run).event a2 =
                  some (.alloc c2 hnd.loc cellNow.size hnd.gen cellNow.owner cellNow.label
                    (toCellKind cellNow.kind cellNow.exec) cellNow.purpose du2 cellNow.layout shp3) ∨
                ∃ content, (readX dom dR run).event a2 =
                  some (.allocFresh c2 hnd.loc cellNow.size hnd.gen cellNow.owner cellNow.label
                    (toCellKind cellNow.kind cellNow.exec) cellNow.purpose du2 cellNow.layout shp3 content) := he2
            rcases hev with hev | ⟨cv1, hev⟩ <;> rcases hev2 with hev2 | ⟨cv2, hev2⟩
            · exact reading_freshGen (dR := dR) (State.empty dom dR) run dom hres a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) (fun h : a = a2 => hne h.symm) (Or.inl hev) (Or.inl hev2)
            · exact reading_freshGen (dR := dR) (State.empty dom dR) run dom hres a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv2 (fun h : a = a2 => hne h.symm) (Or.inl hev) (Or.inr hev2)
            · exact reading_freshGen (dR := dR) (State.empty dom dR) run dom hres a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 (fun _ => 0) (fun h : a = a2 => hne h.symm) (Or.inr hev) (Or.inl hev2)
            · exact reading_freshGen (dR := dR) (State.empty dom dR) run dom hres a a2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 cv2 (fun h : a = a2 => hne h.symm) (Or.inr hev) (Or.inr hev2)
          subst haa
          have hly : cellU.layout = cellNow.layout := by
            rcases he with he | ⟨cv, he⟩ <;> rcases he2 with he2 | ⟨cv2, he2⟩
            · have h := he.symm.trans he2
              simp only [Option.some.injEq, Ev.alloc.injEq] at h
              obtain ⟨_, _, _, _, _, _, _, _, _, hly, _⟩ := h
              exact hly
            · have h := he.symm.trans he2
              cases h
            · have h := he.symm.trans he2
              cases h
            · have h := he.symm.trans he2
              simp only [Option.some.injEq, Ev.allocFresh.injEq] at h
              obtain ⟨_, _, _, _, _, _, _, _, _, hly, _, _, _⟩ := h
              exact hly
          exact Or.inr (by rw [hly]; exact hlayoutEq)
        rcases hstep with ⟨_, hrevstep⟩ | ⟨d, shp2, hfreestep⟩ | ⟨_, hquarstep⟩ |
          ⟨d, a3, shp2, hgrantstep⟩ | ⟨_, hendstep⟩ | ⟨d, _, hswitchstep⟩
        · exact absurd ⟨r, hrlt, Or.inr (Or.inr ⟨c', toHandle via', _, reading_at_step (s₀ :=
            State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
              (congrArg some hrevstep)), hloc', hgen'⟩)⟩ hno
        · exact absurd ⟨r, hrlt, Or.inl ⟨c', toHandle via', d, shp2, reading_at_step (s₀ :=
            State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
              (congrArg some hfreestep)), hloc', hgen'⟩⟩ hno
        · exact absurd ⟨r, hrlt, Or.inr (Or.inl ⟨c', toHandle via', _, reading_at_step (s₀ :=
            State.empty dom dR) ((List.getElem?_eq_getElem (by omega : r < run.length)).trans
              (congrArg some hquarstep)), hloc', hgen'⟩)⟩ hno
        · exact hlayoutLoss
        · exact hlayoutLoss
        · exact hlayoutLoss
    exact ⟨Or.inr hstale, hwr, Or.inr (Or.inl hstale), halloc⟩

end Gabbro.Core.AB
