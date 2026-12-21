module

public import Core.Trusted.Proofs.AB.Agree.Temporal
public import Core.Trusted.Proofs.AB.Agree.Crypto

/-!
  Temporal safety of the reading, completed with the wrap and nonce clauses cryptographic
  hygiene already gives for the reading, which `Agree.Temporal` cannot import without a cycle.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A to B for the drain clause of `Temporal`: if the pending cap is usable at the drain in
    A, no event between the device write and the drain loses it in B without giving it back
    before the drain. The loss is read in index order (as `held_inv'` reads it), so no
    happens-before path from the loss to the drain is needed; a read-only handle, which no
    protect heals, is excluded by `hwr` (at a drain `memorySafeAt` gives it). -/
theorem drain_no_loses_of_usable {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {i w l : Nat} {h : Handle} {e : Event} {c : Ctx} {cap : Cap}
    (hi : run[i]? = some (.drainDev l)) (hh : toHandle cap = h) (hc : e.ctx = c)
    (hwr : h.write = true)
    (hu : Usable ((State.empty dom dR).after (run.take i)) c cap) :
    ¬ ∃ k, Hb (readX dom dR run) w k ∧ k < i ∧
      (readX dom dR run).Loses e.ctx h k ∧
      (h.write = false ∨
        ∀ g, k ≤ g → g < i → ¬ (readX dom dR run).Gives e.ctx h g) := by
  rintro ⟨k, hb1, hki, hloses, hro | hnogive⟩
  · rw [hwr] at hro; cases hro
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨g, hgi, hgives, hnone⟩ := held_inv' dom run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) c cap hu.1
  rw [hc, ← hh] at hloses hnogive
  rcases Nat.lt_trichotomy g k with hlt | heq | hgt
  · exact hnone k hlt hki hloses
  · exact hnogive g (by omega) hgi hgives
  · exact hnogive g (by omega) hgi hgives

/-- B to A for the drain clause of `Temporal`, contrapositive form: an unhealed loss between
    the device write and the drain makes the pending cap not usable at the drain in A. -/
theorem not_usable_of_drain_loses {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {i w l : Nat} {h : Handle} {e : Event} {c : Ctx} {cap : Cap}
    (hi : run[i]? = some (.drainDev l)) (hh : toHandle cap = h) (hc : e.ctx = c)
    (hwr : h.write = true)
    (hex : ∃ k, Hb (readX dom dR run) w k ∧ k < i ∧
      (readX dom dR run).Loses e.ctx h k ∧
      (h.write = false ∨
        ∀ g, k ≤ g → g < i → ¬ (readX dom dR run).Gives e.ctx h g)) :
    ¬ Usable ((State.empty dom dR).after (run.take i)) c cap :=
  fun hu => drain_no_loses_of_usable hR hi hh hc hwr hu hex

/-- The reading of a run of A is temporally safe. -/
theorem agree_temporal {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Temporal (readX dom dR run) := by
  refine ⟨fun i ev c h he hu => ?_, fun i c key dest he => ?_,
    fun i c key nl v purpose algo dur nf he => ?_, fun f g base gen hf hg => ?_,
    fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb => ?_,
    fun i l w h e hi hnew => ?_⟩
  · by_cases hct : ∃ c' a b d fa fb, ev = .ctEq c' a b d fa fb
    · obtain ⟨c', a, b, d, fa, fb, rfl⟩ := hct
      obtain ⟨rfl, hh⟩ := hu
      exact ctEq_use hR he hh
    · have hne : ∀ c' a b d fa fb, ev ≠ .ctEq c' a b d fa fb :=
        fun c' a b d fa fb h => hct ⟨c', a, b, d, fa, fb, h⟩
      obtain ⟨r, cap, hr, hcu, hcap, hc⟩ := use_of_ev hR he hu hne
      subst hcap hc
      exact ⟨holds_of_use hR hr hcu, live_of_use hR hr hcu⟩
  · have h := (agree_cryptoHygiene hR).2.2.1 i c key dest he
    obtain ⟨_, ⟨b, size, gen, owner, label, kind, purpose, n, _, hb, _, hlive, _, hd, hholds, hdb, hdg, hwr⟩, _⟩ := h
    exact ⟨hd, hholds, hdb.trans hb, hwr, by rw [hdb, hdg]; exact hlive⟩
  · have h := (agree_cryptoHygiene hR).2.1 i c key (some (nl, v)) purpose algo dur nf he
    obtain ⟨_, _, _, hnc⟩ := h
    obtain ⟨hn, hh, hb, hl, _⟩ := (hnc nl v rfl).1
    exact ⟨hn, hh, hb, hl⟩
  · have once : ∀ f g, f < g → (readX dom dR run).Ends f base gen → (readX dom dR run).Ends g base gen → False := by
      intro f g hfg hf hg
      obtain ⟨r, cap, hr, hcu, hl, hgn⟩ := end_used hg
      have hgl : g < run.length := (List.getElem?_eq_some_iff.mp hr).1
      obtain ⟨_, cell, hcell, hlive, hgen⟩ := usable_of_use hR hr hcu
      rw [hl] at hcell
      exact noEnds dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hgl) hcell (hgen.symm.trans hgn) hlive f hfg hf
    rcases Nat.lt_trichotomy f g with h | h | h
    · exact (once f g h hf hg).elim
    · exact h
    · exact (once g f h hg hf).elim
  · by_cases hab : a = b
    · exact hab
    · rcases ha with ⟨c1, d1, y1, shp1, ha'⟩ | ⟨c1, d1, y1, shp1, cv1, ha'⟩ <;>
        rcases hb with ⟨c2, d2, y2, shp2, hb'⟩ | ⟨c2, d2, y2, shp2, cv2, hb'⟩
      · exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) hab (Or.inl ha') (Or.inl hb')).elim
      · exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv2 hab (Or.inl ha') (Or.inr hb')).elim
      · exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 (fun _ => 0) hab (Or.inr ha') (Or.inl hb')).elim
      · exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 cv2 hab (Or.inr ha') (Or.inr hb')).elim
    · obtain ⟨c1, d1, y1, shp1, ha'⟩ := ha
      obtain ⟨c2, d2, y2, shp2, hb'⟩ := hb
      exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab ha' hb').elim
  · obtain ⟨hw_ev, hww, hloc, hwlt, hlatest, hnodrain, hnocrash, hnoR⟩ := hnew
    have hri : run[i]? = some (.drainDev l) := run_drain_of hi
    obtain ⟨c2, v2, E2, hrw, hh2, hl2, hc2, -, -⟩ := run_devWrite_of hw_ev
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
    have hlive : (readX dom dR run).LiveAt w v2.loc v2.gen :=
      live_of_use hR hrw rfl
    refine ⟨by rw [← hh2]; exact hlive, ?_, ?_⟩
    rintro ⟨f, hf, hend⟩
    have hms := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hri).1
    rw [show run[i] = .drainDev l from
      Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hri).1).symm.trans hri)] at hms
    obtain ⟨c3, via3, ev3, hfind, -, hu, -, -⟩ := hms
    obtain ⟨_, cell, hcell, hlive3, hgen3⟩ := hu
    have hlatest' : ∀ k, w < k → k < i → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l := by
      intro k hk1 hk2 c v e hk3
      have hklen : k < run.length := (List.getElem?_eq_some_iff.mp hk3).1
      have hms2 := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms2
      exact hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms2.1]; rfl)
    have hfind2 : ((State.empty dom dR).after (run.take i)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2) :=
      devPending_find_of_devWrite hrw (hl2.symm.trans hloc) hwlt
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri).1)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩)
        (fun k hk1 hk2 d hk3 => hnoR k hk1 hk2 d (ev_of_run hk3)) hlatest'
    have hvia3 : via3 = v2 :=
      congrArg (fun p : Ctx × Cap × Event => p.2.1) (Option.some.inj (hfind.symm.trans hfind2))
    subst hvia3
    rw [← hh2] at hend
    exact noEnds dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri).1)
      hcell hgen3.symm hlive3 f hf hend
    have hri2 : run[i]? = some (.drainDev l) := run_drain_of hi
    obtain ⟨c4, v4, E4, hrw4, hh4, hl4, hc4, -, -⟩ := run_devWrite_of hw_ev
    have hms4 := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hri2).1
    rw [show run[i] = .drainDev l from
      Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hri2).1).symm.trans hri2)] at hms4
    obtain ⟨c5, via5, ev5, hfind5, -, hu5, hw5, -⟩ := hms4
    have hlatest5 : ∀ k, w < k → k < i → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l := by
      intro k hk1 hk2 c v e hk3
      have hms5 := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms5
      exact hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms5.1]; rfl)
    have hfind6 : ((State.empty dom dR).after (run.take i)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c4, v4, E4) :=
      devPending_find_of_devWrite hrw4 (hl4.symm.trans hloc) hwlt
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri2).1)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩)
        (fun k hk1 hk2 d hk3 => hnoR k hk1 hk2 d (ev_of_run hk3)) hlatest5
    have hvia6 : via5 = v4 :=
      congrArg (fun p : Ctx × Cap × Event => p.2.1) (Option.some.inj (hfind5.symm.trans hfind6))
    subst hvia6
    have hc5 : c5 = c4 :=
      congrArg (fun p : Ctx × Cap × Event => p.1) (Option.some.inj (hfind5.symm.trans hfind6))
    subst hc5
    have hctx6 : e.ctx = c5 := by
      have h1 := ctx_of_run hR hrw4
      obtain ⟨hk6, hs6⟩ := reading_at (hw_ev : (readRun (State.empty dom dR) [] run)[w]? = _)
      have hget6 : run[w] = .devWrite c5 via5 E4 :=
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hrw4).1).symm.trans hrw4)
      rw [hget6] at hs6
      rw [← hs6] at h1
      exact h1
    exact drain_no_loses_of_usable hR hri2 hh4 hctx6 (by rw [← hh4]; exact hw5) hu5


end Gabbro.Core.AB
