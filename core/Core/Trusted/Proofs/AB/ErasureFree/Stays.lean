module

public import Core.Trusted.Proofs.AB.Agree.Crypto
public import Core.Trusted.Proofs.AB.Agree.Held

/-
  The erasure at a domain change spares what stays in the domain: a cell another running context of the domain holds.
  A reads the holder from its state at the switch, B from the events before it in index order; a holder of A is one
  of B, so what B demands of the reading A demanded of the run.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A context that runs in a domain in A runs there in the reading. -/
theorem runs_read {dom : Ctx → Domain} {run : Run} (hres : ∀ snap : Snap, .restore snap ∉ run) {i : Nat}
    (hi : i ≤ run.length) {c' : Ctx} {d : Domain} (h : ((State.empty dom dR).after (run.take i)).RunsIn c' d) :
    (readX dom dR ua run).RunsIn c' d i := by
  obtain ⟨hst, hen, hdom⟩ := h
  refine ⟨?_, fun e he hev => ?_, (domainAtIdx_readX hres i hi c').trans hdom⟩
  · by_cases h0 : c' = 0
    · exact Or.inl h0
    · obtain ⟨k, c0, d, hki, hrk, hnk⟩ := started_origin dom run c' h0 hres i hi hst
      refine Or.inr ⟨k, c0, d, ev_of_run hrk, hki, fun m h1 h2 => ⟨fun hc => ?_, fun hc => ?_⟩⟩
      · exact (hnk m h1 h2).1 ((crash_reading (dR := dR) (dom := dom)).mpr hc)
      · exact (hnk m h1 h2).2 ((crashWarm_reading (dR := dR) (dom := dom)).mpr hc)
  · obtain ⟨shp, hrun⟩ : ∃ shp, run[e]? = some (.endCtx c' shp) ∨ ∃ c0 shp, run[e]? = some (.preempt c0 c' shp) := by
      obtain ⟨shp, hev | ⟨c0, hs, hev⟩⟩ := hev
      · refine ⟨shp, Or.inl ?_⟩
        obtain ⟨hel, hst⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[e]? = _)
        rw [List.getElem?_eq_getElem hel, readStep_endCtx hst.symm]
      · obtain ⟨hel, hst⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[e]? = _)
        exact ⟨shp, Or.inr ⟨c0, shp, by rw [List.getElem?_eq_getElem hel, (readStep_preempt_inv hst.symm).1]⟩⟩
    obtain ⟨k, hek, hki, hk⟩ := ended_crash_origin dom run c' hres i hi hen e shp he hrun
    refine ⟨k, Nat.lt_of_le_of_ne hek fun heq => ?_, hki,
      hk.imp (crash_reading (dR := dR) (dom := dom)).mp (crashWarm_reading (dR := dR) (dom := dom)).mp⟩
    subst heq
    rcases hrun with hr | ⟨_, _, hr⟩ <;> rcases hk with hk | hk <;> (rw [hr] at hk; cases hk)
/-- A cell that stays in the domain in A stays there in the reading. -/
theorem stays_read {dom : Ctx → Domain} {run : Run} (hres : ∀ snap : Snap, .restore snap ∉ run) {i : Nat}
    (hi : i ≤ run.length) {c : Ctx} {base : Nat}
    (h : StaysInDomain ((State.empty dom dR).after (run.take i)) c base) :
    (readX dom dR ua run).StaysInDomain c (((State.empty dom dR).after (run.take i)).dom c) base i := by
  obtain ⟨c', cap, hne, hrun, ⟨hmem, cell, hcell, hlive, hgen⟩, hb⟩ := h
  obtain ⟨s, hs, hgive, hnone⟩ := held_inv dom run dom hres i hi c' cap hmem hrun.2.1
  refine ⟨c', toHandle cap, cell.size, hne, runs_read hres hi hrun, hb, ?_, s, hs, hgive, hnone⟩
  · have hc := cellsAt_after (ua := ua) (dR := dR) dom dom run hres i hi base
    rw [← hb, hcell] at hc
    rw [← hb, show (toHandle cap).gen = cap.gen from rfl, hgen, ← hlive]
    exact hc

/-- No step at `u` creates a cell at `base`. -/
def NoAllocAt (run : Run) (base u : Nat) : Prop :=
  ∀ c sz lb kd p du ly ex shp, run[u]? ≠ some (.alloc c base sz lb kd p du ly ex shp) ∧
    ∀ content, run[u]? ≠ some (.allocFresh c base sz lb kd p du ly ex shp content)

/-- A base no start has created a cell at since the last crash had its last creation before a crash. -/
theorem not_since_crash {dom : Ctx → Domain} {run : Run} (hres : ∀ snap : Snap, .restore snap ∉ run) (base : Nat) :
    ∀ i, i ≤ run.length → base ∉ ((State.empty dom dR).after (run.take i)).sinceStart →
      (∃ k, (run[k]? = some .crash ∨ run[k]? = some .crashWarm) ∧ k < i ∧ ∀ u, k < u → u < i → NoAllocAt run base u) ∨
        ∀ u, u < i → NoAllocAt run base u := by
  intro i
  induction i with
  | zero => exact fun _ _ => .inr fun u hu => absurd hu (Nat.not_lt_zero u)
  | succ i ih =>
    intro hi hn
    have hg : run[i]? = some run[i] := List.getElem?_eq_getElem hi
    by_cases hcr : run[i] = .crash ∨ run[i] = .crashWarm
    · refine .inl ⟨i, hcr.imp (fun h => hg.trans (congrArg some h)) (fun h => hg.trans (congrArg some h)), Nat.lt_succ_self i, fun u h1 h2 => ?_⟩
      exact absurd h1 (Nat.not_lt.mpr (Nat.le_of_lt_succ h2))
    · rw [after_succ _ run hi] at hn
      have hi0 : NoAllocAt run base i := fun c sz lb kd p du ly ex shp =>
        ⟨fun h => hn (by rw [Option.some.inj (hg.symm.trans h)]; exact List.mem_cons_self),
          fun content h => hn (by rw [Option.some.inj (hg.symm.trans h)]; exact List.mem_cons_self)⟩
      have hstep : ∀ u, (u < i → NoAllocAt run base u) → u < i + 1 → NoAllocAt run base u := fun u h h1 => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h2 | rfl
        · exact h h2
        · exact hi0
      rcases ih (Nat.le_of_lt hi) (fun h => hn (apply_sinceStart_mono _ _
        ⟨fun h => hcr (.inl h), fun h => hcr (.inr h)⟩
        (fun snap h => hres snap (h ▸ List.getElem_mem hi)) h)) with ⟨k, hk, hki, h⟩ | h
      · exact .inl ⟨k, hk, Nat.lt_succ_of_lt hki, fun u h1 h2 => hstep u (h u h1) h2⟩
      · exact .inr fun u h1 => hstep u (h u) h1

/-- The durable cell A finds left in place, held by nobody or ended by a crash, is left in place in the reading. -/
theorem leftDurable_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} (hi : i ≤ run.length) {c : Ctx} {base : Nat}
    (h : LeftDurable ((State.empty dom dR).after (run.take i)) c base) :
    (readX dom dR ua run).LeftDurable (((State.empty dom dR).after (run.take i)).dom c) base i := by
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  obtain ⟨cell, hcell, how, hdur, hst⟩ := h
  obtain ⟨a, c', du, shp, ha, he⟩ := cells_created_kind dom run hres i hi base cell hcell
  refine ⟨a, cell.size, cell.gen, cell.label, toCellKind cell.kind cell.exec, cell.purpose, cell.state, ?_, ha, ?_, ?_, ?_⟩
  · rw [← how]
    rcases he with he | ⟨content, he⟩
    · exact .inl ⟨c', du, cell.layout, shp, he⟩
    · exact .inr ⟨c', du, cell.layout, shp, content, he⟩
  · have hc := cellsAt_after (ua := ua) (dR := dR) dom dom run hres i hi base
    rw [hcell] at hc
    exact hc
  · exact (empty_after_durRegion _ _ _ (fun snap hm => hres snap (List.mem_of_mem_take hm))).symm.trans hdur
  · rcases hst with ⟨hlive, hnone⟩ | ⟨hfr, hns⟩
    · refine .inl ⟨hlive, fun c' h s hb hg hs hgive => Classical.byContradiction fun hno => ?_⟩
      obtain ⟨cap, hin, hcap⟩ := gives_to_held hR (by omega) hgive
      subst hcap
      have hst := held_stays hres (fun k h1 h2 hl => hno ⟨k, h1, h2, hl⟩) hi (i - (s + 1)) (by omega) hin
      rw [show s + 1 + (i - (s + 1)) = i by omega] at hst
      exact hnone c' cap hst hb hg
    · have hmade : ∀ u, NoAllocAt run base u → ∀ size' gen' o l kd p,
          ¬ (readX dom dR ua run).Created u base size' gen' o l kd p := by
        rintro u hu size' gen' o l kd p (⟨c0, du0, ly0, shp0, h⟩ | ⟨c0, du0, ly0, shp0, ct, h⟩)
        · obtain ⟨_, _, _, h, -, -⟩ := run_alloc_of h
          exact (hu _ _ _ _ _ _ _ _ _).1 h
        · obtain ⟨_, _, _, _, h, -, -⟩ := run_allocFresh_of h
          exact (hu _ _ _ _ _ _ _ _ _).2 _ h
      refine .inr ⟨hfr, ?_⟩
      rcases not_since_crash (dR := dR) (dom := dom) hres base i hi hns with ⟨k, hk, hki, h⟩ | h
      · exact ⟨k, hk.imp (crash_reading (dR := dR) (dom := dom)).mp (crashWarm_reading (dR := dR) (dom := dom)).mp, hki,
          fun u size' gen' o l kd p h1 h2 => hmade u (h u h1 h2) _ _ _ _ _ _⟩
      · exfalso
        rcases he with he | ⟨content, he⟩
        · exact hmade a (h a ha) _ _ _ _ _ _ (.inl ⟨c', du, cell.layout, shp, he⟩)
        · exact hmade a (h a ha) _ _ _ _ _ _ (.inr ⟨c', du, cell.layout, shp, content, he⟩)

end Gabbro.Core.AB
