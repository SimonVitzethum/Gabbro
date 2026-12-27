module

public import Core.Trusted.Proofs.AB.ErasureLabels
public import Core.Trusted.Proofs.Ref.RaceSteps

/-!
  A and B agree on erasure at the end of a cell's life. A free, a quarantine or a revoke of a cell
  whose secret write records remain is an erasure violation on A (`CellErased`), so between the write
  and the life-ending step a step zeroing the word comes in between, and B reads the same zeroing
  before the free, quarantine or revoke, exactly as at a domain switch (`Agree.Erasure`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Classical

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The step of A at a life-ending event of the reading: the erased cell it ends, the erasure
    obligation at that step, and the live cell with its generation. -/
theorem endsLife_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {k : Nat} {h : Handle}
    (he : (readX dom dR ua run).EndsLife k h) :
    ∃ vf, k < run.length ∧ (run[k]?).bind Step.capEnded = some vf ∧ vf.loc = h.base ∧
      vf.gen = h.gen ∧
      (CellErased decl.outside ((State.empty dom dR).after (run.take k)) vf ∧
        ((readX dom dR ua run).Frees k h.base h.gen →
          CellErased (fun _ => false) ((State.empty dom dR).after (run.take k)) vf)) ∧
      ∃ cell, ((State.empty dom dR).after (run.take k)).cells vf.loc = some cell ∧
        vf.gen = cell.gen := by
  rcases he with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
  · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
    have hget : run[k]? = some run[k] := List.getElem?_eq_getElem hk
    have her := allSteps_at hR.guar.erasure hk
    have hmsw := allSteps_at hR.guar.memorySafe hk
    revert hs hget her hmsw
    generalize run[k] = st
    intro hs hget her hmsw
    cases st with
    | free c' vf _ _ =>
      simp only [readStep] at hs
      injection hs with _ hh _ _
      obtain ⟨cellf, hcf, hgf⟩ : ∃ cell, ((State.empty dom dR).after (run.take k)).cells vf.loc = some cell ∧
          vf.gen = cell.gen := by
        rcases hmsw with ⟨⟨_, cellf, hcf, _, hgf⟩, _⟩ | ⟨_, _, cellf, hcf, _, hgf⟩ <;> exact ⟨cellf, hcf, hgf⟩
      exact ⟨vf, hk, by rw [hget]; rfl, (congrArg Handle.base hh).symm, (congrArg Handle.gen hh).symm,
        ⟨⟨fun c hc hg hp o l h1 h2 h3 => absurd (her.1 c hc hg hp o l h1 h2 h3) Bool.false_ne_true, her.2⟩,
          fun _ => her⟩,
        cellf, hcf, hgf⟩
    | _ => simp only [readStep] at hs; cases hs
  · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
    have hget : run[k]? = some run[k] := List.getElem?_eq_getElem hk
    have her := allSteps_at hR.guar.erasure hk
    have hmsw := allSteps_at hR.guar.memorySafe hk
    revert hs hget her hmsw
    generalize run[k] = st
    intro hs hget her hmsw
    cases st with
    | quarantine c' vf _ =>
      simp only [readStep] at hs
      injection hs with _ hh _
      obtain ⟨cellf, hcf, _, hgf⟩ := hmsw.2
      exact ⟨vf, hk, by rw [hget]; rfl, (congrArg Handle.base hh).symm, (congrArg Handle.gen hh).symm,
        ⟨her, fun ⟨_, _, _, _, hf, _⟩ => nomatch he.symm.trans hf⟩, cellf, hcf, hgf⟩
    | _ => simp only [readStep] at hs; cases hs
  · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
    have hget : run[k]? = some run[k] := List.getElem?_eq_getElem hk
    have her := allSteps_at hR.guar.erasure hk
    have hmsw := allSteps_at hR.guar.memorySafe hk
    revert hs hget her hmsw
    generalize run[k] = st
    intro hs hget her hmsw
    cases st with
    | revoke c' vf _ =>
      simp only [readStep] at hs
      injection hs with _ hh _
      obtain ⟨cellf, hcf, _, hgf⟩ := hmsw.2
      exact ⟨vf, hk, by rw [hget]; rfl, (congrArg Handle.base hh).symm, (congrArg Handle.gen hh).symm,
        ⟨her, fun ⟨_, _, _, _, hf, _⟩ => nomatch he.symm.trans hf⟩, cellf, hcf, hgf⟩
    | _ => simp only [readStep] at hs; cases hs

/-- When the reading of a run of A ends a cell, every secret its cell's handle wrote before has been
    erased between the write and the end. -/
theorem agree_erasure_labels_free {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    ∀ i h, (readX dom dR ua run).EndsLife i h → ∀ w hw' e a dur,
      (readX dom dR ua run).event w = some (.access hw' e a dur) → e.kind.writes = true → 0 < e.label →
      hw'.base = h.base → hw'.gen = h.gen → w < i →
        (∃ z, ((∃ c hh, (readX dom dR ua run).event z = some (.erase c hh) ∧
              (readX dom dR ua run).Covers hh e.loc) ∧
            (Hb (readX dom dR ua run) w z ∨ ((readX dom dR ua run).TakenOver e.ctx z ∧ w < z)) ∧ Hb (readX dom dR ua run) z i) ∨
          (((∃ c base size gen owner label kind purpose d ly shp,
            (readX dom dR ua run).event z =
              some (.alloc c base size gen owner label kind purpose d ly shp) ∧
              base ≤ e.loc ∧ e.loc < base + size ∧
              ¬ (readX dom dR ua run).KeepsAt z) ∨
            (readX dom dR ua run).FreshAt z e.loc ∨
            ∃ v, (readX dom dR ua run).Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i)) ∨
        ((readX dom dR ua run).CrashBetween w i ∧
          ∀ b n, (readX dom dR ua run).durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n)) := by
  intro i h hend w hw' e a dur hew hwr hlab hbase hgen hwi
  obtain ⟨vf, hil, hbind, hloc, hgen', ⟨herAt, -⟩, -, -, -⟩ := endsLife_run hR hend
  -- the write is a step of A
  obtain ⟨hwl, hs⟩ := reading_at (hew : (readRun (State.empty dom dR) [] run)[w]? = _)
  have hgetw : run[w]? = some run[w] := List.getElem?_eq_getElem hwl
  have hfw := allSteps_at (hR.guar.faithful hR.coh) hwl
  have how := allSteps_at hR.origin hwl
  have hmsw := allSteps_at hR.guar.memorySafe hwl
  revert hs hgetw hfw how hmsw
  generalize run[w] = st
  intro hs hgetw hfw how hmsw
  cases st with
  | access cw v E a' du' =>
    injection hs with hh heE _ _
    subst hh heE
    have hctxw : E.ctx = cw := hfw.1
    have hvloc : v.loc = vf.loc := hbase.trans hloc.symm
    have hvgen : v.gen = vf.gen := hgen.trans hgen'.symm
    -- a write of secret data is a step of the program, of a started context
    have hstw : ((State.empty dom dR).after (run.take w)).started cw = true := by
      rcases how with ⟨c0, hs0, _, _, hc, _⟩ | ho | ⟨hT, _⟩
      · have : cw = c0 := hc
        rw [this]
        exact hs0
      · obtain ⟨_, _, _, _, _, _, _, hl0, _⟩ := ho
        exact absurd hl0 (Nat.ne_of_gt hlab)
      · cases hT
    -- A records the write
    have hrec : ((((State.empty dom dR).after (run.take w)).dom cw), E.loc, v.loc, v.gen) ∈
        ((State.empty dom dR).after (run.take (w + 1))).secretWrites := by
      rw [after_succ _ run hwl]
      rw [List.getElem?_eq_getElem hwl] at hgetw
      rw [Option.some.inj hgetw]
      show _ ∈ (if E.kind.writes && decide (0 < E.label) then _ else _)
      rw [hwr, decide_eq_true hlab]
      exact List.mem_cons_self ..
    have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
      fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    -- a crash in between ends a secret outside the durable region
    by_cases hcr : ∃ k, w < k ∧ k < i ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm) ∧
        ((State.empty dom dR).after (run.take k)).inDurable E.loc = false
    · obtain ⟨k, h1, h2, hk, hnd⟩ := hcr
      rcases hk with hk | hk
      · have hkB := (crash_reading (dR := dR) (dom := dom)).mp hk
        refine Or.inr ⟨⟨k, Or.inl hkB, hb_to_crash h1 (hsome w hwl) hkB, hb_from_crash h2 hkB (hsome i hil)⟩,
          fun b n hd hin => ?_⟩
        have hdr : ((State.empty dom dR).after (run.take k)).durRegion = some (b, n) :=
          (empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))).trans hd
        have hin' : ((State.empty dom dR).after (run.take k)).inDurable E.loc = true := by
          unfold State.inDurable
          rw [hdr]
          exact decide_eq_true hin
        rw [hin'] at hnd
        cases hnd
      · have hkB := (crashWarm_reading (dR := dR) (dom := dom)).mp hk
        refine Or.inr ⟨⟨k, Or.inr hkB, hb_to_crashWarm h1 (hsome w hwl) hkB, hb_from_crashWarm h2 hkB (hsome i hil)⟩,
          fun b n hd hin => ?_⟩
        have hdr : ((State.empty dom dR).after (run.take k)).durRegion = some (b, n) :=
          (empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))).trans hd
        have hin' : ((State.empty dom dR).after (run.take k)).inDurable E.loc = true := by
          unfold State.inDurable
          rw [hdr]
          exact decide_eq_true hin
        rw [hin'] at hnd
        cases hnd
    -- the record is gone at the end, so a step zeroing the word comes in between
    have hgone : ∀ d', (d', E.loc, v.loc, v.gen) ∉ ((State.empty dom dR).after (run.take i)).secretWrites := by
      intro d' hin
      rcases herAt.2 _ hin with h1 | h1
      · exact h1 hvloc
      · exact h1 hvgen
    have hex : ∃ k, w < k ∧ k < i ∧
        ((∃ cz e', run[k]? = some (.erase cz e') ∧ e'.loc ≤ E.loc ∧
            E.loc < e'.loc + (((State.empty dom dR).after (run.take k)).cells e'.loc).elim 1 Cell.size) ∨
         (∃ c b sz lb kd p du ly ex shp, run[k]? = some (.alloc c b sz lb kd p du ly ex shp) ∧
            ((State.empty dom dR).after (run.take k)).keeps c b sz lb kd ex = false ∧
            b ≤ E.loc ∧ E.loc < b + sz) ∨
         (∃ c b sz lb kd p du ly ex shp content, run[k]? = some (.allocFresh c b sz lb kd p du ly ex shp content) ∧
            ((State.empty dom dR).after (run.take k)).keeps c b sz lb kd ex = false ∧
            b ≤ E.loc ∧ E.loc < b + sz) ∨
         (∃ l, run[k]? = some (.fault l 0) ∧ l = E.loc)) := by
      apply Classical.byContradiction
      intro hne
      obtain ⟨d1, h1, -⟩ := secret_follows (init := State.empty dom dR) (m := w + 1) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (w + 1)) (by omega) hrec
        (fun k h1 h2 cz e' hk hl hg => hne ⟨k, by omega, by omega, Or.inl ⟨cz, e', hk, hl, hg⟩⟩)
        (fun k h1 h2 c b sz lb kd p du ly ex shp hk hkeep hb1 hb2 =>
          hne ⟨k, by omega, by omega, Or.inr (Or.inl ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, hk, hkeep, hb1, hb2⟩)⟩)
        (fun k h1 h2 l hk hl => hne ⟨k, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨l, hk, hl⟩))⟩)
        (fun k h1 h2 hk hnd => hcr ⟨k, by omega, by omega, hk, hnd⟩)
      rw [show w + 1 + (i - (w + 1)) = i by omega] at h1
      exact hgone d1 h1
    obtain ⟨z, hwz, hzi, hzP, hzmin⟩ : ∃ z, w < z ∧ z < i ∧
        ((∃ cz e', run[z]? = some (.erase cz e') ∧ e'.loc ≤ E.loc ∧
            E.loc < e'.loc + (((State.empty dom dR).after (run.take z)).cells e'.loc).elim 1 Cell.size) ∨
          (∃ c b sz lb kd p du ly ex shp, run[z]? = some (.alloc c b sz lb kd p du ly ex shp) ∧
            ((State.empty dom dR).after (run.take z)).keeps c b sz lb kd ex = false ∧ b ≤ E.loc ∧
            E.loc < b + sz) ∨
          (∃ c b sz lb kd p du ly ex shp content, run[z]? = some (.allocFresh c b sz lb kd p du ly ex shp content) ∧
            ((State.empty dom dR).after (run.take z)).keeps c b sz lb kd ex = false ∧ b ≤ E.loc ∧
            E.loc < b + sz) ∨
          (∃ l, run[z]? = some (.fault l 0) ∧ l = E.loc)) ∧
        ∀ k, w < k → k < z → ¬ ((∃ cz e', run[k]? = some (.erase cz e') ∧ e'.loc ≤ E.loc ∧
            E.loc < e'.loc + (((State.empty dom dR).after (run.take k)).cells e'.loc).elim 1 Cell.size) ∨
          (∃ c b sz lb kd p du ly ex shp, run[k]? = some (.alloc c b sz lb kd p du ly ex shp) ∧
            ((State.empty dom dR).after (run.take k)).keeps c b sz lb kd ex = false ∧ b ≤ E.loc ∧
            E.loc < b + sz) ∨
          (∃ c b sz lb kd p du ly ex shp content, run[k]? = some (.allocFresh c b sz lb kd p du ly ex shp content) ∧
            ((State.empty dom dR).after (run.take k)).keeps c b sz lb kd ex = false ∧ b ≤ E.loc ∧
            E.loc < b + sz) ∨
          (∃ l, run[k]? = some (.fault l 0) ∧ l = E.loc)) := by
      refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
        (Nat.find_spec hex).2.2, ?_⟩
      intro k hk1 hk2 hz2
      have hzi' := (Nat.find_spec hex).2.1
      exact Nat.find_min hex hk2 ⟨hk1, by omega, hz2⟩
    rcases hzP with ⟨cz, e', hrz, hzl, hzh⟩ |
      ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, hrz, hkeep, hb1, hb2⟩ |
      ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, content, hrz, hkeep, hb1, hb2⟩ | ⟨l, hrz, hl⟩
    · have hgetz : run[z]? = some run[z] := List.getElem?_eq_getElem (by omega)
      have hzw : Hb (readX dom dR ua run) w z ∨ (readX dom dR ua run).TakenOver cw z ∧ w < z := by
        by_cases hcrash : ∃ k, w < k ∧ k < z ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm)
        · obtain ⟨k, hk1, hk2, hkcr⟩ := hcrash
          have hs1 : StepHb run w k :=
            StepHb.sync ⟨hk1, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, hgetw⟩, hkcr⟩)))⟩
          have hs2 : StepHb run k z :=
            StepHb.sync ⟨hk2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hkcr, ⟨_, hgetz⟩⟩))))⟩
          exact Or.inl (stepHb_read hR (StepHb.trans hs1 hs2))
        · by_cases hto : TakenOver run cw z
          · exact Or.inr ⟨takenOver_read hto, hwz⟩
          refine Or.inl (stepHb_read hR (hR.guar.raceFree.2.2.2.1 w z cw v E a' du' cz e' hgetw hwr hstw hto hrz hwz hzl hzh
            (fun k hk1 hk2 => ⟨fun hkcr => hcrash ⟨k, hk1, hk2, Or.inl hkcr⟩,
              fun hkcr => hcrash ⟨k, hk1, hk2, Or.inr hkcr⟩⟩)))
      have hrecZ : ∃ d1, (d1, E.loc, v.loc, v.gen) ∈ ((State.empty dom dR).after (run.take z)).secretWrites := by
        obtain ⟨d1, hst, -⟩ := secret_follows (init := State.empty dom dR) (m := w + 1) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (z - (w + 1)) (by omega) hrec
          (fun k hk1 hk2 cz' e' hk hl hg => hzmin k (by omega) (by omega) (Or.inl ⟨cz', e', hk, hl, hg⟩))
          (fun k hk1 hk2 c' b' sz' lb' kd' p' du' ly' ex' shp' hk hkeep hb1' hb2' =>
            hzmin k (by omega) (by omega)
              (Or.inr (Or.inl ⟨c', b', sz', lb', kd', p', du', ly', ex', shp', hk, hkeep, hb1', hb2'⟩)))
          (fun k hk1 hk2 l hk hl => hzmin k (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨l, hk, hl⟩))))
          (fun k hk1 hk2 hkcr hknd => hcr ⟨k, by omega, by omega, hkcr, hknd⟩)
        rw [show w + 1 + (z - (w + 1)) = z by omega] at hst
        exact ⟨d1, hst⟩
      obtain ⟨d1, hrecZ⟩ := hrecZ
      rw [hvloc, hvgen] at hrecZ
      have hzi2 : Hb (readX dom dR ua run) z i :=
        stepHb_read hR (hR.guar.raceFree.2.2.2.2.2 i z vf cz e' hbind hrz hzi
          ⟨d1, E.loc, hrecZ, hzl, hzh⟩)
      exact Or.inl ⟨z, Or.inl ⟨⟨cz, toHandle e', ev_of_run (dom := dom) (dR := dR) hrz,
        covers_of_erase hR hrz hzl hzh⟩, hzw.imp id (fun h => ⟨hctxw.symm ▸ h.1, h.2⟩), hzi2⟩⟩
    · have hnk : ¬ (readX dom dR ua run).KeepsAt z := by
        intro hk
        have hk2 := (keepsAt_run hR hrz).mp hk
        rw [hk2] at hkeep
        cases hkeep
      exact Or.inl ⟨z, Or.inr ⟨Or.inl ⟨c, b, sz, _, _, lb, _, p, du, ly, shp,
        ev_of_run (dom := dom) (dR := dR) hrz, hb1, hb2, hnk⟩, hwz, hzi⟩⟩
    · have hnk : ¬ (readX dom dR ua run).KeepsAt z := by
        intro hk
        have hk2 := (crypto_keepsAt_run_fresh hR hrz).mp hk
        rw [hk2] at hkeep
        cases hkeep
      exact Or.inl ⟨z, Or.inr ⟨Or.inr (Or.inl ⟨c, b, sz, _, _, lb, _, p, du, ly, shp, content,
        ev_of_run (dom := dom) (dR := dR) hrz, hb1, hb2, hnk⟩), hwz, hzi⟩⟩
    · subst hl
      exact Or.inl ⟨z, Or.inr ⟨Or.inr (Or.inr ⟨0, ev_of_run (dom := dom) (dR := dR) hrz, rfl⟩), hwz, hzi⟩⟩
  | _ => cases hs


/-- With only creations at the base that keep their contents and cover `l` (and `l` in the cell at `m`), the
    cell recorded at the base keeps its owner, its label flows into the new label, and it still covers `l`. -/
theorem cell_fields_keeps {dom : Ctx → Domain} {run : Run} {base m l : Nat} {cell : Cell}
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (hl0 : base ≤ l) (hl1 : l < base + cell.size) :
    ∀ d, m + d ≤ run.length → ((State.empty dom dR).after (run.take m)).cells base = some cell →
      (∀ k, m ≤ k → k < m + d → ∀ c size lb kd p du ly ex shp,
        (run[k]? = some (.alloc c base size lb kd p du ly ex shp) ∨
          ∃ content, run[k]? = some (.allocFresh c base size lb kd p du ly ex shp content)) →
        ((State.empty dom dR).after (run.take k)).keeps c base size lb kd ex = true ∧ l < base + size) →
      ∃ cell', ((State.empty dom dR).after (run.take (m + d))).cells base = some cell' ∧
        cell'.owner = cell.owner ∧ Flows cell.label cell'.label ∧ l < base + cell'.size := by
  intro d
  induction d with
  | zero =>
    intro _ h _
    exact ⟨cell, h, rfl, Nat.and_self _, hl1⟩
  | succ d ih =>
    intro hd h hno
    have hk : m + d < run.length := by omega
    obtain ⟨c1, h1, ho, hl, hcov⟩ := ih (by omega) h (fun k h1 h2 => hno k h1 (by omega))
    have hget : run[m + d]? = some run[m + d] := List.getElem?_eq_getElem hk
    rw [show m + (d + 1) = m + d + 1 from rfl, after_succ _ run hk]
    revert hget
    generalize run[m + d] = st
    intro hget
    cases ht : touchesCells st with
    | false =>
      rw [apply_cells_other _ _ ht, h1]
      exact ⟨c1, rfl, ho, hl, hcov⟩
    | true =>
      cases st with
      | alloc c b size lb kd p du ly ex shp =>
        rw [apply_alloc_cells]
        by_cases hb : base = b
        · subst hb
          obtain ⟨hkeep, hcover⟩ := hno (m + d) (by omega) (by omega) c size lb kd p du ly ex shp (Or.inl hget)
          unfold State.keeps at hkeep
          cases hdR : (((State.empty dom dR).after (run.take (m + d)))).durRegion with
          | none =>
            rw [hdR] at hkeep
            cases hkeep
          | some bn =>
            obtain ⟨bd, nd⟩ := bn
            rw [hdR, h1] at hkeep
            rw [Bool.and_eq_true, Bool.and_eq_true] at hkeep
            obtain ⟨⟨_, _⟩, hkf⟩ := hkeep
            unfold Cell.keepsFor at hkf
            rw [Bool.and_eq_true] at hkf
            have hkf1 := hkf.1
            rw [Bool.and_eq_true] at hkf1
            rw [Bool.and_eq_true] at hkf1
            have hflows : decide (Flows c1.label lb) = true := hkf1.1.1
            have howner : decide (c1.owner =
                (((State.empty dom dR).after (run.take (m + d)))).dom c) = true := hkf1.1.2
            rw [decide_eq_true_eq] at hflows howner
            rw [if_pos rfl]
            refine ⟨_, rfl, howner.symm.trans ho, ?_, hcover⟩
            show Flows cell.label lb
            unfold Flows at hl hflows ⊢
            rw [← hl, Nat.and_assoc, hflows]
        · rw [if_neg hb, h1]
          exact ⟨c1, rfl, ho, hl, hcov⟩
      | allocFresh c b size lb kd p du ly ex shp content =>
        rw [apply_allocFresh_cells]
        by_cases hb : base = b
        · subst hb
          obtain ⟨hkeep, hcover⟩ := hno (m + d) (by omega) (by omega) c size lb kd p du ly ex shp (Or.inr ⟨content, hget⟩)
          unfold State.keeps at hkeep
          cases hdR : (((State.empty dom dR).after (run.take (m + d)))).durRegion with
          | none =>
            rw [hdR] at hkeep
            cases hkeep
          | some bn =>
            obtain ⟨bd, nd⟩ := bn
            rw [hdR, h1] at hkeep
            rw [Bool.and_eq_true, Bool.and_eq_true] at hkeep
            obtain ⟨⟨_, _⟩, hkf⟩ := hkeep
            unfold Cell.keepsFor at hkf
            rw [Bool.and_eq_true] at hkf
            have hkf1 := hkf.1
            rw [Bool.and_eq_true] at hkf1
            rw [Bool.and_eq_true] at hkf1
            have hflows : decide (Flows c1.label lb) = true := hkf1.1.1
            have howner : decide (c1.owner =
                (((State.empty dom dR).after (run.take (m + d)))).dom c) = true := hkf1.1.2
            rw [decide_eq_true_eq] at hflows howner
            rw [if_pos rfl]
            refine ⟨_, rfl, howner.symm.trans ho, ?_, hcover⟩
            show Flows cell.label lb
            unfold Flows at hl hflows ⊢
            rw [← hl, Nat.and_assoc, hflows]
        · rw [if_neg hb, h1]
          exact ⟨c1, rfl, ho, hl, hcov⟩
      | free c via dur shp =>
        rw [apply_free_cells]
        split
        · next hb =>
          rw [← hb, h1]
          exact ⟨_, rfl, ho, hl, hcov⟩
        · exact ⟨c1, h1, ho, hl, hcov⟩
      | quarantine c via =>
        rw [apply_quarantine_cells]
        split
        · next hb =>
          rw [← hb, h1]
          exact ⟨_, rfl, ho, hl, hcov⟩
        · exact ⟨c1, h1, ho, hl, hcov⟩
      | revoke c via =>
        rw [apply_revoke_cells]
        split
        · next hb =>
          rw [← hb, h1]
          exact ⟨_, rfl, ho, hl, hcov⟩
        · exact ⟨c1, h1, ho, hl, hcov⟩
      | crash =>
        rw [apply_crash_cells, h1]
        exact ⟨_, rfl, ho, hl, hcov⟩
      | crashWarm =>
        rw [apply_crashWarm_cells, h1]
        exact ⟨_, rfl, ho, hl, hcov⟩
      | restore snap =>
        have hr : run[m + d] = .restore snap :=
          Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)
        exact absurd (hr ▸ List.getElem_mem hk) (hres snap)
      | _ => cases ht


end Gabbro.Core.AB
