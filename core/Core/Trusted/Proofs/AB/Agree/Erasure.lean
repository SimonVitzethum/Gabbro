module

public import Core.Trusted.Proofs.AB.Agree.Crypto
public import Core.Trusted.Proofs.Ref.RaceSteps
public import Core.Trusted.Proofs.AB.ErasureLabels
public import Core.Trusted.Proofs.AB.ErasureFree.Labels
public import Core.Trusted.Proofs.AB.ErasureFree.Cells
public import Core.Trusted.Proofs.AB.ErasureFree.Freed

/-
  A and B agree on erasure. A write of secret data by a context of a domain is recorded by A until a step
  zeroes the written word (an erasure of a cell covering it, a creation covering it that does not keep its
  contents, or a fault writing zero to it); A lets no context leave the domain while such a record remains. So
  between the write and the switch a step zeroing the word comes in between; A orders an erasure after the write
  (an erasure does not overtake an earlier write of a word it covers in the same start; across a crash every
  step is ordered) and before the switch. A word a context of the program wrote into a secret cell of the
  domain is recorded until a creation or an erasure covering it, a fault zeroing it or a crash outside the
  durable region; A lets no context leave the domain while the cell is still the newest at its base and such a
  record remains. Of a freed cell A counts only the durable region: elsewhere a free found the words erased or a
  crash lost them (`freed_erased`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}


/-- When a context of the reading of a run of A leaves a domain, every word a context of the program wrote into
    a secret cell of the domain that is still the newest at its base has been overwritten since, or a crash came
    since and the word lies outside the durable region. -/
theorem agree_erasure_cells {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ∀ i c d' shp, (readX dom dR ua run).event i = some (.switchDomain c d' shp) → ∀ d, (readX dom dR ua run).DomainAt c i d →
    ∀ w h e a dur, (readX dom dR ua run).event w = some (.access h e a dur) → e.kind.writes = true →
      decl.outside e.ctx = false → w < i → ¬ (readX dom dR ua run).StaysInDomain c d h.base i →
        ¬ (readX dom dR ua run).LeftDurable d h.base i →
      (∃ n size label kind purpose, (readX dom dR ua run).Created n h.base size h.gen d label kind purpose ∧ 0 < label) →
      (∀ u c' size' gen' o' l' k' p' d'' ly' shp, w < u → u < i →
        ((readX dom dR ua run).event u = some (.alloc c' h.base size' gen' o' l' k' p' d'' ly' shp) ∨
          ∃ content, (readX dom dR ua run).event u =
            some (.allocFresh c' h.base size' gen' o' l' k' p' d'' ly' shp content)) →
          e.loc < h.base + size' → (readX dom dR ua run).KeepsAt u) →
      (∃ u c' size' gen' o' l' k' p' d'' ly' shp, u < i ∧
        ((readX dom dR ua run).event u = some (.alloc c' h.base size' gen' o' l' k' p' d'' ly' shp) ∨
          ∃ content, (readX dom dR ua run).event u =
            some (.allocFresh c' h.base size' gen' o' l' k' p' d'' ly' shp content)) ∧
          e.loc < h.base + size' ∧ o' = d ∧ 0 < l' ∧
        ∀ u' c'' size'' gen'' o'' l'' k'' p'' d''' ly'' shp, u < u' → u' < i →
          (readX dom dR ua run).event u' ≠ some (.alloc c'' h.base size'' gen'' o'' l'' k'' p'' d''' ly'' shp) ∧
          ∀ content, (readX dom dR ua run).event u' ≠
            some (.allocFresh c'' h.base size'' gen'' o'' l'' k'' p'' d''' ly'' shp content)) →
      (∃ z, ((readX dom dR ua run).Zeroes z e.loc ∨ (readX dom dR ua run).FreshAt z e.loc ∨
        ∃ v, (readX dom dR ua run).Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i) ∨
      ((∃ k, ((readX dom dR ua run).event k = some .crash ∨ (readX dom dR ua run).event k = some .crashWarm) ∧ w < k ∧ k < i) ∧
        ∀ b n, (readX dom dR ua run).durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n)) := by
  intro i c d' shp he d hdi w h e a dur hew hwr hout hwi hnst hnld ⟨n, size, label, kind, purpose, hcr, hlab⟩ hnoalloc hnewest
  obtain ⟨u', c', size', gen', o', l', k', p', d'', ly', shp', hu'i, heu', hcov', hown', hlab', hnonew⟩ := hnewest
  have hri := run_switch_of he
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  have hdc := switch_dom hR he hdi
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  obtain ⟨hwl, hs⟩ := reading_at (hew : (readRun (State.empty dom dR) [] run)[w]? = _)
  have hgetw : run[w]? = some run[w] := List.getElem?_eq_getElem hwl
  have hfw := allSteps_at (hR.guar.faithful hR.coh) hwl
  have hmsw := allSteps_at hR.guar.memorySafe hwl
  revert hs hgetw hfw hmsw
  generalize run[w] = st
  intro hs hgetw hfw hmsw
  cases st with
  | access cw v E a' du' =>
    injection hs with hh heE _ _
    subst hh heE
    have hctxw : E.ctx = cw := hfw.1
    obtain ⟨⟨_, cu, hcu, hlive, hgu⟩, _, cellw, hcw, hlo, hhi, _⟩ := hmsw
    rw [hcu] at hcw
    cases hcw
    -- the newest creation at the base before the switch covers the word, is the domain's and is secret;
    -- no creation at the base follows it before the switch, so its cell is still the cell at the base then
    have hcellu : ∃ cellu, ((State.empty dom dR).after (run.take (u' + 1))).cells v.loc = some cellu ∧
        cellu.size = size' ∧ cellu.owner = o' ∧ cellu.label = l' ∧ cellu.state = .live ∧
        ∀ b n, dR = some (b, n) → v.loc + size' ≤ b ∨ b + n ≤ v.loc ∨ (v.loc = b ∧ size' = n) := by
      rcases heu' with heu' | ⟨content', heu'⟩
      · obtain ⟨hu'l, hsu'⟩ := reading_at (heu' : (readRun (State.empty dom dR) [] run)[u']? = _)
        have hgetu' : run[u']? = some run[u'] := List.getElem?_eq_getElem hu'l
        revert hsu' hgetu'
        generalize run[u'] = stu
        intro hsu' hgetu'
        cases stu with
        | alloc cₐ bₐ szₐ lb kdₐ pp duₐ lay exₐ shpₐ =>
          simp only [readStep] at hsu'
          injection hsu' with hcc hbb hss _ hoo hll _ _ _ _ _
          subst hcc hbb hss hll
          have hstepu : run[u'] = .alloc c' (toHandle v).base size' l' kdₐ pp duₐ lay exₐ shpₐ :=
            Option.some.inj ((List.getElem?_eq_getElem hu'l).symm.trans hgetu')
          have hmu := allSteps_at hR.guar.memorySafe hu'l
          rw [hstepu] at hmu
          rw [after_succ _ run hu'l, hstepu, apply_alloc_cells]
          exact ⟨_, if_pos rfl, rfl, hoo.symm, rfl, rfl, fun b n hd => hmu.2.2.2.2.2.2 b n
            ((empty_after_durRegion _ _ _ (fun snap hmem => hres snap (List.mem_of_mem_take hmem))).trans hd)⟩
        | _ =>
          simp only [readStep] at hsu'
          cases hsu'
      · obtain ⟨hu'l, hsu'⟩ := reading_at (heu' : (readRun (State.empty dom dR) [] run)[u']? = _)
        have hgetu' : run[u']? = some run[u'] := List.getElem?_eq_getElem hu'l
        revert hsu' hgetu'
        generalize run[u'] = stu
        intro hsu' hgetu'
        cases stu with
        | allocFresh cₐ bₐ szₐ lb kdₐ pp duₐ lay exₐ shpₐ contentₐ =>
          simp only [readStep] at hsu'
          injection hsu' with hcc hbb hss _ hoo hll _ _ _ _ _ hccv
          subst hcc hbb hss hll hccv
          have hstepu : run[u'] = .allocFresh c' (toHandle v).base size' l' kdₐ pp duₐ lay exₐ shpₐ content' :=
            Option.some.inj ((List.getElem?_eq_getElem hu'l).symm.trans hgetu')
          have hmu := allSteps_at hR.guar.memorySafe hu'l
          rw [hstepu] at hmu
          rw [after_succ _ run hu'l, hstepu, apply_allocFresh_cells]
          exact ⟨_, if_pos rfl, rfl, hoo.symm, rfl, rfl, fun b n hd => hmu.2.2.2.2.2.2 b n
            ((empty_after_durRegion _ _ _ (fun snap hmem => hres snap (List.mem_of_mem_take hmem))).trans hd)⟩
        | _ =>
          simp only [readStep] at hsu'
          cases hsu'
    obtain ⟨cellu, hcellu, hszu, hownu, hlabu, hliveu, hdru⟩ := hcellu
    obtain ⟨cell'', hc'', ho'', hl'', hcov''⟩ := cell_fields_keeps (dom := dom) (dR := dR) (m := u' + 1)
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hlo (by rw [hszu]; exact hcov') (i - (u' + 1)) (by omega) hcellu
      (fun k h1 h2 c0 size0 lb0 kd0 p0 du0 ly0 ex0 shp0 hk =>
        match hk with
        | Or.inl hk => ((hnonew k c0 size0 _ _ lb0 _ p0 du0 ly0 _ (by omega) (by omega)).1
            (ev_of_run (dom := dom) (dR := dR) hk)).elim
        | Or.inr ⟨content0, hk⟩ => ((hnonew k c0 size0 _ _ lb0 _ p0 du0 ly0 _ (by omega) (by omega)).2
            content0 (ev_of_run (dom := dom) (dR := dR) hk)).elim)
    rw [show u' + 1 + (i - (u' + 1)) = i by omega] at hc''
    -- A records the write
    have hrec : (cw, E.loc) ∈ ((State.empty dom dR).after (run.take (w + 1))).written := by
      rw [after_succ _ run hwl]
      rw [List.getElem?_eq_getElem hwl] at hgetw
      rw [Option.some.inj hgetw]
      show _ ∈ (if E.kind.writes then _ else _)
      rw [show E.kind.writes = true from hwr]
      exact List.mem_cons_self ..
    -- the cell is live after the write and after its creation, whichever is later
    have hlabu0 : 0 < cellu.label := by rw [hlabu]; exact hlab'
    have hnoc : ∀ k, u' + 1 ≤ k → k < i → ∀ c0 size0 lb0 kd0 p0 du0 ly0 ex0 shp0,
        ¬ (run[k]? = some (.alloc c0 v.loc size0 lb0 kd0 p0 du0 ly0 ex0 shp0) ∨
          ∃ content, run[k]? = some (.allocFresh c0 v.loc size0 lb0 kd0 p0 du0 ly0 ex0 shp0 content)) := by
      rintro k h1 h2 c0 size0 lb0 kd0 p0 du0 ly0 ex0 shp0 (hk | ⟨content0, hk⟩)
      · exact (hnonew k c0 size0 _ _ lb0 _ p0 du0 ly0 _ (by omega) h2).1 (ev_of_run (dom := dom) (dR := dR) hk)
      · exact (hnonew k c0 size0 _ _ lb0 _ p0 du0 ly0 _ (by omega) h2).2 content0
          (ev_of_run (dom := dom) (dR := dR) hk)
    have hm : ∃ m cell0, w + 1 ≤ m ∧ u' + 1 ≤ m ∧ m ≤ i ∧
        ((State.empty dom dR).after (run.take m)).cells v.loc = some cell0 ∧ cell0.state ≠ .freed ∧
        E.loc < v.loc + cell0.size ∧ 0 < cell0.label := by
      by_cases hle : u' + 1 ≤ w + 1
      · have hcw1 : ((State.empty dom dR).after (run.take (w + 1))).cells v.loc = some cu := by
          rw [after_succ _ run hwl]
          rw [List.getElem?_eq_getElem hwl] at hgetw
          rw [Option.some.inj hgetw, apply_cells_other _ _ rfl]
          exact hcu
        obtain ⟨c1, hc1, -, hf1, hcov1⟩ := cell_fields_keeps (dom := dom) (dR := dR) (m := u' + 1) hres hlo
          (by rw [hszu]; exact hcov') (w - u') (by omega) hcellu
          (fun k h1 h2 c0 size0 lb0 kd0 p0 du0 ly0 ex0 shp0 hk =>
            (hnoc k h1 (by omega) c0 size0 lb0 kd0 p0 du0 ly0 ex0 shp0 hk).elim)
        rw [show u' + 1 + (w - u') = w + 1 by omega] at hc1
        refine ⟨w + 1, c1, Nat.le_refl _, hle, hwi, hc1, ?_, hcov1, Nat.pos_of_ne_zero fun hz => ?_⟩
        · rw [Option.some.inj (hc1.symm.trans hcw1), hlive]
          exact fun h => by cases h
        · rw [hz] at hf1
          unfold Flows at hf1
          simp only [Nat.and_zero] at hf1
          exact absurd hf1 (Nat.ne_of_lt hlabu0)
      · refine ⟨u' + 1, cellu, by omega, Nat.le_refl _, hu'i, hcellu, ?_, by rw [hszu]; exact hcov', hlabu0⟩
        rw [hliveu]
        exact fun h => by cases h
    -- the record goes by the switch: A lets no context leave the domain while it remains in a cell not freed or
    -- durable, and a freed cell outside the durable region went by a crash or erased
    have hgoneOr : (∃ k, (run[k]? = some .crash ∨ run[k]? = some .crashWarm) ∧ w < k ∧ k < i ∧
          ∀ b n, dR = some (b, n) → ¬ (b ≤ E.loc ∧ E.loc < b + n)) ∨
        ∃ i', w < i' ∧ i' ≤ i ∧ (cw, E.loc) ∉ ((State.empty dom dR).after (run.take i')).written := by
      by_cases hin : (cw, E.loc) ∈ ((State.empty dom dR).after (run.take i)).written
      swap
      · exact Or.inr ⟨i, hwi, Nat.le_refl _, hin⟩
      have her := allSteps_at hR.guar.erasure hil
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri] at her
      have hpos : 0 < cell''.label := by
        by_contra hz
        have hz0 : cell''.label = 0 := Nat.eq_zero_of_not_pos hz
        rw [hz0] at hl''
        unfold Flows at hl''
        simp only [Nat.and_zero] at hl''
        rw [hlabu] at hl''
        omega
      by_cases hfd : cell''.state = .freed → ((State.empty dom dR).after (run.take i)).inDurable v.loc = true
      · have := her.1 v.loc cell'' hc'' (by rw [ho'', hownu, hown', hdc]) hpos hfd
          (fun hs => hnst (hdc ▸ stays_read hres (Nat.le_of_lt hil) hs))
          (fun hs => hnld (hdc ▸ leftDurable_read hR (Nat.le_of_lt hil) hs)) cw E.loc hin hlo hcov''
        rw [← hctxw] at this
        rw [this] at hout
        cases hout
      · rw [Classical.not_imp] at hfd
        obtain ⟨hfr, hnd⟩ := hfd
        obtain ⟨m, cell0, hm1, hm2, hm3, hcm, hlm, hcovm, hlabm⟩ := hm
        obtain ⟨k, hk1, hk2, hk⟩ := freed_erased (cw := cw) hR (Nat.le_of_lt hil) hm3 hcm hlm hlo hcovm hlabm
          (by rw [← hctxw]; exact hout) (fun k h1 h2 => hnoc k (by omega) h2) ⟨cell'', hc'', hfr⟩
        rcases hk with hk | hk
        · refine Or.inl ⟨k, hk, by omega, hk2, fun b n hd hin => hnd ?_⟩
          have hdr : ((State.empty dom dR).after (run.take i)).durRegion = some (b, n) :=
            (empty_after_durRegion _ _ _ (fun snap hmem => hres snap (List.mem_of_mem_take hmem))).trans hd
          unfold State.inDurable
          rw [hdr]
          refine decide_eq_true ?_
          have hlo' : v.loc ≤ E.loc := hlo
          have hcovE : E.loc < v.loc + size' := hcov'
          rcases hdru b n hd with h | h | h
          · exact absurd (Nat.lt_of_lt_of_le hcovE (Nat.le_trans h hin.1)) (Nat.lt_irrefl _)
          · exact absurd (Nat.lt_of_lt_of_le hin.2 (Nat.le_trans h hlo')) (Nat.lt_irrefl _)
          · exact ⟨Nat.le_of_eq h.1.symm, Nat.lt_of_le_of_lt hlo' hin.2⟩
        · exact Or.inr ⟨k, by omega, Nat.le_of_lt hk2, hk⟩
    rcases hgoneOr with ⟨k, hk, hk1, hk2, hnd⟩ | ⟨i', hwi', hi'i, hgone⟩
    · refine Or.inr ⟨⟨k, ?_, hk1, hk2⟩, hnd⟩
      exact hk.imp (crash_reading (dR := dR) (dom := dom)).mp (crashWarm_reading (dR := dR) (dom := dom)).mp
    obtain ⟨k, hk1, hk2, hkin, hkout⟩ := lost_between (P := fun s => (cw, E.loc) ∈ s.written) (init := State.empty dom dR)
      (run := run) (m := w + 1) (i' - (w + 1)) hrec (by rw [show w + 1 + (i' - (w + 1)) = i' by omega]; exact hgone)
    have hkl : k < run.length := by omega
    have hgk : run[k]? = some run[k] := List.getElem?_eq_getElem hkl
    rw [after_succ _ run hkl] at hkout
    revert hgk hkout
    generalize run[k] = st
    intro hkout hgk
    rcases apply_written_keep _ st (fun snap hsnap => (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) snap (hsnap ▸ List.mem_of_getElem? hgk)) hkin with h' | ⟨c0, b, sz, lb, kd, p, du, ly, ex, shp, hst, hkeep, hb1, hb2⟩ |
        ⟨cz, e', hst, hz1, hz2⟩ | hst | ⟨hst, hnd⟩
    · exact absurd h' hkout
    · subst hst
      have hnk : ¬ (readX dom dR ua run).KeepsAt k := by
        intro hK
        rw [(keepsAt_run hR hgk).mp hK] at hkeep
        cases hkeep
      exact Or.inl ⟨k, Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, ev_of_run (dom := dom) (dR := dR) hgk, hb1, hb2, hnk⟩),
        by omega, by omega⟩
    · subst hst
      exact Or.inl ⟨k, Or.inl (Or.inr ⟨cz, toHandle e', ev_of_run (dom := dom) (dR := dR) hgk,
        covers_of_erase hR hgk hz1 hz2⟩), by omega, by omega⟩
    · subst hst
      exact Or.inl ⟨k, Or.inr (Or.inr ⟨0, ev_of_run (dom := dom) (dR := dR) hgk, rfl⟩), by omega, by omega⟩
    · rcases hst with hst | hst
      · subst hst
        refine Or.inr ⟨⟨k, Or.inl ((crash_reading (dR := dR) (dom := dom)).mp hgk), by omega, by omega⟩, fun b n hd hin => ?_⟩
        have hdr : ((State.empty dom dR).after (run.take k)).durRegion = some (b, n) :=
          (empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))).trans hd
        have hin' : ((State.empty dom dR).after (run.take k)).inDurable E.loc = true := by
          unfold State.inDurable
          rw [hdr]
          exact decide_eq_true hin
        rw [hin'] at hnd
        cases hnd
      · subst hst
        refine Or.inr ⟨⟨k, Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp hgk), by omega, by omega⟩, fun b n hd hin => ?_⟩
        have hdr : ((State.empty dom dR).after (run.take k)).durRegion = some (b, n) :=
          (empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))).trans hd
        have hin' : ((State.empty dom dR).after (run.take k)).inDurable E.loc = true := by
          unfold State.inDurable
          rw [hdr]
          exact decide_eq_true hin
        rw [hin'] at hnd
        cases hnd
  | _ => cases hs

/-- When a context of the reading of a run of A leaves a domain, and when the reading ends a cell,
    its secrets are erased as B demands. -/
theorem agree_erasure {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Erasure (readX dom dR ua run) decl.outside :=
  ⟨agree_erasure_labels hR, agree_erasure_cells hR, agree_erasure_labels_free hR,
    agree_erasure_cells_free hR⟩

end Gabbro.Core.AB
