module

public import Core.Trusted.Proofs.AB.ErasureFree.Stays
public import Core.Trusted.Proofs.Ref.RaceSteps
public import Core.Trusted.Proofs.AB.ErasureFree.Answers
public import Mathlib.Data.Nat.Find

/-
  A and B agree on erasure. A write of secret data by a context of a domain is recorded by A until a step
  zeroes the written word (an erasure of a cell covering it, a creation covering it that does not keep its
  contents, or a fault writing zero to it); A lets no context leave the domain while such a record remains. So
  between the write and the switch a step zeroing the word comes in between; A orders an erasure after the write
  (an erasure does not overtake an earlier write of a word it covers in the same start; across a crash every
  step is ordered) and before the switch. A word a context of the program wrote into a secret cell of the
  domain is recorded until a creation or an erasure covering it, a fault zeroing it or a crash outside the
  durable region; A lets no context leave the domain while the cell is still the newest at its base and such a
  record remains.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Classical

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem run_switch_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {d : Nat}
    (he : (readX dom dR ua run).event k = some (.switchDomain c d shp)) : run[k]? = some (.switchDomain c d shp) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st <;> cases hs
  rfl

/-- The domain B finds for the context of a program step is A's. -/
theorem dom_agree {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {e : Ev} {c : Ctx} {d : Nat} (he : (readX dom dR ua run).event k = some e) (hctx : e.ctx = c)
    (hhw : e.ofHw = false) (hst : ((State.empty dom dR).after (run.take k)).started c = true) (hd : (readX dom dR ua run).DomainAt c k d) :
    ((State.empty dom dR).after (run.take k)).dom c = d :=
  domainAt_unique hR.wf (agree_spawnsConfined hR.guar.confinement hR.guar.outsideCleared (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic))
    (domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh)
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) he hctx hhw hst) hd

/-- An erasure of A covering a word is one of B whose handle covers it. -/
theorem covers_of_erase {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {cz : Ctx} {e' : Cap} {l : Nat} (hrz : run[k]? = some (.erase cz e')) (hzl : e'.loc ≤ l)
    (hzh : l < e'.loc + (((State.empty dom dR).after (run.take k)).cells e'.loc).elim 1 Cell.size) :
    (readX dom dR ua run).Covers (toHandle e') l := by
  have hzl' : k < run.length := (List.getElem?_eq_some_iff.mp hrz).1
  have hmsz := allSteps_at hR.guar.memorySafe hzl'
  rw [List.getElem?_eq_getElem hzl'] at hrz
  rw [Option.some.inj hrz] at hmsz
  obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hmsz
  obtain ⟨n, cn, du, shp', _, hen⟩ := cells_created_kind dom run
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) k (Nat.le_of_lt hzl') e'.loc cell hcell
  have hsz : (((State.empty dom dR).after (run.take k)).cells e'.loc).elim 1 Cell.size = cell.size := by
    rw [hcell]
    rfl
  rw [hsz] at hzh
  rcases hen with hen | ⟨cv', hen⟩
  · refine ⟨n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
      Or.inl ⟨cn, du, cell.layout, shp', ?_⟩, hzl, hzh⟩
    show (readRun (State.empty dom dR) [] run)[n]? = _
    rw [hen]
    show some (Ev.alloc cn e'.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
        cell.layout shp') =
      some (Ev.alloc cn e'.loc cell.size e'.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
        cell.layout shp')
    rw [hgen]
  · refine ⟨n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
      Or.inr ⟨cn, du, cell.layout, shp', cv', ?_⟩, hzl, hzh⟩
    show (readRun (State.empty dom dR) [] run)[n]? = _
    rw [hen]
    show some (Ev.allocFresh cn e'.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
        cell.layout shp' cv') =
      some (Ev.allocFresh cn e'.loc cell.size e'.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
        cell.layout shp' cv')
    rw [hgen]

/-- The switch of the reading is a step of a started context, in the domain B finds for it. -/
theorem switch_dom {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {d' d : Nat} (he : (readX dom dR ua run).event i = some (.switchDomain c d' shp))
    (hdi : (readX dom dR ua run).DomainAt c i d) : ((State.empty dom dR).after (run.take i)).dom c = d := by
  have hri := run_switch_of he
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  have hsti : ((State.empty dom dR).after (run.take i)).started c = true := by
    have ho := allSteps_at hR.origin hil
    rw [List.getElem?_eq_getElem hil] at hri
    rw [Option.some.inj hri] at ho
    rcases ho with ⟨c0, hs, _, _, hc, _⟩ | ho | ⟨hT, _⟩
    · have : c = c0 := hc
      rw [this]
      exact hs
    · exact (ho : False).elim
    · cases hT
  exact dom_agree hR he rfl rfl hsti hdi

/-- B reads an allocation of A as the durable cell created again exactly when A keeps its contents. -/
theorem keepsAt_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (hr : run[u]? = some (.alloc c base size lb kd p du ly ex shp)) :
    (readX dom dR ua run).KeepsAt u ↔ ((State.empty dom dR).after (run.take u)).keeps c base size lb kd ex = true := by
  have hu : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  have hru : run[u] = .alloc c base size lb kd p du ly ex shp := by
    rw [List.getElem?_eq_getElem hu] at hr
    exact Option.some.inj hr
  have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hu)
  have hlen1 := readRun_take_length (State.empty dom dR) run (Nat.succ_le_of_lt hu)
  have hpre : ∀ i, i < (readRun (State.empty dom dR) [] (run.take (u + 1))).length →
      (readRun (State.empty dom dR) [] run)[i]? = (readRun (State.empty dom dR) [] (run.take (u + 1)))[i]? :=
    fun i hi => reading_get_prefix _ run (by rw [hlen1] at hi; exact hi) (Nat.succ_le_of_lt hu)
  have hk := keepsAt_iff (ua := ua) (dom := dom) (dR := dR) hpre (u := u) (by rw [hlen1]; omega)
  rw [hk, take_succ_get hu, readRun_snoc, hru]
  have hv := (vis_run dom run hR.guar.memorySafe (hR.guar.faithful hR.coh) (not_mem_restore_of_cryptoHygienic
      hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) u (Nat.le_of_lt hu)).1
  have hd : ((State.empty dom dR).after (run.take u)).durRegion = dR := empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))
  have := keepsIn_alloc hv.labels c base size lb kd p du ly ex shp
  rw [hd, hlen] at this
  rw [this]



/-- When a context of the reading of a run of A leaves a domain, every secret its domain wrote before has
    been erased between the write and the switch. -/
theorem agree_erasure_labels {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ∀ i c d' shp, (readX dom dR ua run).event i = some (.switchDomain c d' shp) → ∀ d, (readX dom dR ua run).DomainAt c i d →
    ∀ w h e a dur, (readX dom dR ua run).event w = some (.access h e a dur) → e.kind.writes = true → 0 < e.label →
      (readX dom dR ua run).AnswersFor e.ctx w h.base d i → w < i →
      ¬ (readX dom dR ua run).StaysInDomain c d h.base i →
      ¬ (readX dom dR ua run).LeftDurable d h.base i →
        (∃ z, ((∃ c' h, (readX dom dR ua run).event z = some (.erase c' h) ∧ (readX dom dR ua run).Covers h e.loc ∧
              (Hb (readX dom dR ua run) z i ∨ z < i ∧ (readX dom dR ua run).RunsIn c' d i)) ∧
            (Hb (readX dom dR ua run) w z ∨ ((readX dom dR ua run).TakenOver e.ctx z ∧ w < z))) ∨
          (((∃ c base size gen owner label kind purpose d ly shp,
            (readX dom dR ua run).event z =
              some (.alloc c base size gen owner label kind purpose d ly shp) ∧
              base ≤ e.loc ∧ e.loc < base + size ∧
              ¬ (readX dom dR ua run).KeepsAt z) ∨
            (readX dom dR ua run).FreshAt z e.loc ∨
            ∃ v, (readX dom dR ua run).Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i)) ∨
        ((readX dom dR ua run).CrashBetween w i ∧
          ∀ b n, (readX dom dR ua run).durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n)) := by
  intro i c d' _shp he d hdi w h e a dur hew hwr hlab hdw hwi hnst hnld
  have hri := run_switch_of he
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  have hdc := switch_dom hR he hdi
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
    -- a write of secret data is a step of the program, of a started context
    have hstw : ((State.empty dom dR).after (run.take w)).started cw = true := by
      rcases how with ⟨c0, hs0, _, _, hc, _⟩ | ho | ⟨hT, _⟩
      · have : cw = c0 := hc
        rw [this]
        exact hs0
      · obtain ⟨_, _, _, _, _, _, _, hl0, _⟩ := ho
        exact absurd hl0 (Nat.ne_of_gt hlab)
      · cases hT
    have hwho : ∀ d', Answers (State.empty dom dR) run (w + 1) i (((State.empty dom dR).after (run.take w)).dom cw) v.loc
        d' → d' = d := by
      refine answers_read (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hil)
        (hdw.imp (fun h => ⟨dom_agree hR hew hctxw rfl hstw (by rw [← hctxw]; exact h.1), h.2⟩) id)
    -- A records the write
    have hrec : (((State.empty dom dR).after (run.take w)).dom cw, E.loc, v.loc, v.gen) ∈ ((State.empty dom dR).after (run.take (w + 1))).secretWrites := by
      rw [after_succ _ run hwl]
      rw [List.getElem?_eq_getElem hwl] at hgetw
      rw [Option.some.inj hgetw]
      show _ ∈ (if E.kind.writes && decide (0 < E.label) then _ else _)
      have hwr' : E.kind.writes = true := hwr
      have hlab' : 0 < E.label := hlab
      rw [hwr', decide_eq_true hlab']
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
    -- the record is gone at the switch, so a step zeroing the word comes in between
    have hgone : ∀ d', Answers (State.empty dom dR) run (w + 1) i (((State.empty dom dR).after (run.take w)).dom cw)
        v.loc d' → (d', E.loc, v.loc, v.gen) ∉ ((State.empty dom dR).after (run.take i)).secretWrites := by
      intro d' ha hin
      obtain rfl := hwho d' ha
      have her := allSteps_at hR.guar.erasure hil
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri] at her
      rcases her.2 _ hin hdc.symm with hs | hs
      · exact hnst (hdc ▸ stays_read (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hil) hs)
      · exact hnld (hdc ▸ leftDurable_read hR (Nat.le_of_lt hil) hs)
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
      obtain ⟨d1, h1, h2⟩ := secret_follows (init := State.empty dom dR) (m := w + 1) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (w + 1)) (by omega) hrec
        (fun k h1 h2 cz e' hk hl hg => hne ⟨k, by omega, by omega, Or.inl ⟨cz, e', hk, hl, hg⟩⟩)
        (fun k h1 h2 c b sz lb kd p du ly ex shp hk hkeep hb1 hb2 =>
          hne ⟨k, by omega, by omega, Or.inr (Or.inl ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, hk, hkeep, hb1, hb2⟩)⟩)
        (fun k h1 h2 l hk hl => hne ⟨k, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨l, hk, hl⟩))⟩)
        (fun k h1 h2 hk hnd => hcr ⟨k, by omega, by omega, hk, hnd⟩)
      rw [show w + 1 + (i - (w + 1)) = i by omega] at h1 h2
      exact hgone d1 h2 h1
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
      have hrecZ : ∃ d1, (d1, E.loc, v.loc, v.gen) ∈ ((State.empty dom dR).after (run.take z)).secretWrites ∧
          Answers (State.empty dom dR) run (w + 1) z (((State.empty dom dR).after (run.take w)).dom cw) v.loc d1 := by
        have hst := secret_follows (init := State.empty dom dR) (m := w + 1) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (z - (w + 1)) (by omega) hrec
          (fun k hk1 hk2 cz' e' hk hl hg => hzmin k (by omega) (by omega) (Or.inl ⟨cz', e', hk, hl, hg⟩))
          (fun k hk1 hk2 c' b' sz' lb' kd' p' du' ly' ex' shp' hk hkeep hb1' hb2' =>
            hzmin k (by omega) (by omega)
              (Or.inr (Or.inl ⟨c', b', sz', lb', kd', p', du', ly', ex', shp', hk, hkeep, hb1', hb2'⟩)))
          (fun k hk1 hk2 l hk hl => hzmin k (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨l, hk, hl⟩))))
          (fun k hk1 hk2 hkcr hknd => hcr ⟨k, by omega, by omega, hkcr, hknd⟩)
        rwa [show w + 1 + (z - (w + 1)) = z by omega] at hst
      have hzi2 : Hb (readX dom dR ua run) z i ∨ z < i ∧ (readX dom dR ua run).RunsIn cz d i := by
        obtain ⟨d1, hz1, hz2⟩ := hrecZ
        by_cases hcrash : ∃ k, z < k ∧ k < i ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm)
        · obtain ⟨k, hk1, hk2, hkcr⟩ := hcrash
          exact Or.inl (stepHb_read hR (StepHb.trans
            (StepHb.sync ⟨hk1, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, hgetz⟩, hkcr⟩)))⟩)
            (StepHb.sync ⟨hk2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hkcr, ⟨_, hri⟩⟩))))⟩)))
        · have hzc : ¬ (run[z]? = some .crash ∨ run[z]? = some .crashWarm) := by
            rw [hrz]
            rintro (h | h) <;> cases h
          obtain rfl := hwho d1 (hz2.mono (Nat.le_of_lt hzi) fun k h1 h2 h3 => (Nat.eq_or_lt_of_le h1).elim
            (fun h => hzc (h ▸ h3)) fun h => hcrash ⟨k, h, h2, h3⟩)
          exact (hR.guar.raceFree.2.2.1 i c d' z cz e' _shp hri hrz hzi
            ⟨E.loc, v.loc, v.gen, by rw [hdc]; exact hz1, hzl, hzh⟩).imp (stepHb_read hR) fun h =>
              ⟨hzi, hdc ▸ runs_read (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hil) h⟩
      exact Or.inl ⟨z, Or.inl ⟨⟨cz, toHandle e', ev_of_run (dom := dom) (dR := dR) hrz,
        covers_of_erase hR hrz hzl hzh, hzi2⟩, hzw.imp id (fun h => ⟨hctxw.symm ▸ h.1, h.2⟩)⟩⟩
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
