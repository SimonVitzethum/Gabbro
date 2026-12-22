module

public import Core.Trusted.Proofs.AB.Agree.Crypto
public import Core.Trusted.Proofs.Ref.RaceSteps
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

variable {dR : Option (Nat × Nat)}

/-- A step keeps a record of a secret write unless it erases a cell covering the written word, creates
    a cell covering the word without keeping its contents, faults zero to the word, or it is a crash and
    the word lies outside the durable region. -/
theorem apply_secret_keep (s : State) (r : Step) {x : Domain × Loc × Loc × Nat} (h : x ∈ s.secretWrites) :
    x ∈ (Step.apply s r).secretWrites ∨
      (∃ cz e, r = .erase cz e ∧ e.loc ≤ x.2.1 ∧ x.2.1 < e.loc + (s.cells e.loc).elim 1 Cell.size) ∨
      (∃ c b sz lb kd p du ly ex shp, r = .alloc c b sz lb kd p du ly ex shp ∧
        s.keeps c b sz lb kd ex = false ∧ b ≤ x.2.1 ∧ x.2.1 < b + sz) ∨
      (∃ l, r = .fault l 0 ∧ l = x.2.1) ∨
      ((r = .crash ∨ r = .crashWarm) ∧ s.inDurable x.2.1 = false) ∨
      (∃ snap, r = .restore snap) := by
  cases r with
  | access c via ev a dur =>
    left
    show x ∈ (if _ then _ else s.secretWrites)
    split
    · exact List.mem_cons_of_mem _ h
    · exact h
  | erase cz e =>
    by_cases hm : e.loc ≤ x.2.1 ∧ x.2.1 < e.loc + (s.cells e.loc).elim 1 Cell.size
    · exact Or.inr (Or.inl ⟨cz, e, rfl, hm.1, hm.2⟩)
    · left
      refine List.mem_filter.mpr ⟨h, ?_⟩
      show (!decide (e.loc ≤ x.2.1 ∧ x.2.1 < e.loc + (s.cells e.loc).elim 1 Cell.size)) = true
      rw [decide_eq_false hm]
      rfl
  | alloc c b sz lb kd p du ly ex shp =>
    by_cases hm : b ≤ x.2.1 ∧ x.2.1 < b + sz
    · by_cases hk : s.keeps c b sz lb kd ex = false
      · exact Or.inr (Or.inr (Or.inl ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, rfl, hk, hm.1, hm.2⟩))
      · left
        have hkt : s.keeps c b sz lb kd ex = true := by
          cases hkeeps : s.keeps c b sz lb kd ex with
          | false => exact absurd hkeeps hk
          | true => rfl
        refine List.mem_filter.mpr ⟨h, ?_⟩
        show (s.keeps c b sz lb kd ex || !decide (b ≤ x.2.1 ∧ x.2.1 < b + sz)) = true
        rw [hkt]
        rfl
    · left
      refine List.mem_filter.mpr ⟨h, ?_⟩
      show (s.keeps c b sz lb kd ex || !decide (b ≤ x.2.1 ∧ x.2.1 < b + sz)) = true
      rw [decide_eq_false hm]
      cases s.keeps c b sz lb kd ex <;> rfl
  | fault l v =>
    by_cases hv : v = 0 ∧ l = x.2.1
    · obtain ⟨rfl, hl⟩ := hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl, hl⟩)))
    · left
      by_cases hv0 : v = 0
      · subst hv0
        refine List.mem_filter.mpr ⟨h, ?_⟩
        show (!decide (x.2.1 = l)) = true
        rw [decide_eq_false (fun he => hv ⟨rfl, he.symm⟩)]
        rfl
      · show x ∈ (if v = 0 then _ else s.secretWrites)
        rw [if_neg hv0]
        exact h
  | crash =>
    cases hd : s.inDurable x.2.1 with
    | true => exact Or.inl (List.mem_filter.mpr ⟨h, hd⟩)
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))))
  | crashWarm =>
    cases hd : s.inDurable x.2.1 with
    | true => exact Or.inl (List.mem_filter.mpr ⟨h, hd⟩)
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))))
  | devWrite c via ev =>
    left
    show x ∈ (if decide (0 < ev.label) then _ else s.secretWrites)
    split
    · exact List.mem_cons_of_mem _ h
    · exact h
  | restore snap => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨snap, rfl⟩))))
  | _ => exact Or.inl h

/-- A record of a secret write stays until the word is zeroed or a crash outside the durable region
    intervenes. -/
theorem secret_stays {dom : Ctx → Domain} {run : Run} {x : Domain × Loc × Loc × Nat} {m : Nat}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ d, m + d ≤ run.length → x ∈ ((State.empty dom dR).after (run.take m)).secretWrites →
      (∀ k, m ≤ k → k < m + d → ∀ cz e, run[k]? = some (.erase cz e) → e.loc ≤ x.2.1 →
        x.2.1 < e.loc + (((State.empty dom dR).after (run.take k)).cells e.loc).elim 1 Cell.size → False) →
      (∀ k, m ≤ k → k < m + d → ∀ c b sz lb kd p du ly ex shp, run[k]? = some (.alloc c b sz lb kd p du ly ex shp) →
        ((State.empty dom dR).after (run.take k)).keeps c b sz lb kd ex = false → b ≤ x.2.1 →
        x.2.1 < b + sz → False) →
      (∀ k, m ≤ k → k < m + d → ∀ l, run[k]? = some (.fault l 0) → l = x.2.1 → False) →
      (∀ k, m ≤ k → k < m + d → (run[k]? = some .crash ∨ run[k]? = some .crashWarm) →
        ((State.empty dom dR).after (run.take k)).inDurable x.2.1 = false → False) →
      x ∈ ((State.empty dom dR).after (run.take (m + d))).secretWrites := by
  intro d
  induction d with
  | zero => intro _ h _ _ _ _; exact h
  | succ d ih =>
    intro hd h hno hnoa hnof hnc
    have hk : m + d < run.length := by omega
    rw [show m + (d + 1) = m + d + 1 from rfl, after_succ _ run hk]
    rcases apply_secret_keep _ run[m + d] (ih (by omega) h (fun k h1 h2 => hno k h1 (by omega))
        (fun k h1 h2 => hnoa k h1 (by omega))
        (fun k h1 h2 => hnof k h1 (by omega))
        (fun k h1 h2 => hnc k h1 (by omega))) with
      h' | ⟨cz, e, he, h1, h2⟩ | ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, he, hkeep, h1, h2⟩ |
      ⟨l, he, hl⟩ | ⟨he, hd'⟩ | ⟨snap, he⟩
    · exact h'
    · exact (hno (m + d) (by omega) (by omega) cz e (by rw [List.getElem?_eq_getElem hk, he]) h1 h2).elim
    · exact (hnoa (m + d) (by omega) (by omega) c b sz lb kd p du ly ex shp
        (by rw [List.getElem?_eq_getElem hk, he]) hkeep h1 h2).elim
    · exact (hnof (m + d) (by omega) (by omega) l (by rw [List.getElem?_eq_getElem hk, he]) hl).elim
    · exact (hnc (m + d) (by omega) (by omega) (by
        rw [List.getElem?_eq_getElem hk]
        rcases he with he | he
        · exact Or.inl (congrArg some he)
        · exact Or.inr (congrArg some he)) hd').elim
    · exact (hres snap (he ▸ List.getElem_mem hk)).elim

theorem run_switch_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {d : Nat}
    (he : (readX dom dR run).event k = some (.switchDomain c d shp)) : run[k]? = some (.switchDomain c d shp) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st <;> cases hs
  rfl

/-- The domain B finds for the context of a program step is A's. -/
theorem dom_agree {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {e : Ev} {c : Ctx} {d : Nat} (he : (readX dom dR run).event k = some e) (hctx : e.ctx = c)
    (hhw : e.ofHw = false) (hst : ((State.empty dom dR).after (run.take k)).started c = true) (hd : (readX dom dR run).DomainAt c k d) :
    ((State.empty dom dR).after (run.take k)).dom c = d :=
  domainAt_unique hR.wf (agree_spawnsConfined hR.guar.confinement hR.guar.outsideCleared (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic))
    (domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh)
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) he hctx hhw hst) hd

/-- An erasure of A covering a word is one of B whose handle covers it. -/
theorem covers_of_erase {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {cz : Ctx} {e' : Cap} {l : Nat} (hrz : run[k]? = some (.erase cz e')) (hzl : e'.loc ≤ l)
    (hzh : l < e'.loc + (((State.empty dom dR).after (run.take k)).cells e'.loc).elim 1 Cell.size) :
    (readX dom dR run).Covers (toHandle e') l := by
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
    {i : Nat} {c : Ctx} {d' d : Nat} (he : (readX dom dR run).event i = some (.switchDomain c d' shp))
    (hdi : (readX dom dR run).DomainAt c i d) : ((State.empty dom dR).after (run.take i)).dom c = d := by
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
    (readX dom dR run).KeepsAt u ↔ ((State.empty dom dR).after (run.take u)).keeps c base size lb kd ex = true := by
  have hu : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  have hru : run[u] = .alloc c base size lb kd p du ly ex shp := by
    rw [List.getElem?_eq_getElem hu] at hr
    exact Option.some.inj hr
  have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hu)
  have hlen1 := readRun_take_length (State.empty dom dR) run (Nat.succ_le_of_lt hu)
  have hpre : ∀ i, i < (readRun (State.empty dom dR) [] (run.take (u + 1))).length →
      (readRun (State.empty dom dR) [] run)[i]? = (readRun (State.empty dom dR) [] (run.take (u + 1)))[i]? :=
    fun i hi => reading_get_prefix _ run (by rw [hlen1] at hi; exact hi) (Nat.succ_le_of_lt hu)
  have hk := keepsAt_iff (dom := dom) (dR := dR) hpre (u := u) (by rw [hlen1]; omega)
  rw [hk, take_succ_get hu, readRun_snoc, hru]
  have hv := (vis_run dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) u (Nat.le_of_lt hu)).1
  have hd : ((State.empty dom dR).after (run.take u)).durRegion = dR := empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))
  have := keepsIn_alloc hv.labels c base size lb kd p du ly ex shp
  rw [hd, hlen] at this
  rw [this]



/-- When a context of the reading of a run of A leaves a domain, every secret its domain wrote before has
    been erased between the write and the switch. -/
theorem agree_erasure_labels {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ∀ i c d' shp, (readX dom dR run).event i = some (.switchDomain c d' shp) → ∀ d, (readX dom dR run).DomainAt c i d →
    ∀ w h e a dur, (readX dom dR run).event w = some (.access h e a dur) → e.kind.writes = true → 0 < e.label →
      (readX dom dR run).DomainAt e.ctx w d → w < i →
        (∃ z, ((∃ c h, (readX dom dR run).event z = some (.erase c h) ∧ (readX dom dR run).Covers h e.loc) ∧
            (Hb (readX dom dR run) w z ∨ ((readX dom dR run).TakenOver e.ctx z ∧ w < z)) ∧ Hb (readX dom dR run) z i) ∨
          (((∃ c base size gen owner label kind purpose d ly shp,
            (readX dom dR run).event z =
              some (.alloc c base size gen owner label kind purpose d ly shp) ∧
              base ≤ e.loc ∧ e.loc < base + size ∧
              ¬ (readX dom dR run).KeepsAt z) ∨
            (readX dom dR run).FreshAt z e.loc ∨
            ∃ v, (readX dom dR run).Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i)) ∨
        ((readX dom dR run).CrashBetween w i ∧
          ∀ b n, (readX dom dR run).durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n)) := by
  intro i c d' _shp he d hdi w h e a dur hew hwr hlab hdw hwi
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
    have hdw2 : (readX dom dR run).DomainAt cw w d := by rw [← hctxw]; exact hdw
    have hdw' := dom_agree hR hew hctxw rfl hstw hdw2
    -- A records the write
    have hrec : (d, E.loc, v.loc, v.gen) ∈ ((State.empty dom dR).after (run.take (w + 1))).secretWrites := by
      rw [after_succ _ run hwl]
      rw [List.getElem?_eq_getElem hwl] at hgetw
      rw [Option.some.inj hgetw]
      show _ ∈ (if E.kind.writes && decide (0 < E.label) then _ else _)
      have hwr' : E.kind.writes = true := hwr
      have hlab' : 0 < E.label := hlab
      rw [hwr', decide_eq_true hlab']
      rw [← hdw']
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
    have hgone : (d, E.loc, v.loc, v.gen) ∉ ((State.empty dom dR).after (run.take i)).secretWrites := by
      intro hin
      have her := allSteps_at hR.guar.erasure hil
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri] at her
      exact her.2 _ hin hdc.symm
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
      apply hgone
      have := secret_stays (dR := dR) (dom := dom) (m := w + 1) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (w + 1)) (by omega) hrec
        (fun k h1 h2 cz e' hk hl hg => hne ⟨k, by omega, by omega, Or.inl ⟨cz, e', hk, hl, hg⟩⟩)
        (fun k h1 h2 c b sz lb kd p du ly ex shp hk hkeep hb1 hb2 =>
          hne ⟨k, by omega, by omega, Or.inr (Or.inl ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, hk, hkeep, hb1, hb2⟩)⟩)
        (fun k h1 h2 l hk hl => hne ⟨k, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨l, hk, hl⟩))⟩)
        (fun k h1 h2 hk hnd => hcr ⟨k, by omega, by omega, hk, hnd⟩)
      rwa [show w + 1 + (i - (w + 1)) = i by omega] at this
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
      have hzw : Hb (readX dom dR run) w z ∨ (readX dom dR run).TakenOver cw z ∧ w < z := by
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
      have hrecZ : (d, E.loc, v.loc, v.gen) ∈
          ((State.empty dom dR).after (run.take z)).secretWrites := by
        have hst := secret_stays (dR := dR) (dom := dom) (m := w + 1) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (z - (w + 1)) (by omega) hrec
          (fun k hk1 hk2 cz' e' hk hl hg => hzmin k (by omega) (by omega) (Or.inl ⟨cz', e', hk, hl, hg⟩))
          (fun k hk1 hk2 c' b' sz' lb' kd' p' du' ly' ex' shp' hk hkeep hb1' hb2' =>
            hzmin k (by omega) (by omega)
              (Or.inr (Or.inl ⟨c', b', sz', lb', kd', p', du', ly', ex', shp', hk, hkeep, hb1', hb2'⟩)))
          (fun k hk1 hk2 l hk hl => hzmin k (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨l, hk, hl⟩))))
          (fun k hk1 hk2 hkcr hknd => hcr ⟨k, by omega, by omega, hkcr, hknd⟩)
        rwa [show w + 1 + (z - (w + 1)) = z by omega] at hst
      have hzi2 : Hb (readX dom dR run) z i :=
        stepHb_read hR (hR.guar.raceFree.2.2.1 i c d' z cz e' _shp hri hrz hzi
          ⟨E.loc, v.loc, v.gen, by rw [hdc]; exact hrecZ, hzl, hzh⟩)
      exact Or.inl ⟨z, Or.inl ⟨⟨cz, toHandle e', ev_of_run (dom := dom) (dR := dR) hrz,
        covers_of_erase hR hrz hzl hzh⟩, hzw.imp id (fun h => ⟨hctxw.symm ▸ h.1, h.2⟩), hzi2⟩⟩
    · have hnk : ¬ (readX dom dR run).KeepsAt z := by
        intro hk
        have hk2 := (keepsAt_run hR hrz).mp hk
        rw [hk2] at hkeep
        cases hkeep
      exact Or.inl ⟨z, Or.inr ⟨Or.inl ⟨c, b, sz, _, _, lb, _, p, du, ly, shp,
        ev_of_run (dom := dom) (dR := dR) hrz, hb1, hb2, hnk⟩, hwz, hzi⟩⟩
    · have hnk : ¬ (readX dom dR run).KeepsAt z := by
        intro hk
        have hk2 := (crypto_keepsAt_run_fresh hR hrz).mp hk
        rw [hk2] at hkeep
        cases hkeep
      exact Or.inl ⟨z, Or.inr ⟨Or.inr (Or.inl ⟨c, b, sz, _, _, lb, _, p, du, ly, shp, content,
        ev_of_run (dom := dom) (dR := dR) hrz, hb1, hb2, hnk⟩), hwz, hzi⟩⟩
    · subst hl
      exact Or.inl ⟨z, Or.inr ⟨Or.inr (Or.inr ⟨0, ev_of_run (dom := dom) (dR := dR) hrz, rfl⟩), hwz, hzi⟩⟩
  | _ => cases hs
