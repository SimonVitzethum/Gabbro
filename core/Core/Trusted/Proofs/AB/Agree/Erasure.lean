module

public import Core.Trusted.Proofs.AB.Agree.Crypto
public import Core.Trusted.Proofs.Ref.RaceSteps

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

variable {dR : Option (Nat × Nat)}

/-- A step keeps a record of a secret write unless it erases a cell covering the written word, creates
    a cell covering the word without keeping its contents, faults zero to the word, or it is a crash and
    the word lies outside the durable region. -/
theorem apply_secret_keep (s : State) (r : Step) {x : Domain × Loc × Loc × Nat} (h : x ∈ s.secretWrites) :
    x ∈ (Step.apply s r).secretWrites ∨
      (∃ cz e, r = .erase cz e ∧ e.loc ≤ x.2.1 ∧ x.2.1 < e.loc + (s.cells e.loc).elim 1 Cell.size) ∨
      (∃ c b sz lb kd p du ly ex, r = .alloc c b sz lb kd p du ly ex ∧
        s.keeps c b sz lb kd ex = false ∧ b ≤ x.2.1 ∧ x.2.1 < b + sz) ∨
      (∃ l, r = .fault l 0 ∧ l = x.2.1) ∨
      (r = .crash ∧ s.inDurable x.2.1 = false) := by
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
  | alloc c b sz lb kd p du ly ex =>
    by_cases hm : b ≤ x.2.1 ∧ x.2.1 < b + sz
    · by_cases hk : s.keeps c b sz lb kd ex = false
      · exact Or.inr (Or.inr (Or.inl ⟨c, b, sz, lb, kd, p, du, ly, ex, rfl, hk, hm.1, hm.2⟩))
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
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | _ => exact Or.inl h

/-- A record of a secret write stays until the word is zeroed or a crash outside the durable region
    intervenes. -/
theorem secret_stays {dom : Ctx → Domain} {run : Run} {x : Domain × Loc × Loc × Nat} {m : Nat} :
    ∀ d, m + d ≤ run.length → x ∈ ((State.empty dom dR).after (run.take m)).secretWrites →
      (∀ k, m ≤ k → k < m + d → ∀ cz e, run[k]? = some (.erase cz e) → e.loc ≤ x.2.1 →
        x.2.1 < e.loc + (((State.empty dom dR).after (run.take k)).cells e.loc).elim 1 Cell.size → False) →
      (∀ k, m ≤ k → k < m + d → ∀ c b sz lb kd p du ly ex, run[k]? = some (.alloc c b sz lb kd p du ly ex) →
        ((State.empty dom dR).after (run.take k)).keeps c b sz lb kd ex = false → b ≤ x.2.1 →
        x.2.1 < b + sz → False) →
      (∀ k, m ≤ k → k < m + d → ∀ l, run[k]? = some (.fault l 0) → l = x.2.1 → False) →
      (∀ k, m ≤ k → k < m + d → run[k]? = some .crash → ((State.empty dom dR).after (run.take k)).inDurable x.2.1 =
        false → False) →
      x ∈ ((State.empty dom dR).after (run.take (m + d))).secretWrites := by
  intro d
  induction d with
  | zero => intro _ h _ _ _ _; exact h
  | succ d ih =>
    intro hd h hno hnoa hnof hnc
    have hk : m + d < run.length := by omega
    rw [show m + (d + 1) = m + d + 1 from rfl, after_succ _ run hk]
    rcases apply_secret_keep _ run[m + d] (ih (by omega) h (fun k h1 h2 => hno k h1 (by omega))
        (fun k h1 h2 => hnoa k h1 (by omega)) (fun k h1 h2 => hnof k h1 (by omega))
        (fun k h1 h2 => hnc k h1 (by omega))) with
      h' | ⟨cz, e, he, h1, h2⟩ | ⟨c, b, sz, lb, kd, p, du, ly, ex, he, hkeep, h1, h2⟩ |
      ⟨l, he, hl⟩ | ⟨he, hd'⟩
    · exact h'
    · exact (hno (m + d) (by omega) (by omega) cz e (by rw [List.getElem?_eq_getElem hk, he]) h1 h2).elim
    · exact (hnoa (m + d) (by omega) (by omega) c b sz lb kd p du ly ex
        (by rw [List.getElem?_eq_getElem hk, he]) hkeep h1 h2).elim
    · exact (hnof (m + d) (by omega) (by omega) l (by rw [List.getElem?_eq_getElem hk, he]) hl).elim
    · exact (hnc (m + d) (by omega) (by omega) (by rw [List.getElem?_eq_getElem hk, he]) hd').elim

theorem run_switch_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {d : Nat}
    (he : (readX dom dR run).event k = some (.switchDomain c d)) : run[k]? = some (.switchDomain c d) := by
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
  domainAt_unique hR.wf (agree_spawnOnce hR.guar.confinement)
    (domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared hR.guar.faithful he hctx hhw hst) hd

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
  obtain ⟨n, cn, du, _, hen⟩ := cells_created_kind dom run k (Nat.le_of_lt hzl') e'.loc cell hcell
  have hsz : (((State.empty dom dR).after (run.take k)).cells e'.loc).elim 1 Cell.size = cell.size := by
    rw [hcell]
    rfl
  rw [hsz] at hzh
  refine ⟨n, cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
    ⟨cn, du, cell.layout, ?_⟩, hzl, hzh⟩
  show (readRun (State.empty dom dR) [] run)[n]? = _
  rw [hen]
  show some (Ev.alloc cn e'.loc cell.size cell.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
      cell.layout) =
    some (Ev.alloc cn e'.loc cell.size e'.gen cell.owner cell.label (toCellKind cell.kind cell.exec) cell.purpose du
      cell.layout)
  rw [hgen]

/-- The switch of the reading is a step of a started context, in the domain B finds for it. -/
theorem switch_dom {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {d' d : Nat} (he : (readX dom dR run).event i = some (.switchDomain c d'))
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
    (hr : run[u]? = some (.alloc c base size lb kd p du ly ex)) :
    (readX dom dR run).KeepsAt u ↔ ((State.empty dom dR).after (run.take u)).keeps c base size lb kd ex = true := by
  have hu : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  have hru : run[u] = .alloc c base size lb kd p du ly ex := by
    rw [List.getElem?_eq_getElem hu] at hr
    exact Option.some.inj hr
  have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hu)
  have hlen1 := readRun_take_length (State.empty dom dR) run (Nat.succ_le_of_lt hu)
  have hpre : ∀ i, i < (readRun (State.empty dom dR) [] (run.take (u + 1))).length →
      (readRun (State.empty dom dR) [] run)[i]? = (readRun (State.empty dom dR) [] (run.take (u + 1)))[i]? :=
    fun i hi => reading_get_prefix _ run (by rw [hlen1] at hi; exact hi) (Nat.succ_le_of_lt hu)
  have hk := keepsAt_iff (dom := dom) (dR := dR) hpre (u := u) (by rw [hlen1]; omega)
  rw [hk, take_succ_get hu, readRun_snoc, hru]
  have hv := (vis_run dom run hR.guar.memorySafe u (Nat.le_of_lt hu)).1
  have hd : ((State.empty dom dR).after (run.take u)).durRegion = dR := empty_after_durRegion _ _ _
  have := keepsIn_alloc hv.labels c base size lb kd p du ly ex
  rw [hd, hlen] at this
  rw [this]



/-- When a context of the reading of a run of A leaves a domain, every secret its domain wrote before has
    been erased between the write and the switch. -/
theorem agree_erasure_labels {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ∀ i c d', (readX dom dR run).event i = some (.switchDomain c d') → ∀ d, (readX dom dR run).DomainAt c i d →
    ∀ w h e a dur, (readX dom dR run).event w = some (.access h e a dur) → e.kind.writes = true → 0 < e.label →
      (readX dom dR run).DomainAt e.ctx w d → w < i →
        (∃ z, ((readX dom dR run).Zeroes z e.loc ∨
            ∃ v, (readX dom dR run).Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i) ∨
        ((readX dom dR run).CrashBetween w i ∧
          ∀ b n, (readX dom dR run).durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n)) := by
  intro i c d' he d hdi w h e a dur hew hwr hlab hdw hwi
  have hri := run_switch_of he
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  have hdc := switch_dom hR he hdi
  -- the write is a step of A
  obtain ⟨hwl, hs⟩ := reading_at (hew : (readRun (State.empty dom dR) [] run)[w]? = _)
  have hgetw : run[w]? = some run[w] := List.getElem?_eq_getElem hwl
  have hfw := allSteps_at hR.guar.faithful hwl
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
      · obtain ⟨_, _, _, _, _, _, hl0, _⟩ := ho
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
    by_cases hcr : ∃ k, w < k ∧ k < i ∧ run[k]? = some .crash ∧
        ((State.empty dom dR).after (run.take k)).inDurable E.loc = false
    · obtain ⟨k, h1, h2, hk, hnd⟩ := hcr
      have hkB := (crash_reading (dR := dR) (dom := dom)).mp hk
      refine Or.inr ⟨⟨k, hkB, hb_to_crash h1 (hsome w hwl) hkB, hb_from_crash h2 hkB (hsome i hil)⟩,
        fun b n hd hin => ?_⟩
      have hdr : ((State.empty dom dR).after (run.take k)).durRegion = some (b, n) :=
        (empty_after_durRegion _ _ _).trans hd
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
         (∃ c b sz lb kd p du ly ex, run[k]? = some (.alloc c b sz lb kd p du ly ex) ∧
            ((State.empty dom dR).after (run.take k)).keeps c b sz lb kd ex = false ∧
            b ≤ E.loc ∧ E.loc < b + sz) ∨
         (∃ l, run[k]? = some (.fault l 0) ∧ l = E.loc)) := by
      apply Classical.byContradiction
      intro hne
      apply hgone
      have := secret_stays (dR := dR) (dom := dom) (m := w + 1) (i - (w + 1)) (by omega) hrec
        (fun k h1 h2 cz e' hk hl hg => hne ⟨k, by omega, by omega, Or.inl ⟨cz, e', hk, hl, hg⟩⟩)
        (fun k h1 h2 c b sz lb kd p du ly ex hk hkeep hb1 hb2 =>
          hne ⟨k, by omega, by omega, Or.inr (Or.inl ⟨c, b, sz, lb, kd, p, du, ly, ex, hk, hkeep, hb1, hb2⟩)⟩)
        (fun k h1 h2 l hk hl => hne ⟨k, by omega, by omega, Or.inr (Or.inr ⟨l, hk, hl⟩)⟩)
        (fun k h1 h2 hk hnd => hcr ⟨k, by omega, by omega, hk, hnd⟩)
      rwa [show w + 1 + (i - (w + 1)) = i by omega] at this
    obtain ⟨z, hwz, hzi, hzP⟩ := hex
    rcases hzP with ⟨cz, e', hrz, hzl, hzh⟩ |
      ⟨c, b, sz, lb, kd, p, du, ly, ex, hrz, hkeep, hb1, hb2⟩ | ⟨l, hrz, hl⟩
    · exact Or.inl ⟨z, Or.inl (Or.inr ⟨cz, toHandle e', ev_of_run (dom := dom) (dR := dR) hrz,
        covers_of_erase hR hrz hzl hzh⟩), hwz, hzi⟩
    · have hnk : ¬ (readX dom dR run).KeepsAt z := by
        intro hk
        have hk2 := (keepsAt_run hR hrz).mp hk
        rw [hk2] at hkeep
        cases hkeep
      exact Or.inl ⟨z, Or.inl (Or.inl ⟨c, b, sz, _, _, lb, _, p, du, ly,
        ev_of_run (dom := dom) (dR := dR) hrz, hb1, hb2, hnk⟩), hwz, hzi⟩
    · subst hl
      exact Or.inl ⟨z, Or.inr ⟨0, ev_of_run (dom := dom) (dR := dR) hrz, rfl⟩, hwz, hzi⟩
  | _ => cases hs

/-- With only creations at the base that keep their contents and cover `l` (and `l` in the cell at `m`), the
    cell recorded at the base keeps its owner, its label flows into the new label, and it still covers `l`. -/
theorem cell_fields_keeps {dom : Ctx → Domain} {run : Run} {base m l : Nat} {cell : Cell}
    (hl0 : base ≤ l) (hl1 : l < base + cell.size) :
    ∀ d, m + d ≤ run.length → ((State.empty dom dR).after (run.take m)).cells base = some cell →
      (∀ k, m ≤ k → k < m + d → ∀ c size lb kd p du ly ex, run[k]? = some (.alloc c base size lb kd p du ly ex) →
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
      | alloc c b size lb kd p du ly ex =>
        rw [apply_alloc_cells]
        by_cases hb : base = b
        · subst hb
          obtain ⟨hkeep, hcover⟩ := hno (m + d) (by omega) (by omega) c size lb kd p du ly ex hget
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
      | free c via dur =>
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
      | _ => cases ht


/-- When a context of the reading of a run of A leaves a domain, every word a context of the program wrote into
    a secret cell of the domain that is still the newest at its base has been overwritten since, or a crash came
    since and the word lies outside the durable region. -/
theorem agree_erasure_cells {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ∀ i c d', (readX dom dR run).event i = some (.switchDomain c d') → ∀ d, (readX dom dR run).DomainAt c i d →
    ∀ w h e a dur, (readX dom dR run).event w = some (.access h e a dur) → e.kind.writes = true →
      decl.outside e.ctx = false → w < i →
      (∃ n size label kind purpose, (readX dom dR run).Created n h.base size h.gen d label kind purpose ∧ 0 < label) →
      (∀ u c' size' gen' o' l' k' p' d'' ly', w < u → u < i →
        (readX dom dR run).event u = some (.alloc c' h.base size' gen' o' l' k' p' d'' ly') →
          e.loc < h.base + size' → (readX dom dR run).KeepsAt u) →
      (∃ u c' size' gen' o' l' k' p' d'' ly', u < i ∧
        (readX dom dR run).event u = some (.alloc c' h.base size' gen' o' l' k' p' d'' ly') ∧
        e.loc < h.base + size' ∧ o' = d ∧ 0 < l' ∧
        ∀ u' c'' size'' gen'' o'' l'' k'' p'' d''' ly'', u < u' → u' < i →
          (readX dom dR run).event u' ≠ some (.alloc c'' h.base size'' gen'' o'' l'' k'' p'' d''' ly'')) →
      (∃ z, ((readX dom dR run).Zeroes z e.loc ∨ ∃ v, (readX dom dR run).Faults z e.loc v ∧ v = 0) ∧ w < z ∧ z < i) ∨
      ((∃ k, (readX dom dR run).event k = some .crash ∧ w < k ∧ k < i) ∧
        ∀ b n, (readX dom dR run).durRegion = some (b, n) → ¬ (b ≤ e.loc ∧ e.loc < b + n)) := by
  intro i c d' he d hdi w h e a dur hew hwr hout hwi ⟨n, size, label, kind, purpose, ⟨cn, dn, lyn, hn⟩, hlab⟩ hnoalloc hnewest
  obtain ⟨u', c', size', gen', o', l', k', p', d'', ly', hu'i, heu', hcov', hown', hlab', hnonew⟩ := hnewest
  have hri := run_switch_of he
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  have hdc := switch_dom hR he hdi
  obtain ⟨hwl, hs⟩ := reading_at (hew : (readRun (State.empty dom dR) [] run)[w]? = _)
  have hgetw : run[w]? = some run[w] := List.getElem?_eq_getElem hwl
  have hfw := allSteps_at hR.guar.faithful hwl
  have hmsw := allSteps_at hR.guar.memorySafe hwl
  revert hs hgetw hfw hmsw
  generalize run[w] = st
  intro hs hgetw hfw hmsw
  cases st with
  | access cw v E a' du' =>
    injection hs with hh heE _ _
    subst hh heE
    have hctxw : E.ctx = cw := hfw.1
    obtain ⟨⟨_, cu, hcu, _, hgu⟩, _, cellw, hcw, hlo, hhi, _⟩ := hmsw
    rw [hcu] at hcw
    cases hcw
    -- the newest creation at the base before the switch covers the word, is the domain's and is secret;
    -- no creation at the base follows it before the switch, so its cell is still the cell at the base then
    obtain ⟨hu'l, hsu'⟩ := reading_at (heu' : (readRun (State.empty dom dR) [] run)[u']? = _)
    have hcellu : ∃ cellu, ((State.empty dom dR).after (run.take (u' + 1))).cells v.loc = some cellu ∧
        cellu.size = size' ∧ cellu.owner = o' ∧ cellu.label = l' := by
      have hgetu' : run[u']? = some run[u'] := List.getElem?_eq_getElem hu'l
      revert hsu' hgetu'
      generalize run[u'] = stu
      intro hsu' hgetu'
      cases stu with
      | alloc cₐ bₐ szₐ lb kdₐ pp duₐ lay exₐ =>
        simp only [readStep] at hsu'
        injection hsu' with hcc hbb hss _ hoo hll _ _ _ _
        subst hcc hbb hss hll
        have hstepu : run[u'] = .alloc c' (toHandle v).base size' l' kdₐ pp duₐ lay exₐ :=
          Option.some.inj ((List.getElem?_eq_getElem hu'l).symm.trans hgetu')
        rw [after_succ _ run hu'l, hstepu, apply_alloc_cells]
        exact ⟨_, if_pos rfl, rfl, hoo.symm, rfl⟩
      | _ =>
        simp only [readStep] at hsu'
        cases hsu'
    obtain ⟨cellu, hcellu, hszu, hownu, hlabu⟩ := hcellu
    obtain ⟨cell'', hc'', ho'', hl'', hcov''⟩ := cell_fields_keeps (dom := dom) (dR := dR) (m := u' + 1)
      hlo (by rw [hszu]; exact hcov') (i - (u' + 1)) (by omega) hcellu
      (fun k h1 h2 c0 size0 lb0 kd0 p0 du0 ly0 ex0 hk =>
        (hnonew k c0 size0 _ _ lb0 _ p0 du0 ly0 (by omega) (by omega)
          (ev_of_run (dom := dom) (dR := dR) hk)).elim)
    rw [show u' + 1 + (i - (u' + 1)) = i by omega] at hc''
    -- A records the write
    have hrec : (cw, E.loc) ∈ ((State.empty dom dR).after (run.take (w + 1))).written := by
      rw [after_succ _ run hwl]
      rw [List.getElem?_eq_getElem hwl] at hgetw
      rw [Option.some.inj hgetw]
      show _ ∈ (if E.kind.writes then _ else _)
      rw [show E.kind.writes = true from hwr]
      exact List.mem_cons_self ..
    -- and lets no context leave the domain while the record remains
    have hgone : (cw, E.loc) ∉ ((State.empty dom dR).after (run.take i)).written := by
      intro hin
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
      have := her.1 v.loc cell'' hc'' (by rw [ho'', hownu, hown', hdc]) hpos cw E.loc hin hlo hcov''
      rw [← hctxw] at this
      rw [this] at hout
      cases hout
    obtain ⟨k, hk1, hk2, hkin, hkout⟩ := lost_between (P := fun s => (cw, E.loc) ∈ s.written) (init := State.empty dom dR)
      (run := run) (m := w + 1) (i - (w + 1)) hrec (by rw [show w + 1 + (i - (w + 1)) = i by omega]; exact hgone)
    have hkl : k < run.length := by omega
    have hgk : run[k]? = some run[k] := List.getElem?_eq_getElem hkl
    rw [after_succ _ run hkl] at hkout
    revert hgk hkout
    generalize run[k] = st
    intro hkout hgk
    rcases apply_written_keep _ st hkin with h' | ⟨c0, b, size0, lb, kd, p, du, ly, ex, hst, hkeep, hb1, hb2⟩ |
        ⟨cz, e', hst, hz1, hz2⟩ | hst | ⟨hst, hnd⟩
    · exact absurd h' hkout
    · subst hst
      have hnk : ¬ (readX dom dR run).KeepsAt k := by
        intro hK
        rw [(keepsAt_run hR hgk).mp hK] at hkeep
        cases hkeep
      exact Or.inl ⟨k, Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, ev_of_run (dom := dom) (dR := dR) hgk, hb1, hb2, hnk⟩),
        by omega, by omega⟩
    · subst hst
      exact Or.inl ⟨k, Or.inl (Or.inr ⟨cz, toHandle e', ev_of_run (dom := dom) (dR := dR) hgk,
        covers_of_erase hR hgk hz1 hz2⟩), by omega, by omega⟩
    · subst hst
      exact Or.inl ⟨k, Or.inr ⟨0, ev_of_run (dom := dom) (dR := dR) hgk, rfl⟩, by omega, by omega⟩
    · subst hst
      refine Or.inr ⟨⟨k, (crash_reading (dR := dR) (dom := dom)).mp hgk, by omega, by omega⟩, fun b n hd hin => ?_⟩
      have hdr : ((State.empty dom dR).after (run.take k)).durRegion = some (b, n) :=
        (empty_after_durRegion _ _ _).trans hd
      have hin' : ((State.empty dom dR).after (run.take k)).inDurable E.loc = true := by
        unfold State.inDurable
        rw [hdr]
        exact decide_eq_true hin
      rw [hin'] at hnd
      cases hnd
  | _ => cases hs

/-- When a context of the reading of a run of A leaves a domain, its secrets are erased as B demands. -/
theorem agree_erasure {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Erasure (readX dom dR run) decl.outside :=
  ⟨agree_erasure_labels hR, agree_erasure_cells hR⟩

end Gabbro.Core.AB
