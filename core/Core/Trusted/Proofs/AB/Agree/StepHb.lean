module

public import Core.Trusted.Proofs.AB.Agree.Protocol

/-
  A's happens-before on the steps of a run is part of B's happens-before on its reading. Program order is
  program order, since a faithful step is read as an event of its context, and every synchronisation edge of
  A is an edge of B: a free hands its memory to an allocation that overlaps the cell its last allocation at
  that base created, which is the cell of the freed handle in a memory-safe run, and an acquiring read sees a
  releasing write when no step between them can change what it sees, which is the update B finds visible.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The event the reading gives a step of the run. -/
theorem ev_of_run {dom : Ctx → Domain} {run : Run} {k : Nat} {r : Step} (h : run[k]? = some r) :
    (readX dom dR run).event k = some (readStep ((State.empty dom dR).after (run.take k))
      (readRun (State.empty dom dR) [] (run.take k)) r) :=
  reading_at_step h

theorem apply_cells_gen {base : Loc} (s : State) (r : Step) (h : ∀ sz, r.allocExtent ≠ some (base, sz)) :
    ((Step.apply s r).cells base).map Cell.gen = (s.cells base).map Cell.gen := by
  cases r with
  | alloc c b size label kind purpose dur layout exec shp =>
    have hne : base ≠ b := fun he => h size (by rw [he]; rfl)
    show ((if base = b then _ else s.cells base).map Cell.gen) = _
    rw [if_neg hne]
  | free c via dur shp =>
    show ((if base = via.loc then _ else s.cells base).map Cell.gen) = _
    split
    · next he =>
      rw [he]
      cases s.cells via.loc <;> rfl
    · rfl
  | quarantine c via =>
    show ((if base = via.loc then _ else s.cells base).map Cell.gen) = _
    split
    · next he =>
      rw [he]
      cases s.cells via.loc <;> rfl
    · rfl
  | revoke c via =>
    show ((if base = via.loc then _ else s.cells base).map Cell.gen) = _
    split
    · next he =>
      rw [he]
      cases s.cells via.loc <;> rfl
    · rfl
  | crash =>
    show ((s.cells base).map fun (cell : Cell) => { cell with state := .freed }).map Cell.gen = _
    cases s.cells base <;> rfl
  | _ => rfl

/-- The cell at a base has the generation its last allocation there gave it. -/
theorem gen_last_alloc {dom : Ctx → Domain} {run : Run} {a : Nat} {base : Loc} {asz : Nat}
    (ha : (run[a]?).bind Step.allocExtent = some (base, asz)) :
    ∀ d, a + 1 + d ≤ run.length →
      (∀ k, a < k → k < a + 1 + d → ∀ sz, (run[k]?).bind Step.allocExtent ≠ some (base, sz)) →
      (((State.empty dom dR).after (run.take (a + 1 + d))).cells base).map Cell.gen =
        some ((((State.empty dom dR).after (run.take a)).cells base).elim 0 fun cell => cell.gen + 1) := by
  intro d
  induction d with
  | zero =>
    intro hl _
    have hal : a < run.length := by omega
    rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
    rw [List.getElem?_eq_getElem hal] at ha
    revert ha
    generalize run[a] = r
    intro ha
    cases r with
    | alloc c b size label kind purpose dur layout exec shp =>
      have ha' : (b, size) = (base, asz) := Option.some.inj ha
      injection ha' with hb _
      show ((if base = b then _ else _ : Option Cell).map Cell.gen) = _
      rw [if_pos hb.symm, hb]
      rfl
    | _ => cases ha
  | succ d ih =>
    intro hl hno
    have hn : a + 1 + d < run.length := by omega
    rw [show a + 1 + (d + 1) = a + 1 + d + 1 from rfl, after_succ _ run hn,
      apply_cells_gen _ _ (fun sz he => hno (a + 1 + d) (by omega) (by omega) sz
        (by rw [List.getElem?_eq_getElem hn]; exact he))]
    exact ih (by omega) fun k h1 h2 => hno k h1 (by omega)

/-- In a reversed range, the first index with a property is the largest one. -/
theorem find_rev_range {p : Nat → Bool} :
    ∀ n i, i < n → p i = true → (∀ k, i < k → k < n → p k = false) → (List.range n).reverse.find? p = some i := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i hi hp hk
    rw [List.range_succ, List.reverse_append]
    show List.find? p (n :: (List.range n).reverse) = some i
    rw [List.find?_cons]
    rcases Nat.lt_or_ge i n with hlt | hge
    · rw [hk n hlt (by omega)]
      exact ih i hlt hp fun k h1 h2 => hk k h1 (by omega)
    · have hin : i = n := by omega
      subst hin
      rw [hp]

theorem isCrash_read (s : State) (evs : List Ev) : ∀ r : Step, r ≠ .crash → isCrash (some (readStep s evs r)) = false := by
  intro r hr
  cases r <;> first | rfl | exact absurd rfl hr

/-- A step that cannot change what a read of `l` sees is read as an event that does not update `l`. -/
theorem updatesIn_read (s : State) (evs' evs : List Ev) (l : Loc) :
    ∀ r : Step, r.blocksRead l = false → updatesIn evs l (some (readStep s evs' r)) = false := by
  intro r h
  cases r with
  | access c via ev a d => exact h
  | alloc c base size label kind purpose dur layout exec shp =>
    show ((decide (base ≤ l) && decide (l < base + size)) || false) = false
    rw [show (decide (base ≤ l) && decide (l < base + size)) = false from h]
    rfl
  | erase c via =>
    show (coversIn evs (toHandle via) l || false) = false
    have hnle : ¬ via.loc ≤ l := fun hle => by
      have h' : decide (via.loc ≤ l) = false := h
      rw [decide_eq_true hle] at h'
      cases h'
    unfold coversIn
    cases cellSizeIn evs (toHandle via) with
    | none => rfl
    | some size =>
      show ((decide (via.loc ≤ l) && decide (l < via.loc + size)) || false) = false
      rw [decide_eq_false hnle]
      rfl
  | fault l' v =>
    show (false || decide (l' = l)) = false
    rw [show decide (l' = l) = false from h]
    rfl
  | crash => cases h
  | _ => rfl

/-- A step that does not block reads of `l` is no drain of `l` in the reading: the event it is
    read as at `k` is not a drain of `l` that a device write feeds. -/
theorem drainedAt_read {dom : Ctx → Domain} {run : Run} {j k : Nat} {l : Loc}
    (hk : k < run.length) (hj : k < j) (hjlen : j ≤ run.length)
    (hblk : (run[k]).blocksRead l = false) :
    drainedAt (readRun (State.empty dom dR) [] (run.take j)) l k = false := by
  have hget : (readRun (State.empty dom dR) [] (run.take j))[k]? =
      some (readStep ((State.empty dom dR).after (run.take k))
        (readRun (State.empty dom dR) [] (run.take k)) run[k]) := by
    rw [← reading_get_prefix _ run hj hjlen, readRun_get _ run k hk]
  unfold drainedAt
  rw [hget]
  cases hr : run[k] with
  | drainDev l' =>
    have hdec : decide (l' = l) = false := by
      rw [hr] at hblk
      exact hblk
    simp only [readStep, hdec, Bool.false_and]
  | _ => rfl

/-- The update a read sees in the reading is a write no step before the read can hide. -/
theorem visible_read {dom : Ctx → Domain} {run : Run} {i j : Nat} (hij : i < j) (hj : j ≤ run.length)
    {c1 : Ctx} {v1 : Cap} {e1 : Event} {a1 : Option Msg} {d1 : Nat} (hI : run[i]? = some (.access c1 v1 e1 a1 d1))
    (hw : e1.kind.writes = true)
    (hblk : ∀ k, i < k → k < j → ∀ st, run[k]? = some st → st.blocksRead e1.loc = false) :
    visibleUpdate ((State.empty dom dR).after (run.take j)).durRegion (readRun (State.empty dom dR) [] (run.take j)) e1.loc = some i := by
  have hlen := readRun_take_length (State.empty dom dR) run hj
  have hget : ∀ k (hkl : k < run.length), k < j → (readRun (State.empty dom dR) [] (run.take j))[k]? =
      some (readStep ((State.empty dom dR).after (run.take k)) (readRun (State.empty dom dR) [] (run.take k)) run[k]) := by
    intro k hkl hk
    rw [← reading_get_prefix _ run hk hj, readRun_get _ run k hkl]
  have hil : i < run.length := by omega
  have hri : run[i] = .access c1 v1 e1 a1 d1 := by
    rw [List.getElem?_eq_getElem hil] at hI
    exact Option.some.inj hI
  unfold visibleUpdate
  rw [hlen]
  refine find_rev_range j i hij ?_ fun k h1 h2 => ?_
  · rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [hget i hil hij]
        simp only [hri]
        rw [Bool.or_eq_true]
        left
        show (e1.kind.writes && decide (e1.loc = e1.loc)) = true
        rw [hw, decide_eq_true rfl]
        rfl
      · rw [Bool.not_eq_true']
        exact keepsIn_none_of (by rw [hget i hil hij, hri]; rfl)
    · unfold survivesIn
      rw [Bool.or_eq_true]
      right
      rw [List.all_eq_true]
      intro k hk
      rw [List.mem_range, hlen] at hk
      by_cases hik : i < k
      · have hkl : k < run.length := by omega
        have hb := hblk k hik hk run[k] (List.getElem?_eq_getElem hkl)
        have hnc : run[k] ≠ .crash := fun hc => by rw [hc] at hb; cases hb
        rw [hget k hkl hk, isCrash_read _ _ _ hnc]
        cases decide (i < k) <;> rfl
      · rw [decide_eq_false hik]
        rfl
  · have hkl : k < run.length := by omega
    have hb := hblk k h1 h2 run[k] (List.getElem?_eq_getElem hkl)
    rw [hget k hkl h2, updatesIn_read _ _ _ _ run[k] hb, drainedAt_read hkl h2 hj hb]
    rfl

theorem ctx_of_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} (h : run[k]? = some r) :
    (readStep ((State.empty dom dR).after (run.take k)) (readRun (State.empty dom dR) [] (run.take k)) r).ctx = r.ctx := by
  obtain ⟨hk, hr⟩ := List.getElem?_eq_some_iff.mp h
  have hf := allSteps_at hR.guar.faithful hk
  rw [hr] at hf
  exact readStep_ctx hf

/-- A free of A hands its memory, in the reading, to an allocation that reuses it. -/
theorem freeAlloc_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (hij : i < j) {c : Ctx} {cap : Cap} {d b s a asz : Nat} (hI : run[i]? = some (.free c cap d shp))
    (hJ : (run[j]?).bind Step.allocExtent = some (b, s)) (hai : a < i)
    (ha : (run[a]?).bind Step.allocExtent = some (cap.loc, asz))
    (hno : ∀ k, a < k → k < i → ∀ sz, (run[k]?).bind Step.allocExtent ≠ some (cap.loc, sz))
    (h1 : b < cap.loc + asz) (h2 : cap.loc < b + s) : Hb (readX dom dR run) i j := by
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hI).1
  have hms := allSteps_at hR.guar.memorySafe hil
  rw [List.getElem?_eq_getElem hil] at hI
  rw [Option.some.inj hI] at hms
  obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
  have hg := gen_last_alloc (dR := dR) (dom := dom) ha (i - (a + 1)) (by omega) (fun k k1 k2 => hno k k1 (by omega))
  rw [show a + 1 + (i - (a + 1)) = i by omega, hcell] at hg
  have hcg := hgen.trans (Option.some.inj hg)
  have hI' : run[i]? = some (.free c cap d shp) := by rw [List.getElem?_eq_getElem hil, hI]
  cases hra : run[a]? with
  | none => rw [hra] at ha; cases ha
  | some ra =>
    rw [hra] at ha
    cases ra with
    | alloc c' b' sz' label kind purpose dur layout exec shp =>
      have ha' : (b', sz') = (cap.loc, asz) := Option.some.inj ha
      injection ha' with hb' hs'
      have heA : (readX dom dR run).event a = some (.alloc c' b' sz'
          ((((State.empty dom dR).after (run.take a)).cells b').elim 0 fun cell => cell.gen + 1)
          (((State.empty dom dR).after (run.take a)).dom c') label (toCellKind kind exec) purpose dur layout shp) :=
        ev_of_run hra
      rw [hb', hs', ← hcg] at heA
      cases hrj : run[j]? with
      | none => rw [hrj] at hJ; cases hJ
      | some rj =>
        rw [hrj] at hJ
        cases rj with
        | alloc c2 b2 s2 label2 kind2 purpose2 dur2 layout2 exec2 shp2 =>
          have hJ' : (b2, s2) = (b, s) := Option.some.inj hJ
          injection hJ' with hb2 hs2
          rw [← hb2] at h1
          rw [← hb2, ← hs2] at h2
          refine Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, toHandle cap, d, asz, a, _, c2, b2, s2, _, _, _, _, _, _, _, ev_of_run hI', hai,
              ⟨c', _, _, _, _, _, _, _, heA, ?_⟩, _, ev_of_run hrj, h1, h2⟩)))))⟩))
          intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' haa' hai' heq'
          have ha'l : a' < run.length := (reading_at heq').1
          have heq'' : (readRun (State.empty dom dR) [] run)[a']? =
              some (.alloc c'' cap.loc sz'' cap.gen o'' l'' k'' p'' d'' ly'' shp'') := heq'
          have hstep := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem ha'l)
          rw [heq''] at hstep
          have hinj := Option.some.inj hstep
          cases hr : run[a'] with
          | alloc cₐ bₐ szₐ lb kd pp du lay ex shpₐ =>
            rw [hr] at hinj
            simp only [readStep] at hinj
            injection hinj with hcc hbb hss _ _ _ _ _ _ _ _
            exact hno a' haa' hai' sz'' (by rw [List.getElem?_eq_getElem ha'l, hr, hbb, hss]; rfl)
          | _ =>
            rw [hr] at hinj
            simp only [readStep] at hinj
            cases hinj
        | _ => cases hJ
    | _ => cases ha

/-- No spawn of `ctx` before `j` in a run stays none in its reading. -/
theorem no_spawn_read {dom : Ctx → Domain} {run : Run} {ctx j : Nat}
    (hno : ∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ ctx d)) :
    ¬ ∃ s c₀ d, s < j ∧ (readX dom dR run).event s = some (.spawn c₀ ctx d) := by
  rintro ⟨s, c₀, d, hsj, hev⟩
  obtain ⟨hslen, hstep⟩ := reading_at (s₀ := State.empty dom dR)
    (hev : (readRun (State.empty dom dR) [] run)[s]? = some (.spawn c₀ ctx d))
  have hr : run[s] = .spawn c₀ ctx d := readStep_spawn hstep.symm
  exact hno s hsj c₀ d (by rw [List.getElem?_eq_getElem hslen, hr])

/-- Every synchronisation edge of A between two steps is a happens-before edge of the reading. -/
theorem stepSync_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (h : stepSync run i j) : Hb (readX dom dR run) i j := by
  obtain ⟨hij, h⟩ := h
  rcases h with ⟨c, c', l, r, hI, hJ, hno⟩ | ⟨c, c', d, s, hI, hJ, hs⟩ | ⟨c, c', hI, hJ, hnoc⟩ | ⟨⟨s, hI⟩, hJ⟩ |
    ⟨hI, s, hJ⟩ | ⟨c, q, m, hI, hJ, hq⟩ |     ⟨c, cap, d, shp, b, s, a, asz, hI, hJ, hai, ha, hno, h1, h2⟩ |
    ⟨c, c', l, hI, hJ⟩ |     ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hI, hJ, hw, hrel, hacq, _, hk, hloc, hblk⟩ |
    ⟨c, c', s, hJ, hI, hgive, hnoc⟩ | ⟨c, c', c'', hI, hJ, hnoc⟩ |
    ⟨c, v, e, a, d, c', h, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, e, c', h, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, dd, a, shp, c', h, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, dd, shp, c', h, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inl ⟨c, c', l, r, ev_of_run hI, ev_of_run hJ,
      fun k k1 k2 c'' r'' => ⟨fun he => (hno k k1 k2 c'' r'').1 (run_release_of (dR := dR) (dom := dom) he),
        fun he => (hno k k1 k2 c'' r'').2 (run_acquire_of (dR := dR) (dom := dom) he)⟩⟩⟩))
  · have hil : i < run.length := (List.getElem?_eq_some_iff.mp hI).1
    have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hJ).1
    by_cases hcr : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash
    · obtain ⟨k, hik, hkj, hk⟩ := hcr
      have hkB := (crash_reading (dR := dR) (dom := dom)).mp hk
      have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
        fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
      exact Hb.trans (hb_to_crash hik (hsome i (by omega)) hkB)
        (hb_from_crash hkj hkB (hsome j (by omega)))
    ·
      have hconf := allSteps_at hR.guar.confinement hil
      have hI' : run[i] = .spawn c c' d :=
        Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hI)
      rw [hI'] at hconf
      change ((State.empty dom dR).after (run.take i)).started c' = false at hconf
      have hc0 : c' ≠ 0 := fun hc' => by
        rw [hc', started_zero dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil)] at hconf
        cases hconf
      have hof : s.ofHw = false := by
        cases s with
        | crash => exact (hc0 hs.symm).elim
        | fault l v => exact (hc0 hs.symm).elim
        | noise cell w => exact (hc0 hs.symm).elim
        | writeBack l => exact (hc0 hs.symm).elim
        | drainDev l => exact (hc0 hs.symm).elim
        | _ => rfl
      exact Hb.sw (Or.inr (Or.inr (Or.inl ⟨c, c', d, _, hij, ev_of_run hI, ev_of_run hJ, (ctx_of_run hR hJ).trans hs,
        by rw [readStep_ofHw]; exact hof⟩)))
  · exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c', ev_of_run hI, ev_of_run hJ, hij⟩))))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, ev_of_run hI⟩, ev_of_run hJ⟩)))⟩))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ev_of_run hI, _, ev_of_run hJ⟩)))))))⟩))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, q, _, ev_of_run hI, ev_of_run hJ, hq⟩))))))⟩))
  · exact freeAlloc_read hR hij hI hJ hai ha hno h1 h2
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, c', l, ev_of_run hI, ev_of_run hJ⟩)))))))⟩))
  · have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hJ).1
    rw [← hloc] at hblk
    have hvis := visible_read (dR := dR) (dom := dom) hij (Nat.le_of_lt hjl) hI hw hblk
    have hrf : (if e2.kind = .write then none else visibleUpdate ((State.empty dom dR).after (run.take j)).durRegion (readRun (State.empty dom dR) [] (run.take j)) e2.loc) =
        some i := by
      rw [if_neg hk, ← hloc]
      exact hvis
    exact Hb.sw (Or.inl ⟨_, _, _, _, _, _, _, _, ev_of_run hI, ev_of_run hJ, hw, hrel, hacq, hrf, hloc, hij⟩)
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, Or.inl ⟨c, c', _, _, ev_of_run hJ, ev_of_run hI, ?_⟩⟩)))))
    rcases hgive with ⟨hctx, hofhw⟩ | ⟨c₁, h, a, shp, rfl⟩ | ⟨c₁, h, shp, rfl⟩
    · exact Or.inl ⟨(ctx_of_run hR hI).trans hctx, by rw [readStep_ofHw]; exact hofhw⟩
    · exact Or.inr (Or.inl ⟨c₁, toHandle h, _, _, rfl⟩)
    · exact Or.inr (Or.inr ⟨c₁, toHandle h, _, rfl⟩)
  · exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, Or.inr ⟨c, c', _, c'', ev_of_run hI, ev_of_run hJ⟩⟩)))))
  · have hctx : e.ctx = c := ctx_of_run hR hI
    refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, ev_of_run hI, ev_of_run hJ,
      hloc, hgen, hij, fun k k1 k2 hev => hnoc k k1 k2 ((crash_reading (dR := dR) (dom := dom)).mpr hev), ?_, ?_⟩))))))
    · intro h0
      exact hc0 (hctx.symm.trans h0)
    · intro hsp
      obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
      exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, by rwa [hctx] at hev⟩
  · have hctx : e.ctx = c := ctx_of_run hR hI
    refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle v, e, c', toHandle h,
      ev_of_run hI, ev_of_run hJ, hloc, hgen, hij,
      fun k k1 k2 hev => hnoc k k1 k2 ((crash_reading (dR := dR) (dom := dom)).mpr hev), ?_, ?_⟩)))))))
    · intro h0
      exact hc0 (hctx.symm.trans h0)
    · intro hsp
      obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
      exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, by rwa [hctx] at hev⟩
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle v, c, dd, _, shp, c', toHandle h,
      ev_of_run hI, ev_of_run hJ, hloc, hgen, hij,
      fun k k1 k2 hev => hnoc k k1 k2 ((crash_reading (dR := dR) (dom := dom)).mpr hev), hc0, ?_⟩))))))))
    intro hsp
    obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
    exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, hev⟩
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨toHandle v, c, dd, shp, c', toHandle h,
      ev_of_run hI, ev_of_run hJ, hloc, hgen, hij,
      fun k k1 k2 hev => hnoc k k1 k2 ((crash_reading (dR := dR) (dom := dom)).mpr hev), hc0, ?_⟩))))))))
    intro hsp
    obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
    exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, hev⟩

/-- A's happens-before on the steps of a run is part of B's on its reading. -/
theorem stepHb_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (h : StepHb run i j) : Hb (readX dom dR run) i j := by
  induction h with
  | po hij ha hb hc haf hbf =>
    exact Hb.po ⟨hij, _, _, ev_of_run ha, ev_of_run hb, by rw [ctx_of_run hR ha, ctx_of_run hR hb]; exact hc,
      by rw [readStep_ofHw]; exact haf, by rw [readStep_ofHw]; exact hbf⟩
  | sync hs => exact stepSync_read hR hs
  | trans _ _ ih1 ih2 => exact Hb.trans ih1 ih2

/-- In an execution of a text, the actor of a non-hardware event other than a crash whose context
    no spawn before a later index creates is an outside party: a context of the program other than
    `0` acts only after a spawn of it since the last crash (`ExecutionOf`), so it has no program
    events at all without a spawn. -/
theorem outside_of_no_spawn {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {dom0 : Ctx → Nat} {x : Execution} (hE : ExecutionOf code hw outside device dom0 x)
    {i j : Nat} {e : Ev} (he : x.event i = some e) (hctx : e.ctx ≠ 0) (hof : e.ofHw = false)
    (hij : i < j) (hno : ¬ ∃ s c₀ d, s < j ∧ x.event s = some (.spawn c₀ e.ctx d)) :
    outside e.ctx = true := by
  cases hb : outside e.ctx with
  | true => rfl
  | false =>
    have hWF := hE.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hctxs, _⟩ := hE
    obtain ⟨evs, hEv, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hEv.1 i e he (Or.inl ⟨rfl, hof⟩)
    have hne : e ≠ .crash := by
      intro hcr
      rw [hcr] at hctx
      exact hctx rfl
    obtain ⟨s, c₀, d, hsp, hhb, -⟩ := (hcInfo.1 hb).2.1 hctx (i, e) hmem hne
    exact (hno ⟨s, c₀, d, Nat.lt_trans (hWF.hbForward s i hhb) hij, hsp⟩).elim

/-- An access of the reading is the reading of an access step with the same address, context, kind and order. -/
theorem run_access_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (he : (readX dom dR run).event k = some (.access h e a d)) :
    ∃ c v E a' d', run[k]? = some (.access c v E a' d') ∧ e.loc = E.loc ∧ e.ctx = E.ctx ∧ e.kind = E.kind ∧
      e.order = E.order := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | access c v E a' d' =>
    injection hs with _ he' _ _
    subst he'
    exact ⟨c, v, E, a', d', rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases hs

/-- A device write of the reading is the reading of a device-write step with the same address,
    context, kind, order and generation. -/
theorem run_devWrite_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event}
    (he : (readX dom dR run).event k = some (.devWrite h e)) :
    ∃ c v E, run[k]? = some (.devWrite c v E) ∧ toHandle v = h ∧ e.loc = E.loc ∧ e.ctx = E.ctx ∧
      e.kind = E.kind ∧ e.order = E.order := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | devWrite c v E =>
    injection hs with hh' he'
    subst he'
    exact ⟨c, v, e, rfl, hh'.symm, rfl, rfl, rfl, rfl⟩
  | _ => cases hs

/-- A drain of the reading is the reading of a drain step. -/
theorem run_drain_of {dom : Ctx → Domain} {run : Run} {k : Nat} {l : Loc}
    (he : (readX dom dR run).event k = some (.drainDev l)) : run[k]? = some (.drainDev l) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | drainDev l' =>
    injection hs with hl'
    subst hl'
    rfl
  | _ => cases hs

/-- A queued device write is the one a drain of its word takes: it stays the first pending entry
    at its word until the drain, when no later device write at its word, no drain of its word and
    no crash intervenes (a flush filters only the translation cache, never the queue). -/
theorem devPending_find_of_devWrite {dom : Ctx → Domain} {run : Run} {w j : Nat} {c2 : Ctx} {v2 : Cap}
    {E2 : Event} {l : Loc} (hrw : run[w]? = some (.devWrite c2 v2 E2)) (hl2 : E2.loc = l)
    (hwj : w < j) (hjlen : j ≤ run.length)
    (hno : ∀ k, w < k → k < j → run[k]? ≠ some (.drainDev l) ∧ run[k]? ≠ some .crash)
    (hlatest : ∀ k, w < k → k < j → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l) :
    ((State.empty dom dR).after (run.take j)).devPending.find? (fun p => p.2.2.loc = l) =
      some (c2, v2, E2) := by
  have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
  have hle : ∀ m, w + 1 ≤ m → m ≤ j →
      (∀ k, w < k → k < m → run[k]? ≠ some (.drainDev l) ∧ run[k]? ≠ some .crash) →
      (∀ k, w < k → k < m → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l) →
      ((State.empty dom dR).after (run.take m)).devPending.find? (fun p => p.2.2.loc = l) =
        some (c2, v2, E2) := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _ _ _
      have hrw' : run[w] = .devWrite c2 v2 E2 :=
        Option.some.inj ((List.getElem?_eq_getElem hwlen).symm.trans hrw)
      rw [after_succ _ run hwlen, hrw']
      change ((c2, v2, E2) :: ((State.empty dom dR).after (run.take w)).devPending).find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2)
      rw [List.find?_cons, decide_eq_true hl2]
    | succ m hm1 ih =>
      intro hmj hno hlatest
      have hfind := ih (by omega) (fun k hk1 hk2 => hno k hk1 (by omega))
        (fun k hk1 hk2 => hlatest k hk1 (by omega))
      have hmlen : m < run.length := by omega
      rw [after_succ _ run hmlen]
      revert hfind
      generalize hstep : run[m] = st
      intro hfind
      cases st with
      | drainDev l0 =>
        by_cases hl0 : l0 = l
        · subst hl0
          exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hno m (by omega) (by omega)).1
        · change (((State.empty dom dR).after (run.take m)).devPending.filter
              (fun p => p.2.2.loc ≠ l0)).find? (fun p => p.2.2.loc = l) = some (c2, v2, E2)
          have hfind0 : ∀ P : List (Ctx × Cap × Event),
              (P.filter (fun p => p.2.2.loc ≠ l0)).find? (fun p => p.2.2.loc = l) =
                P.find? (fun p => p.2.2.loc = l) := by
            intro P
            induction P with
            | nil => rfl
            | cons x xs ihx =>
              by_cases hx : x.2.2.loc = l
              · by_cases hx0 : x.2.2.loc = l0
                · exact (hl0 (hx0.symm.trans hx)).elim
                · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons,
                    decide_eq_true hx]
              · by_cases hx0 : x.2.2.loc = l0
                · rw [List.filter_cons, decide_eq_false (fun h => h hx0), if_neg Bool.false_ne_true,
                    List.find?_cons, decide_eq_false hx, ihx]
                · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons,
                    decide_eq_false hx, ihx]
          rw [hfind0]
          exact hfind
      | crash =>
        exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hno m (by omega) (by omega)).2
      | devWrite c3 v3 E3 =>
        change (((c3, v3, E3) :: ((State.empty dom dR).after (run.take m)).devPending)).find?
          (fun p => p.2.2.loc = l) = some (c2, v2, E2)
        rw [List.find?_cons]
        have hne : E3.loc ≠ l := hlatest m (by omega) (by omega) c3 v3 E3
          (by rw [List.getElem?_eq_getElem hmlen, hstep])
        simp only [decide_eq_false hne, ↓reduceIte]
        exact hfind
      | _ => exact hfind
  exact hle j (by omega) (Nat.le_refl j) hno hlatest
end Gabbro.Core.AB
