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

theorem apply_cells_gen {base : Loc} (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (h : ∀ sz, r.allocExtent ≠ some (base, sz)) :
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
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

/-- The cell at a base has the generation its last allocation there gave it. -/
theorem gen_last_alloc {dom : Ctx → Domain} {run : Run} {a : Nat} {base : Loc} {asz : Nat}
    (ha : (run[a]?).bind Step.allocExtent = some (base, asz))
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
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
      apply_cells_gen _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem hn))
        (fun sz he => hno (a + 1 + d) (by omega) (by omega) sz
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
    show setsIn evs l (some (readStep s evs' (Step.alloc c base size label kind purpose dur layout exec shp))) = false
    simp only [readStep, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false, Bool.false_or]
    exact h
  | erase c via =>
    have hnle : ¬ via.loc ≤ l := fun hle => by
      have h' : decide (via.loc ≤ l) = false := h
      rw [decide_eq_true hle] at h'
      cases h'
    show setsIn evs l (some (readStep s evs' (Step.erase c via))) = false
    simp only [readStep, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false, Bool.false_or]
    unfold coversIn
    cases cellSizeIn evs (toHandle via) with
    | none => rfl
    | some size =>
      show (decide (via.loc ≤ l) && decide (l < via.loc + size)) = false
      rw [decide_eq_false hnle]
      rfl
  | fault l' v =>
    show setsIn evs l (some (Ev.fault l' v)) = false
    simp only [setsIn, faultsIn, undWritesIn, zeroesIn, Bool.or_false, Bool.false_or]
    exact h
  | undWrite l' v =>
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
  have hg := gen_last_alloc (dR := dR) (dom := dom) ha (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (a + 1)) (by omega) (fun k k1 k2 => hno k k1 (by omega))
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
