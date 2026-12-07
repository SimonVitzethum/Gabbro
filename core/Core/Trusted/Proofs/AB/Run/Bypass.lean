module

public import Core.Trusted.Proofs.AB.Run.Time
public import Core.Trusted.Proofs.AB.Sim.EmitT
public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Read.Held
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.AB.Runtime.Cover

/-
  What a load of A may see when it runs past the context's own newer stores is what B lets it see: every entry
  A keeps for the bypass names an update of its word by the context earlier in the start, the value the word held
  just before it, with no crash since and, unless a fence of the context came after it, no such fence; the
  reading counts that update as a write or a zeroing of the word by the context, and the value as one a read
  there may see.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Step `j` of the run is an update of the word `l` by context `c`: a write, an allocation that zeroes it, or an
    erasure of a cell that covers it. -/
def OwnUpdate (dom : Ctx → Domain) (run : Run) (j : Nat) (c : Ctx) (l : Loc) : Prop :=
  (∃ via ev a d, run[j]? = some (.access c via ev a d) ∧ ev.kind.writes = true ∧ ev.loc = l) ∨
  (∃ base size label kind purpose dur layout exec,
    run[j]? = some (.alloc c base size label kind purpose dur layout exec) ∧
    ((State.empty dom dR).after (run.take j)).keeps c base size label kind exec = false ∧ base ≤ l ∧
      l < base + size) ∨
  (∃ via, run[j]? = some (.erase c via) ∧ via.loc ≤ l ∧
    l < via.loc + capSize ((State.empty dom dR).after (run.take j)) via)

theorem readStep_fence {s : State} {evs : List Ev} {r : Step} {c : Ctx} {o : Order}
    (hr : readStep s evs r = .fence c o) : r = .fence c o := by
  cases r with
  | fence => cases hr; rfl
  | _ => cases hr

/-- Every entry A keeps for the bypass names an update of its word by its context since the start, the value
    the word held just before it, no crash since, and no fence of the context since unless one is recorded. -/
theorem bypass_since (dom : Ctx → Domain) (run : Run) :
    ∀ n, n ≤ run.length → ∀ p ∈ ((State.empty dom dR).after (run.take n)).bypass,
      ∃ j, j < n ∧ OwnUpdate (dR := dR) dom run j p.1 p.2.1 ∧
        p.2.2.1 = ((State.empty dom dR).after (run.take j)).word p.2.1 ∧
        (∀ m, j < m → m < n → run[m]? ≠ some .crash) ∧
        (p.2.2.2 = false → ∀ m o, j < m → m < n → run[m]? ≠ some (.fence p.1 o)) := by
  intro n
  induction n with
  | zero => intro _ p hp; cases hp
  | succ n ih =>
    intro hn p hp
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at hp
    have hget : run[n]? = some run[n] := List.getElem?_eq_getElem hnl
    have extend : ∀ q ∈ ((State.empty dom dR).after (run.take n)).bypass, run[n] ≠ .crash →
        (∀ o, run[n] ≠ .fence q.1 o) →
        ∃ j, j < n + 1 ∧ OwnUpdate (dR := dR) dom run j q.1 q.2.1 ∧
          q.2.2.1 = ((State.empty dom dR).after (run.take j)).word q.2.1 ∧
          (∀ m, j < m → m < n + 1 → run[m]? ≠ some .crash) ∧
          (q.2.2.2 = false → ∀ m o, j < m → m < n + 1 → run[m]? ≠ some (.fence q.1 o)) := by
      intro q hq hnc hnf
      obtain ⟨j, hj, hown, hval, hcr, hfe⟩ := ih (by omega) q hq
      refine ⟨j, by omega, hown, hval, fun m h1 h2 hm => ?_, fun hf m o h1 h2 hm => ?_⟩
      · rcases Nat.lt_or_ge m n with h | h
        · exact hcr m h1 h hm
        · have hmn : m = n := by omega
          subst hmn
          rw [hget] at hm
          exact hnc (Option.some.inj hm)
      · rcases Nat.lt_or_ge m n with h | h
        · exact hfe hf m o h1 h hm
        · have hmn : m = n := by omega
          subst hmn
          rw [hget] at hm
          exact hnf o (Option.some.inj hm)
    have here : ∀ (q : Ctx × Loc × Nat × Bool), OwnUpdate (dR := dR) dom run n q.1 q.2.1 →
        q.2.2.1 = ((State.empty dom dR).after (run.take n)).word q.2.1 →
        ∃ j, j < n + 1 ∧ OwnUpdate (dR := dR) dom run j q.1 q.2.1 ∧
          q.2.2.1 = ((State.empty dom dR).after (run.take j)).word q.2.1 ∧
          (∀ m, j < m → m < n + 1 → run[m]? ≠ some .crash) ∧
          (q.2.2.2 = false → ∀ m o, j < m → m < n + 1 → run[m]? ≠ some (.fence q.1 o)) :=
      fun q hown hval => ⟨n, Nat.lt_succ_self n, hown, hval, fun m h1 h2 => absurd h2 (by omega),
        fun _ m o h1 h2 => absurd h2 (by omega)⟩
    revert hp
    generalize hr : run[n] = st
    intro hp
    rw [hr] at hget
    cases st with
    | access c via ev a d =>
      by_cases hw : ev.kind.writes = true
      · have hp' : p ∈ (c, ev.loc, ((State.empty dom dR).after (run.take n)).word ev.loc, false) ::
            ((State.empty dom dR).after (run.take n)).bypass := by
          have h' : (Step.apply ((State.empty dom dR).after (run.take n)) (.access c via ev a d)).bypass =
              (c, ev.loc, ((State.empty dom dR).after (run.take n)).word ev.loc, false) ::
                ((State.empty dom dR).after (run.take n)).bypass := by
            show (if ev.kind.writes then _ else _) = _
            rw [if_pos hw]
          rw [h'] at hp
          exact hp
        rcases List.mem_cons.mp hp' with rfl | hq
        · exact here _ (Or.inl ⟨via, ev, a, d, hget, hw, rfl⟩) rfl
        · exact extend p hq (fun h => by rw [hr] at h; cases h) (fun o h => by rw [hr] at h; cases h)
      · have hp' : p ∈ ((State.empty dom dR).after (run.take n)).bypass := by
          have h' : (Step.apply ((State.empty dom dR).after (run.take n)) (.access c via ev a d)).bypass =
              ((State.empty dom dR).after (run.take n)).bypass := by
            show (if ev.kind.writes then _ else _) = _
            rw [if_neg hw]
          rw [h'] at hp
          exact hp
        exact extend p hp' (fun h => by rw [hr] at h; cases h) (fun o h => by rw [hr] at h; cases h)
    | alloc c base size label kind purpose dur layout exec =>
      by_cases hk : ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec = true
      · have hp' : p ∈ ((State.empty dom dR).after (run.take n)).bypass := by
          have h' : (Step.apply ((State.empty dom dR).after (run.take n))
              (.alloc c base size label kind purpose dur layout exec)).bypass =
              ((State.empty dom dR).after (run.take n)).bypass := by
            show (if ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec then _ else _) = _
            rw [if_pos hk]
          rw [h'] at hp
          exact hp
        exact extend p hp' (fun h => by rw [hr] at h; cases h) (fun o h => by rw [hr] at h; cases h)
      · have hk' : ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec = false := by
          cases h : ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec with
          | false => rfl
          | true => exact absurd h hk
        have hp' : p ∈ (List.range size).map (fun k => (c, base + k,
            ((State.empty dom dR).after (run.take n)).word (base + k), false)) ++
            ((State.empty dom dR).after (run.take n)).bypass := by
          have h' : (Step.apply ((State.empty dom dR).after (run.take n))
              (.alloc c base size label kind purpose dur layout exec)).bypass =
              (List.range size).map (fun k => (c, base + k,
                ((State.empty dom dR).after (run.take n)).word (base + k), false)) ++
                ((State.empty dom dR).after (run.take n)).bypass := by
            show (if ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec then _ else _) = _
            rw [if_neg hk]
          rw [h'] at hp
          exact hp
        rcases List.mem_append.mp hp' with hm | hq
        · obtain ⟨k, hkr, rfl⟩ := List.mem_map.mp hm
          have hks := List.mem_range.mp hkr
          exact here _ (Or.inr (Or.inl ⟨base, size, label, kind, purpose, dur, layout, exec, hget, hk',
            by show base ≤ base + k; omega, by show base + k < base + size; omega⟩)) rfl
        · exact extend p hq (fun h => by rw [hr] at h; cases h) (fun o h => by rw [hr] at h; cases h)
    | erase c via =>
      have hp' : p ∈ (List.range (capSize ((State.empty dom dR).after (run.take n)) via)).map (fun k =>
          (c, via.loc + k, ((State.empty dom dR).after (run.take n)).word (via.loc + k), false)) ++
          ((State.empty dom dR).after (run.take n)).bypass := hp
      rcases List.mem_append.mp hp' with hm | hq
      · obtain ⟨k, hkr, rfl⟩ := List.mem_map.mp hm
        have hks := List.mem_range.mp hkr
        exact here _ (Or.inr (Or.inr ⟨via, hget, Nat.le_add_right _ _, Nat.add_lt_add_left hks _⟩)) rfl
      · exact extend p hq (fun h => by rw [hr] at h; cases h) (fun o h => by rw [hr] at h; cases h)
    | fence c o =>
      have hp' : p ∈ ((State.empty dom dR).after (run.take n)).bypass.map fun q =>
          if q.1 = c then (q.1, q.2.1, q.2.2.1, true) else q := hp
      obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp'
      by_cases hqc : q.1 = c
      · rw [if_pos hqc] at hpq
        subst hpq
        obtain ⟨j, hj, hown, hval, hcr, _⟩ := ih (by omega) q hq
        refine ⟨j, by omega, hown, hval, fun m h1 h2 hm => ?_, fun h => by cases h⟩
        rcases Nat.lt_or_ge m n with h | h
        · exact hcr m h1 h hm
        · have hmn : m = n := by omega
          subst hmn
          rw [hget] at hm
          cases hm
      · rw [if_neg hqc] at hpq
        subst hpq
        exact extend q hq (fun h => by rw [hr] at h; cases h)
          (fun o' h => by rw [hr] at h; cases h; exact hqc rfl)
    | crash => cases hp
    | _ =>
      exact extend p hp (fun h => by rw [hr] at h; cases h) (fun o h => by rw [hr] at h; cases h)

/-- The reading counts an update of a word by a context as a write or a zeroing of the word, by an event of
    that context. -/
theorem ownUpdate_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {j : Nat} {c : Ctx} {l : Loc} (hj : j < run.length) (h : OwnUpdate (dR := dR) dom run j c l) :
    ((readX dom dR run).WritesAt j l ∨ (readX dom dR run).Zeroes j l) ∧
      ∃ e, (readX dom dR run).event j = some e ∧ e.ctx = c := by
  have hfa := allSteps_at hR.guar.faithful hj
  have hjs : run[j]? = some run[j] := List.getElem?_eq_getElem hj
  have hctx : ∃ e, (readX dom dR run).event j = some e ∧ e.ctx = run[j].ctx :=
    ⟨_, reading_at_step hjs, readStep_ctx hfa⟩
  have hsplit : readRun (State.empty dom dR) [] (run.take (j + 1)) =
      readRun (State.empty dom dR) [] (run.take j) ++
        [readStep ((State.empty dom dR).after (run.take j)) (readRun (State.empty dom dR) [] (run.take j)) run[j]] := by
    rw [take_succ_get hj, readRun_snoc]
  have hlenj := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hj)
  have hpre : ∀ i, i < (readRun (State.empty dom dR) [] (run.take (j + 1))).length →
      (readRun (State.empty dom dR) [] run)[i]? = (readRun (State.empty dom dR) [] (run.take (j + 1)))[i]? := by
    intro i hi
    rw [readRun_take_length _ run (by omega)] at hi
    exact reading_get_prefix _ run hi (by omega)
  have hju : j < (readRun (State.empty dom dR) [] (run.take (j + 1))).length := by
    rw [readRun_take_length _ run (by omega)]
    omega
  have hlast : (readRun (State.empty dom dR) [] (run.take (j + 1)))[j]? =
      some (readStep ((State.empty dom dR).after (run.take j)) (readRun (State.empty dom dR) [] (run.take j)) run[j]) := by
    rw [hsplit, List.getElem?_append_right (Nat.le_of_eq hlenj), hlenj, Nat.sub_self]
    rfl
  rcases h with ⟨via, ev, a, d, hr, hw', hl⟩ | ⟨base, size, label, kind, purpose, dur, layout, exec, hr, hk, h1, h2⟩ |
    ⟨via, hr, h1, h2⟩
  · rw [hjs] at hr
    have hr' := Option.some.inj hr
    have hev := reading_at_step (s₀ := State.empty dom dR) hjs
    rw [hr'] at hev
    refine ⟨Or.inl ⟨_, _, _, _, hev, hw', hl⟩, ?_⟩
    obtain ⟨e, he, hc⟩ := hctx
    exact ⟨e, he, by rw [hc, hr']; rfl⟩
  · rw [hjs] at hr
    have hr' := Option.some.inj hr
    refine ⟨Or.inr (zeroes_of_in (R := readRun (State.empty dom dR) [] run) hpre hju ?_ ?_), ?_⟩
    · rw [hlast, hr']
      show (decide (base ≤ l) && decide (l < base + size)) = true
      rw [decide_eq_true h1, decide_eq_true h2]
      rfl
    · have hv := (vis_run dom run hR.guar.memorySafe j (Nat.le_of_lt hj)).1
      have hka := keepsIn_alloc hv.labels c base size label kind purpose dur layout exec
      rw [empty_after_durRegion, hlenj] at hka
      rw [hsplit, hr', hka, hk]
    · obtain ⟨e, he, hc⟩ := hctx
      exact ⟨e, he, by rw [hc, hr']; rfl⟩
  · rw [hjs] at hr
    have hr' := Option.some.inj hr
    have hms' := allSteps_at hR.guar.memorySafe hj
    rw [hr'] at hms'
    have hcs := cellSize_usable dom run (Nat.le_of_lt hj) hms'.1
    refine ⟨Or.inr (zeroes_of_in (R := readRun (State.empty dom dR) [] run) hpre hju ?_ ?_), ?_⟩
    · have hcs' : cellSizeIn (readRun (State.empty dom dR) [] (run.take j) ++
          [readStep ((State.empty dom dR).after (run.take j)) (readRun (State.empty dom dR) [] (run.take j))
            (.erase c via)]) (toHandle via) = some (capSize ((State.empty dom dR).after (run.take j)) via) := by
        unfold cellSizeIn at hcs ⊢
        rw [List.findSome?_append, hcs]
        rfl
      rw [hlast, hr']
      show coversIn (readRun (State.empty dom dR) [] (run.take (j + 1))) (toHandle via) l = true
      unfold coversIn
      rw [hsplit, hr', hcs']
      show (decide (via.loc ≤ l) && decide (l < via.loc + capSize _ via)) = true
      rw [decide_eq_true h1, decide_eq_true h2]
      rfl
    · apply keepsIn_none_of
      rw [hlast, hr']
      rfl
    · obtain ⟨e, he, hc⟩ := hctx
      exact ⟨e, he, by rw [hc, hr']; rfl⟩

/-- The value a word of A holds before a step is one a read of the reading may see there. -/
theorem mayHold_word {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {j : Nat} (hj : j < run.length) (l : Loc) :
    (readX dom dR run).MayHoldBefore j l (((State.empty dom dR).after (run.take j)).word l) := by
  have hms := hR.guar.memorySafe
  have hfwd := hR.hb
  have hfresh := reading_freshGen (dR := dR) (State.empty dom dR) run dom
  have hpre := prefix_get (dR := dR) (dom' := dom) hj
  have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hj)
  obtain ⟨hv, hcov⟩ := vis_run dom run hms j (Nat.le_of_lt hj)
  have hword := hv.word l
  rw [empty_after_durRegion] at hword
  have hjR : ((readRun (State.empty dom dR) [] run)[(readRun (State.empty dom dR) [] (run.take j)).length]?).isSome =
      true := by
    rw [hlen]
    exact isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil, Nat.zero_add]; exact hj)
  rw [hword]
  cases hvu : visibleUpdate dR (readRun (State.empty dom dR) [] (run.take j)) l with
  | none =>
    refine Or.inr ⟨rfl, fun u hu huj hsure => ?_⟩
    rw [visibleUpdate_eq] at hvu
    have hnone := lastWhere_none hvu
    have huj' := hfwd u j huj
    have hul : u < (readRun (State.empty dom dR) [] (run.take j)).length := by rw [hlen]; exact huj'
    rw [← hlen] at hsure
    have hsv := survivesIn_of_surely hpre hfwd hfresh hcov hul hjR hsure
    have hup := updates_to_in hpre hfresh hcov hul hu
    have := hnone u hul
    rw [hup, hsv] at this
    cases this
  | some w =>
    rw [visibleUpdate_eq] at hvu
    obtain ⟨hwl, hP, hmax⟩ := lastWhere_some hvu
    rw [Bool.and_eq_true] at hP
    obtain ⟨hE, hS⟩ := hP
    have hE' := hE
    unfold effIn at hE'
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hE'
    have hkw := hE'.2
    have hcoh : ∀ u', (readX dom dR run).Updates u' l → Hb (readX dom dR run) w u' → Hb (readX dom dR run) u' j →
        ¬ (readX dom dR run).SurelySurvives u' l j := by
      intro u hu hwu huj hsure
      have hwu' := hfwd w u hwu
      have huj' := hfwd u j huj
      have hul : u < (readRun (State.empty dom dR) [] (run.take j)).length := by rw [hlen]; exact huj'
      rw [← hlen] at hsure
      have hsv := survivesIn_of_surely hpre hfwd hfresh hcov hul hjR hsure
      have hup := updates_to_in hpre hfresh hcov hul hu
      have := hmax u hwu' hul
      rw [hup, hsv] at this
      cases this
    have hsurv := survives_of_in hpre hfwd hlen.symm hS hkw
    have hwj : w < j := by rw [hlen] at hwl; exact hwl
    have hx := hpre w hwl
    cases hev : (readRun (State.empty dom dR) [] (run.take j))[w]? with
    | none =>
      have h1 := hE'.1
      rw [hev] at h1
      cases h1
    | some e =>
      have hE1 := hE'.1
      rw [hev] at hE1 hx
      cases e with
      | access h' e' a' d' =>
        have hU : (e'.kind.writes && decide (e'.loc = l)) = true := hE1
        rw [Bool.and_eq_true, decide_eq_true_eq] at hU
        refine Or.inl ⟨w, Or.inl ⟨h', e', a', d', hx, hU.1, hU.2⟩, hwj, Or.inl ⟨h', e', a', d', hx, ?_⟩, hsurv, hcoh⟩
        simp only [valueIn, hev]
      | fault l' v =>
        have hl : l' = l := by
          have h1 := hE1
          change (false || decide (l' = l)) = true at h1
          rw [Bool.false_or, decide_eq_true_eq] at h1
          exact h1
        rw [hl] at hx
        refine Or.inl ⟨w, Or.inr (Or.inr ⟨v, hx⟩), hwj, Or.inr (Or.inr ⟨l, ?_⟩), hsurv, hcoh⟩
        simp only [valueIn, hev]
        exact hx
      | _ =>
        have h1 := hE1
        simp only [updatesIn, setsIn, faultsIn, Bool.or_false] at h1
        have hz := zeroes_of_in (R := readRun (State.empty dom dR) [] run) (dom := dom) hpre hwl
          (by rw [hev]; exact h1) hkw
        refine Or.inl ⟨w, Or.inr (Or.inl hz), hwj, Or.inr (Or.inl ⟨?_, ?_⟩), hsurv, hcoh⟩
        · rcases hz with ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, he, _⟩ | ⟨c, h, he, _⟩
          · exact Or.inl ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, he⟩
          · exact Or.inr ⟨c, h, he⟩
        · simp only [valueIn, hev]

end Gabbro.Core.AB
