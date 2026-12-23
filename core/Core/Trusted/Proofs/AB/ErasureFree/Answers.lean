module

public import Core.Trusted.Proofs.AB.ErasureFree.Stays

/-
  Who answers for a secret write. A keeps a record of every write of secret data, with the domain that wrote; a crash
  hands the record of a durable word to the owner of the cell it was written into. B reads the same domain off its
  events. So after a crash the owner alone answers, and it answers for every write into its cell, in every order of
  re-creation, handles and switches: at each switch out of its domain the word was zeroed since, or the cell stays there
  or is left as nobody's durable cell.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A step keeps a record of a secret write unless it erases a cell covering the written word, creates
    a cell covering the word without keeping its contents, or faults zero to the word. A crash drops the record of a
    word outside the durable region and hands every other to the owner of its cell. -/
theorem apply_secret_keep (s : State) (r : Step) {x : Domain × Loc × Loc × Nat} (h : x ∈ s.secretWrites) :
    (x ∈ (Step.apply s r).secretWrites ∧ r ≠ .crash ∧ r ≠ .crashWarm) ∨
      (∃ cz e, r = .erase cz e ∧ e.loc ≤ x.2.1 ∧ x.2.1 < e.loc + (s.cells e.loc).elim 1 Cell.size) ∨
      (∃ c b sz lb kd p du ly ex shp, r = .alloc c b sz lb kd p du ly ex shp ∧
        s.keeps c b sz lb kd ex = false ∧ b ≤ x.2.1 ∧ x.2.1 < b + sz) ∨
      (∃ l, r = .fault l 0 ∧ l = x.2.1) ∨
      ((r = .crash ∨ r = .crashWarm) ∧ (s.inDurable x.2.1 = false ∨
        ((s.cells x.2.2.1).elim x.1 Cell.owner, x.2) ∈ (Step.apply s r).secretWrites)) ∨
      (∃ snap, r = .restore snap) := by
  cases r with
  | access c via ev a dur =>
    refine Or.inl ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
    show x ∈ (if _ then _ else s.secretWrites)
    split
    · exact List.mem_cons_of_mem _ h
    · exact h
  | erase cz e =>
    by_cases hm : e.loc ≤ x.2.1 ∧ x.2.1 < e.loc + (s.cells e.loc).elim 1 Cell.size
    · exact Or.inr (Or.inl ⟨cz, e, rfl, hm.1, hm.2⟩)
    · refine Or.inl ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
      refine List.mem_filter.mpr ⟨h, ?_⟩
      show (!decide (e.loc ≤ x.2.1 ∧ x.2.1 < e.loc + (s.cells e.loc).elim 1 Cell.size)) = true
      rw [decide_eq_false hm]
      rfl
  | alloc c b sz lb kd p du ly ex shp =>
    by_cases hm : b ≤ x.2.1 ∧ x.2.1 < b + sz
    · by_cases hk : s.keeps c b sz lb kd ex = false
      · exact Or.inr (Or.inr (Or.inl ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, rfl, hk, hm.1, hm.2⟩))
      · refine Or.inl ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
        have hkt : s.keeps c b sz lb kd ex = true := by
          cases hkeeps : s.keeps c b sz lb kd ex with
          | false => exact absurd hkeeps hk
          | true => rfl
        refine List.mem_filter.mpr ⟨h, ?_⟩
        show (s.keeps c b sz lb kd ex || !decide (b ≤ x.2.1 ∧ x.2.1 < b + sz)) = true
        rw [hkt]
        rfl
    · refine Or.inl ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
      refine List.mem_filter.mpr ⟨h, ?_⟩
      show (s.keeps c b sz lb kd ex || !decide (b ≤ x.2.1 ∧ x.2.1 < b + sz)) = true
      rw [decide_eq_false hm]
      cases s.keeps c b sz lb kd ex <;> rfl
  | fault l v =>
    by_cases hv : v = 0 ∧ l = x.2.1
    · obtain ⟨rfl, hl⟩ := hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl, hl⟩)))
    · refine Or.inl ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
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
    | true =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (List.mem_map_of_mem (f := fun w =>
        ((s.cells w.2.2.1).elim w.1 Cell.owner, w.2)) (List.mem_filter.mpr ⟨h, hd⟩))⟩))))
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))))
  | crashWarm =>
    cases hd : s.inDurable x.2.1 with
    | true =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inr (List.mem_map_of_mem (f := fun w =>
        ((s.cells w.2.2.1).elim w.1 Cell.owner, w.2)) (List.mem_filter.mpr ⟨h, hd⟩))⟩))))
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))))
  | devWrite c via ev =>
    refine Or.inl ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
    show x ∈ (if decide (0 < ev.label) then _ else s.secretWrites)
    split
    · exact List.mem_cons_of_mem _ h
    · exact h
  | restore snap => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨snap, rfl⟩))))
  | _ => exact Or.inl ⟨h, (by intro h; cases h), (by intro h; cases h)⟩

/-- The domain `d'` a record made before step `m` of a write by the domain `d0` into the cell at `b` stands for at step
    `j`: `d0` itself without a crash between, the owner of the cell at the last crash else. -/
def Answers (init : State) (run : Run) (m j : Nat) (d0 : Domain) (b : Loc) (d' : Domain) : Prop :=
  (d' = d0 ∧ ∀ k, m ≤ k → k < j → ¬ (run[k]? = some .crash ∨ run[k]? = some .crashWarm)) ∨
  ∃ k dp, m ≤ k ∧ k < j ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm) ∧
    (∀ u, k < u → u < j → ¬ (run[u]? = some .crash ∨ run[u]? = some .crashWarm)) ∧
    d' = ((init.after (run.take k)).cells b).elim dp Cell.owner

theorem Answers.mono {init : State} {run : Run} {m j j' : Nat} {d0 d' : Domain} {b : Loc}
    (h : Answers init run m j d0 b d') (hj : j ≤ j')
    (hno : ∀ k, j ≤ k → k < j' → ¬ (run[k]? = some .crash ∨ run[k]? = some .crashWarm)) :
    Answers init run m j' d0 b d' := by
  rcases h with ⟨h1, h2⟩ | ⟨k, dp, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1, fun k hk1 hk2 => if hk : k < j then h2 k hk1 hk else hno k (by omega) hk2⟩
  · exact Or.inr ⟨k, dp, h1, by omega, h3,
      fun u hu1 hu2 => if hu : u < j then h4 u hu1 hu else hno u (by omega) hu2, h5⟩

/-- A record of a secret write stays until the word is zeroed or a crash comes outside the durable region, and stands
    for the domain that answers for the write. -/
theorem secret_follows {init : State} {run : Run} {x : Domain × Loc × Loc × Nat} {m : Nat}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ d, m + d ≤ run.length → x ∈ (init.after (run.take m)).secretWrites →
      (∀ k, m ≤ k → k < m + d → ∀ cz e, run[k]? = some (.erase cz e) → e.loc ≤ x.2.1 →
        x.2.1 < e.loc + ((init.after (run.take k)).cells e.loc).elim 1 Cell.size → False) →
      (∀ k, m ≤ k → k < m + d → ∀ c b sz lb kd p du ly ex shp, run[k]? = some (.alloc c b sz lb kd p du ly ex shp) →
        (init.after (run.take k)).keeps c b sz lb kd ex = false → b ≤ x.2.1 → x.2.1 < b + sz → False) →
      (∀ k, m ≤ k → k < m + d → ∀ l, run[k]? = some (.fault l 0) → l = x.2.1 → False) →
      (∀ k, m ≤ k → k < m + d → (run[k]? = some .crash ∨ run[k]? = some .crashWarm) →
        (init.after (run.take k)).inDurable x.2.1 = false → False) →
      ∃ d', (d', x.2) ∈ (init.after (run.take (m + d))).secretWrites ∧
        Answers init run m (m + d) x.1 x.2.2.1 d' := by
  intro d
  induction d with
  | zero => exact fun _ h _ _ _ _ => ⟨x.1, h, Or.inl ⟨rfl, fun k h1 h2 => by omega⟩⟩
  | succ d ih =>
    intro hd h hno hnoa hnof hnc
    have hk : m + d < run.length := by omega
    have hget : run[m + d]? = some run[m + d] := List.getElem?_eq_getElem hk
    obtain ⟨d1, h1, h2⟩ := ih (by omega) h (fun k h1 h2 => hno k h1 (by omega)) (fun k h1 h2 => hnoa k h1 (by omega))
      (fun k h1 h2 => hnof k h1 (by omega)) (fun k h1 h2 => hnc k h1 (by omega))
    rw [show m + (d + 1) = m + d + 1 from rfl, after_succ _ run hk]
    rcases apply_secret_keep _ run[m + d] h1 with
      ⟨h', hn1, hn2⟩ | ⟨cz, e, he, h3, h4⟩ | ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, he, hkeep, h3, h4⟩ |
      ⟨l, he, hl⟩ | ⟨he, hd'⟩ | ⟨snap, he⟩
    · refine ⟨d1, h', h2.mono (Nat.le_succ _) fun k hk1 hk2 => ?_⟩
      obtain rfl : k = m + d := by omega
      rw [hget]
      exact fun h => h.elim (fun h => hn1 (Option.some.inj h)) fun h => hn2 (Option.some.inj h)
    · exact (hno (m + d) (by omega) (by omega) cz e (hget.trans (congrArg some he)) h3 h4).elim
    · exact (hnoa (m + d) (by omega) (by omega) c b sz lb kd p du ly ex shp (hget.trans (congrArg some he)) hkeep h3
        h4).elim
    · exact (hnof (m + d) (by omega) (by omega) l (hget.trans (congrArg some he)) hl).elim
    · have hc : run[m + d]? = some .crash ∨ run[m + d]? = some .crashWarm :=
        he.imp (fun h => hget.trans (congrArg some h)) fun h => hget.trans (congrArg some h)
      rcases hd' with hd' | hd'
      · exact (hnc (m + d) (by omega) (by omega) hc hd').elim
      · exact ⟨_, hd', Or.inr ⟨m + d, d1, by omega, by omega, hc, fun u h1 h2 => by omega, rfl⟩⟩
    · exact (hres snap (he ▸ List.getElem_mem hk)).elim

/-- Only a creation sets the owner of the cell at a base. -/
theorem apply_cells_owner {base : Loc} (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap)
    (h : ∀ sz, r.allocExtent ≠ some (base, sz)) :
    ((Step.apply s r).cells base).map Cell.owner = (s.cells base).map Cell.owner := by
  cases r with
  | alloc c b size label kind purpose dur layout exec shp =>
    have hne : base ≠ b := fun he => h size (by rw [he]; rfl)
    show ((if base = b then _ else s.cells base).map Cell.owner) = _
    rw [if_neg hne]
  | allocFresh c b size label kind purpose dur layout exec shp content =>
    have hne : base ≠ b := fun he => h size (by rw [he]; rfl)
    show ((if base = b then _ else s.cells base).map Cell.owner) = _
    rw [if_neg hne]
  | free c via dur shp =>
    show ((if base = via.loc then _ else s.cells base).map Cell.owner) = _
    split
    · next he =>
      rw [he]
      cases s.cells via.loc <;> rfl
    · rfl
  | quarantine c via =>
    show ((if base = via.loc then _ else s.cells base).map Cell.owner) = _
    split
    · next he =>
      rw [he]
      cases s.cells via.loc <;> rfl
    · rfl
  | revoke c via =>
    show ((if base = via.loc then _ else s.cells base).map Cell.owner) = _
    split
    · next he =>
      rw [he]
      cases s.cells via.loc <;> rfl
    · rfl
  | crash =>
    show ((s.cells base).map fun (cell : Cell) => { cell with state := .freed }).map Cell.owner = _
    cases s.cells base <;> rfl
  | crashWarm =>
    show ((s.cells base).map fun (cell : Cell) => { cell with state := .freed }).map Cell.owner = _
    cases s.cells base <;> rfl
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

/-- The cell at a base has the owner its youngest creation in the reading names. -/
theorem owner_created {dom : Ctx → Domain} {run : Run} (hres : ∀ snap : Snap, Step.restore snap ∉ run)
    {n base size gen d label : Nat} {kind : CellKind} {purpose : Nat}
    (hn : (readX dom dR ua run).Created n base size gen d label kind purpose) :
    ∀ e, n + 1 + e ≤ run.length → (∀ u size' gen' o l kd p, n < u → u < n + 1 + e →
      ¬ (readX dom dR ua run).Created u base size' gen' o l kd p) →
      (((State.empty dom dR).after (run.take (n + 1 + e))).cells base).map Cell.owner = some d := by
  intro e
  induction e with
  | zero =>
    intro hl _
    have hnl : n < run.length := by omega
    rw [show n + 1 + 0 = n + 1 from rfl, after_succ _ run hnl]
    rcases hn with ⟨c0, du0, ly0, shp0, h⟩ | ⟨c0, du0, ly0, shp0, ct, h⟩
    · obtain ⟨_, _, _, h, -, ho⟩ := run_alloc_of h
      rw [List.getElem?_eq_getElem hnl] at h
      rw [Option.some.inj h, ho]
      show ((if base = base then _ else _ : Option Cell).map Cell.owner) = _
      rw [if_pos rfl]
      rfl
    · obtain ⟨_, _, _, _, h, -, ho⟩ := run_allocFresh_of h
      rw [List.getElem?_eq_getElem hnl] at h
      rw [Option.some.inj h, ho]
      show ((if base = base then _ else _ : Option Cell).map Cell.owner) = _
      rw [if_pos rfl]
      rfl
  | succ e ih =>
    intro hl hno
    have hnl : n + 1 + e < run.length := by omega
    have hget : run[n + 1 + e]? = some run[n + 1 + e] := List.getElem?_eq_getElem hnl
    rw [show n + 1 + (e + 1) = n + 1 + e + 1 from rfl, after_succ _ run hnl,
      apply_cells_owner _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) fun sz he => ?_]
    · exact ih (by omega) fun u size' gen' o l kd p h1 h2 => hno u size' gen' o l kd p h1 (by omega)
    · revert he hget
      generalize run[n + 1 + e] = r
      intro hget he
      cases r with
      | alloc c b size label kind purpose dur layout exec shp =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact hno (n + 1 + e) _ _ _ _ _ _ (by omega) (by omega) (.inl ⟨_, _, _, _, ev_of_run hget⟩)
      | allocFresh c b size label kind purpose dur layout exec shp content =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact hno (n + 1 + e) _ _ _ _ _ _ (by omega) (by omega) (.inr ⟨_, _, _, _, _, ev_of_run hget⟩)
      | _ => cases he

/-- The domain B reads off its events (`AnswersFor`) is the one A's record stands for. -/
theorem answers_read {dom : Ctx → Domain} {run : Run} (hres : ∀ snap : Snap, Step.restore snap ∉ run) {i : Nat}
    (hi : i ≤ run.length) {w base d0 d : Nat}
    (h : (d0 = d ∧ ∀ k, w < k → k < i → (readX dom dR ua run).event k ≠ some .crash ∧
        (readX dom dR ua run).event k ≠ some .crashWarm) ∨
      ∃ k n size gen label kind purpose,
        ((readX dom dR ua run).event k = some .crash ∨ (readX dom dR ua run).event k = some .crashWarm) ∧ w < k ∧ k < i ∧
        (∀ u, k < u → u < i → (readX dom dR ua run).event u ≠ some .crash ∧
          (readX dom dR ua run).event u ≠ some .crashWarm) ∧
        (readX dom dR ua run).Created n base size gen d label kind purpose ∧ n < k ∧
        ∀ u size' gen' o l kd p, n < u → u < k → ¬ (readX dom dR ua run).Created u base size' gen' o l kd p) :
    ∀ d', Answers (State.empty dom dR) run (w + 1) i d0 base d' → d' = d := by
  have hcr : ∀ k, (run[k]? = some .crash ∨ run[k]? = some .crashWarm) ↔
      ((readX dom dR ua run).event k = some .crash ∨ (readX dom dR ua run).event k = some .crashWarm) := fun k =>
    or_congr (crash_reading (dR := dR) (dom := dom)) (crashWarm_reading (dR := dR) (dom := dom))
  intro d' ha
  rcases h with ⟨hd, hno⟩ | ⟨k, n, size, gen, label, kind, purpose, hk, hwk, hki, hlast, hc, hnk, hy⟩
  · rcases ha with ⟨h1, -⟩ | ⟨k, dp, h1, h2, h3, -, -⟩
    · exact h1.trans hd
    · exact (((hcr k).mp h3).elim (hno k (by omega) h2).1 (hno k (by omega) h2).2).elim
  · rcases ha with ⟨-, h1⟩ | ⟨k', dp, h1, h2, h3, h4, h5⟩
    · exact (h1 k (by omega) hki ((hcr k).mpr hk)).elim
    · have hkk : k' = k := by
        rcases Nat.lt_trichotomy k' k with h | h | h
        · exact (h4 k h hki ((hcr k).mpr hk)).elim
        · exact h
        · exact (((hcr k').mp h3).elim (hlast k' h h2).1 (hlast k' h h2).2).elim
      subst hkk
      have ho := owner_created hres hc (k' - (n + 1)) (by omega) fun u size' gen' o l kd p h1 h2 =>
        hy u size' gen' o l kd p h1 (by omega)
      rw [show n + 1 + (k' - (n + 1)) = k' by omega] at ho
      obtain ⟨cell, hcell, ho⟩ := Option.map_eq_some_iff.mp ho
      rw [h5, hcell]
      exact ho

/-- After a crash every record of a secret write stands for the owner of its cell: no domain that only wrote through a
    handle it was given answers for anything, and none is refused for it. -/
theorem crash_owner (s : State) {r : Step} (hr : r = .crash ∨ r = .crashWarm) {w : Domain × Loc × Loc × Nat}
    (hw : w ∈ (Step.apply s r).secretWrites) {cell : Cell} (hc : (Step.apply s r).cells w.2.2.1 = some cell) :
    w.1 = cell.owner := by
  have key : ∀ {w : Domain × Loc × Loc × Nat}, w ∈ s.ownedSecrets → ∀ {cell : Cell},
      (s.cells w.2.2.1).map (fun (cell : Cell) => { cell with state := .freed }) = some cell → w.1 = cell.owner := by
    intro w hw cell hc
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.mp hc
    show (s.cells v.2.2.1).elim v.1 Cell.owner = c0.owner
    rw [show s.cells v.2.2.1 = some c0 from h0]
    rfl
  rcases hr with rfl | rfl <;> exact key hw hc

/-- The owner of a durable cell answers for every secret written into it before a crash, by whomever: at every switch
    out of the owner's domain after the last crash the word was zeroed since, or the cell stays in the domain with
    another running context, or lies there as the durable cell nobody holds. -/
theorem owner_answers_after_crash {outside : Ctx → Bool} {init : State} {run : Run} (he : Erasure outside init run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {k i : Nat} (hk : run[k]? = some .crash ∨ run[k]? = some .crashWarm)
    (hki : k < i) (hlast : ∀ u, k < u → u < i → ¬ (run[u]? = some .crash ∨ run[u]? = some .crashWarm))
    {c : Ctx} {d' shp : Nat} (hsw : run[i]? = some (.switchDomain c d' shp)) {w : Domain × Loc × Loc × Nat}
    (hw : w ∈ (init.after (run.take k)).secretWrites) (hdur : (init.after (run.take k)).inDurable w.2.1 = true)
    {cell : Cell} (hcell : (init.after (run.take k)).cells w.2.2.1 = some cell)
    (howner : (init.after (run.take i)).dom c = cell.owner) :
    StaysInDomain (init.after (run.take i)) c w.2.2.1 ∨ LeftDurable (init.after (run.take i)) c w.2.2.1 ∨
      ∃ z, k < z ∧ z < i ∧
        ((∃ cz e, run[z]? = some (.erase cz e) ∧ e.loc ≤ w.2.1 ∧
            w.2.1 < e.loc + ((init.after (run.take z)).cells e.loc).elim 1 Cell.size) ∨
          (∃ c b sz lb kd p du ly ex shp, run[z]? = some (.alloc c b sz lb kd p du ly ex shp) ∧
            (init.after (run.take z)).keeps c b sz lb kd ex = false ∧ b ≤ w.2.1 ∧ w.2.1 < b + sz) ∨
          ∃ l, run[z]? = some (.fault l 0) ∧ l = w.2.1) := by
  apply Classical.byContradiction
  intro hn
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hsw).1
  have hkz : ∀ {z : Nat} {r : Step}, k ≤ z → run[z]? = some r → r ≠ .crash → r ≠ .crashWarm → k < z := by
    intro z r h1 h2 h3 h4
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · rw [h2] at hk
      exact (hk.elim (fun h => h3 (Option.some.inj h)) fun h => h4 (Option.some.inj h)).elim
    · exact h
  obtain ⟨d1, h1, h2⟩ := secret_follows (x := w) (m := k) hres (i - k) (by omega) hw
    (fun z hz1 hz2 cz e hz h3 h4 => hn (Or.inr (Or.inr ⟨z, hkz hz1 hz (by intro h; cases h) (by intro h; cases h),
      by omega, Or.inl ⟨cz, e, hz, h3, h4⟩⟩)))
    (fun z hz1 hz2 c b sz lb kd p du ly ex shp hz h3 h4 h5 => hn (Or.inr (Or.inr ⟨z, hkz hz1 hz
      (by intro h; cases h) (by intro h; cases h), by omega,
      Or.inr (Or.inl ⟨c, b, sz, lb, kd, p, du, ly, ex, shp, hz, h3, h4, h5⟩)⟩)))
    (fun z hz1 hz2 l hz h3 => hn (Or.inr (Or.inr ⟨z, hkz hz1 hz (by intro h; cases h) (by intro h; cases h),
      by omega, Or.inr (Or.inr ⟨l, hz, h3⟩)⟩)))
    (fun z hz1 hz2 hz h3 => by
      rcases Nat.eq_or_lt_of_le hz1 with rfl | h
      · rw [hdur] at h3
        cases h3
      · exact hlast z h (by omega) hz)
  rw [show k + (i - k) = i by omega] at h1 h2
  have hd : d1 = cell.owner := by
    rcases h2 with ⟨-, h2⟩ | ⟨u, dp, h3, h4, h5, -, h6⟩
    · exact (h2 k (Nat.le_refl k) hki hk).elim
    · have hu : u = k := (Nat.eq_or_lt_of_le h3).elim Eq.symm fun h => (hlast u h h4 h5).elim
      subst hu
      rw [h6, hcell]
      rfl
  have h3 := allSteps_at he hil
  rw [List.getElem?_eq_getElem hil] at hsw
  rw [Option.some.inj hsw] at h3
  exact hn ((h3.2 _ h1 (hd.trans howner.symm)).imp id Or.inl)

end Gabbro.Core.AB
