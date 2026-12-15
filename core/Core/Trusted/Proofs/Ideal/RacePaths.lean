module

public import Core.Trusted.Proofs.Ideal.IdealNonVacuous

@[expose] public section

namespace Gabbro.Core.IdealRun

/-
  The race machine does not refine the ideal run: no ideal run shows `a` followed by the old value of
  `x` (`race_no_stale`), because splitting context `0`'s unit at that point is excluded by the footprint
  premise of `IRun.split`. The counted-path classifications of the race machine and the pc preservation
  of suspended contexts are proved here.
-/

/-- Showing first and then filtering by visibility is filtering by visibility directly. -/
theorem filter_shown_visible {M : Impl} (ls : List (Option M.Label)) :
    (ls.filter M.shown).filter M.visible = ls.filter M.visible := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      cases hv : M.visible l <;> cases hs : M.shown l
      · simp only [List.filter_cons, hv, hs, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, ih]
      · simp only [List.filter_cons, hv, hs, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, ih]
      · simp only [Impl.shown, hv, Bool.true_or, reduceCtorEq] at hs
      · simp only [List.filter_cons, hv, hs, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, ih]
/-- No step of the race machine releases a context: the release test is always false. -/
theorem race_releases (d : Nat) (o : List (Option race.Label)) : Releases race d o = false := by
  induction o with
  | nil => rfl
  | cons l o ih =>
      show ((race.forces l == some d || race.endsAll l) ||
        o.any fun l => race.forces l == some d || race.endsAll l) = false
      have h1 : (race.forces l == some d || race.endsAll l) = false := rfl
      have h2 : (o.any fun l => race.forces l == some d || race.endsAll l) = false := ih
      rw [h1, h2, Bool.false_or]
/-- Filtering suspended contexts by release keeps every context of the race machine suspended. -/
theorem race_filter_susp {susp : List Nat} {o : List (Option race.Label)} :
    susp.filter (fun d => !Releases race d o) = susp :=
  List.filter_eq_self.mpr fun d _ => by
    rw [race_releases]
    rfl
/-- A nonempty counted path of the race machine belongs to context `0` or `1`. -/
theorem race_upath_ctx {c s ls t n} (hne : ls ≠ [])
    (h : UnitPath race c (fun s l => race.actor s l = some c ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some c ∨ race.peek l = true ∨
        race.midCan s l c = true)) s ls t n) : c = 0 ∨ c = 1 := by
  have hp := h.path
  rcases Path.inv hp with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, h1, hp1, rest⟩
  · exact absurd rfl hne
  · have ha : raceActor l1 = some c := race_pred hp1
    rcases race_actor l1 with h | h
    · exact Or.inl (Option.some.inj (ha.symm.trans h))
    · exact Or.inr (Option.some.inj (ha.symm.trans h))
/-- A counted path of context `1` does not move context `0`'s pc. -/
theorem race_upath_pc0 {s ls t n}
    (h : UnitPath race 1 (fun s l => race.actor s l = some 1 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 1 ∨ race.peek l = true ∨
        race.midCan s l 1 = true)) s ls t n) : t.2.1 = s.2.1 := by
  induction h with
  | nil => rfl
  | cons hs hp rest ih =>
      have ha : raceActor _ = some 1 := race_pred hp
      rcases hs with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · change (some 0 : Option Nat) = some 1 at ha
        cases ha
      · change (some 0 : Option Nat) = some 1 at ha
        cases ha
      · exact ih
/-- A counted path of context `0` does not move context `1`'s pc. -/
theorem race_upath_pc1 {s ls t n}
    (h : UnitPath race 0 (fun s l => race.actor s l = some 0 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 0 ∨ race.peek l = true ∨
        race.midCan s l 0 = true)) s ls t n) : t.2.2 = s.2.2 := by
  induction h with
  | nil => rfl
  | cons hs hp rest ih =>
      have ha : raceActor _ = some 0 := race_pred hp
      rcases hs with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact ih
      · exact ih
      · change (some 1 : Option Nat) = some 0 at ha
        cases ha
/-- An ideal run of the race machine with context `0` suspended does not move its pc. -/
theorem race_irun_pc0 {E susp s obs t} (h : IRun race E susp s obs t) :
    (0 : Nat) ∈ susp → t.2.1 = s.2.1 := by
  induction h with
  | nil => intro _; rfl
  | cons hs hk rest ih =>
      intro hc
      rcases IStep.inv hs with ⟨c', ls, rfl, _, hu⟩ | ⟨l, _, rfl, _, ha⟩
      · have hctx := race_unit_ctx hu
        obtain ⟨-, ⟨n, hp, -⟩, -⟩ := hu
        rcases hctx with h | h
        · subst h
          exact absurd hc (hk 0 rfl)
        · subst h
          exact (ih (by rw [race_filter_susp]; exact hc)).trans (race_upath_pc0 hp)
      · exact (race_no_env ha).elim
  | part hp hne hcnot rest ih =>
      intro hc
      obtain ⟨n, hp, -⟩ := hp
      rcases race_upath_ctx hne hp with h | h
      · subst h
        exact absurd hc hcnot
      · subst h
        exact (ih (List.mem_cons_of_mem _ (by rw [race_filter_susp]; exact hc))).trans
          (race_upath_pc0 hp)
  | split hup1 hne1 hcnot hmid _ _ hup2 _ _ _ htail ihmid ihtail =>
      intro hc
      rcases race_upath_ctx hne1 hup1 with h | h
      · subst h
        exact absurd hc hcnot
      · subst h
        have hm := ihmid (List.mem_cons_of_mem _ (by rw [race_filter_susp]; exact hc))
        have ht := ihtail (by rw [race_filter_susp]; exact hc)
        exact (ht.trans (race_upath_pc0 hup2)).trans (hm.trans (race_upath_pc0 hup1))
/-- An ideal run of the race machine with context `1` suspended does not move its pc. -/
theorem race_irun_pc1 {E susp s obs t} (h : IRun race E susp s obs t) :
    (1 : Nat) ∈ susp → t.2.2 = s.2.2 := by
  induction h with
  | nil => intro _; rfl
  | cons hs hk rest ih =>
      intro hc
      rcases IStep.inv hs with ⟨c', ls, rfl, _, hu⟩ | ⟨l, _, rfl, _, ha⟩
      · have hctx := race_unit_ctx hu
        obtain ⟨-, ⟨n, hp, -⟩, -⟩ := hu
        rcases hctx with h | h
        · subst h
          exact (ih (by rw [race_filter_susp]; exact hc)).trans (race_upath_pc1 hp)
        · subst h
          exact absurd hc (hk 1 rfl)
      · exact (race_no_env ha).elim
  | part hp hne hcnot rest ih =>
      intro hc
      obtain ⟨n, hp, -⟩ := hp
      rcases race_upath_ctx hne hp with h | h
      · subst h
        exact (ih (List.mem_cons_of_mem _ (by rw [race_filter_susp]; exact hc))).trans
          (race_upath_pc1 hp)
      · subst h
        exact absurd hc hcnot
  | split hup1 hne1 hcnot hmid _ _ hup2 _ _ _ htail ihmid ihtail =>
      intro hc
      rcases race_upath_ctx hne1 hup1 with h | h
      · subst h
        have hm := ihmid (List.mem_cons_of_mem _ (by rw [race_filter_susp]; exact hc))
        have ht := ihtail (by rw [race_filter_susp]; exact hc)
        exact (ht.trans (race_upath_pc1 hup2)).trans (hm.trans (race_upath_pc1 hup1))
      · subst h
        exact absurd hc hcnot
/-- A counted path of context `0` from its first pc is `[a]` or `[a, silent]`. -/
theorem race_upath0 {s ls t n} (hs : s.2.1 = 0) (hne : ls ≠ [])
    (h : UnitPath race 0 (fun s l => race.actor s l = some 0 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 0 ∨ race.peek l = true ∨
        race.midCan s l 0 = true)) s ls t n) :
    (ls = [some .a] ∧ t = (s.1, 1, s.2.2)) ∨ (ls = [some .a, none] ∧ t = (1, 2, s.2.2)) := by
  have hp := h.path
  rcases Path.inv hp with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, h1, hp1, rest⟩
  · exact absurd rfl hne
  · rcases h1 with ⟨_, rfl, rfl⟩ | ⟨h1, _, _⟩ | ⟨_, rfl, _⟩
    · rcases Path.inv rest with ⟨rfl, rfl⟩ | ⟨l2, u2, ms2, rfl, h2, hp2, rest2⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rcases h2 with ⟨h2, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, _⟩
        · cases h2
        · rcases Path.inv rest2 with ⟨rfl, rfl⟩ | ⟨l3, u3, ms3, rfl, h3, hp3, _⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · rcases h3 with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨_, rfl, _⟩
            · cases h3
            · cases h3
            · cases race_pred hp3
        · cases race_pred hp2
    · rw [hs] at h1
      cases h1
    · cases race_pred hp1
/-- A counted path of context `0` from its second pc is the silent step. -/
theorem race_upath0_pc1 {s ls t n} (hs : s.2.1 = 1) (hne : ls ≠ [])
    (h : UnitPath race 0 (fun s l => race.actor s l = some 0 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 0 ∨ race.peek l = true ∨
        race.midCan s l 0 = true)) s ls t n) : ls = [none] ∧ t = (1, 2, s.2.2) := by
  have hp := h.path
  rcases Path.inv hp with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, h1, hp1, rest⟩
  · exact absurd rfl hne
  · rcases h1 with ⟨h1, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, _⟩
    · rw [hs] at h1
      cases h1
    · rcases Path.inv rest with ⟨rfl, rfl⟩ | ⟨l2, u2, ms2, rfl, h2, hp2, _⟩
      · exact ⟨rfl, rfl⟩
      · rcases h2 with ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨_, rfl, _⟩
        · cases h2
        · cases h2
        · cases race_pred hp2
    · cases race_pred hp1
/-- A counted path of context `1` is the single step showing `x`. -/
theorem race_upath1 {s ls t n} (hne : ls ≠ [])
    (h : UnitPath race 1 (fun s l => race.actor s l = some 1 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 1 ∨ race.peek l = true ∨
        race.midCan s l 1 = true)) s ls t n) : ls = [some (.b s.1)] ∧ t = (s.1, s.2.1, 1) := by
  have hp := h.path
  rcases Path.inv hp with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, h1, hp1, rest⟩
  · exact absurd rfl hne
  · rcases h1 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, rfl⟩
    · cases race_pred hp1
    · cases race_pred hp1
    · rcases Path.inv rest with ⟨rfl, rfl⟩ | ⟨l2, u2, ms2, rfl, h2, hp2, _⟩
      · exact ⟨rfl, rfl⟩
      · rcases h2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨h2, _, _⟩
        · cases race_pred hp2
        · cases race_pred hp2
        · cases h2
/-- An ideal run of the race machine with context `0` suspended that shows nothing visibly does not
    move context `1`'s pc (context `1`'s only step shows `b`). -/
theorem race_irun_pc1_quiet {E susp s obs t} (h : IRun race E susp s obs t) :
    (0 : Nat) ∈ susp → obs.filter race.visible = [] → t.2.2 = s.2.2 := by
  induction h with
  | nil => intro _ _; rfl
  | cons hs hk rest ih =>
      intro h0 hv
      rw [List.filter_append, List.append_eq_nil_iff] at hv
      rcases IStep.inv hs with ⟨c', ls, rfl, rfl, hu⟩ | ⟨l, _, rfl, _, ha⟩
      · rcases race_unit_ctx hu with h | h
        · subst h
          exact absurd h0 (hk 0 rfl)
        · subst h
          obtain ⟨rfl, -⟩ := race_unit1 hu
          cases hv.1
      · exact (race_no_env ha).elim
  | part hp hne hcnot rest ih =>
      intro h0 hv
      obtain ⟨n, hp0, -⟩ := hp
      simp only [List.filter_append, filter_shown_visible, List.append_eq_nil_iff] at hv
      rcases race_upath_ctx hne hp0 with h | h
      · subst h
        exact absurd h0 hcnot
      · subst h
        obtain ⟨rfl, -⟩ := race_upath1 hne hp0
        cases hv.1
  | split hup1 hne1 hcnot hmid _ _ hup2 hn2 _ _ htail ihmid ihtail =>
      intro h0 hv
      simp only [List.filter_append, filter_shown_visible, List.append_eq_nil_iff] at hv
      rcases race_upath_ctx hne1 hup1 with h | h
      · subst h
        exact absurd h0 hcnot
      · subst h
        obtain ⟨rfl, -⟩ := race_upath1 hne1 hup1
        cases hv.1.1.1

/-- Context `0` has no nonempty counted path once its pc is done. -/
theorem race_upath0_done {s ls t n} (hs : s.2.1 = 2) (hne : ls ≠ [])
    (h : UnitPath race 0 (fun s l => race.actor s l = some 0 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 0 ∨ race.peek l = true ∨
        race.midCan s l 0 = true)) s ls t n) : False := by
  have hp := h.path
  rcases Path.inv hp with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, h1, hp1, rest⟩
  · exact absurd rfl hne
  · rcases h1 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, rfl, _⟩
    · rw [hs] at h1
      cases h1
    · rw [hs] at h1
      cases h1
    · cases race_pred hp1
/-- No ideal run from `(1, 2, 0)` with no suspended context shows `b 0` visibly (context `0` is done, so
    `x` is already `1`). -/
theorem race_no_b0_done {E : Nat → Prop} (hE : ∀ c, ¬ E c) {t obs}
    (h : IRun race E [] ((1, 2, 0) : Nat × Nat × Nat) obs t)
    (hv : obs.filter race.visible = [some (.b 0)]) : False := by
  rcases IRun.inv h with ⟨_, rfl, _⟩ | ⟨k, u, o, os, rfl, hs, _, rest⟩ | ⟨c, ls, u, os, _, _, rest⟩ |
    ⟨c, ls₁, ls₂, u, u', v, om, os, n₁, n₂, hobs, _, hup1, hne1, _, _, _, _, _, _, _, _⟩
  · cases hv
  · have ho := race_istep_done hs
    subst ho
    rw [List.filter_append] at hv
    change some (.b 1) :: os.filter race.visible = [some (.b 0)] at hv
    injection hv with h1
    injection h1 with h2
    injection h2 with h3
    cases h3
  · exact absurd (IRun.susp_nil hE race_noRelease rest) (List.cons_ne_nil _ _)
  · rcases race_upath_ctx hne1 hup1 with h | h
    · subst h
      exact race_upath0_done rfl hne1 hup1
    · subst h
      obtain ⟨rfl, -⟩ := race_upath1 hne1 hup1
      rw [hobs] at hv
      simp only [List.filter_append] at hv
      change some (.b 1) :: (om.filter race.visible ++
          (ls₂.filter race.shown).filter race.visible ++ os.filter race.visible) =
        [some (.b 0)] at hv
      injection hv with h1
      injection h1 with h2
      injection h2 with h3
      cases h3
/-- No ideal run of the race machine shows `a` followed by the old value of `x`. -/
theorem race_no_stale {E : Nat → Prop} (hE : ∀ c, ¬ E c) {t obs}
    (h : IRun race E [] ((0, 0, 0) : Nat × Nat × Nat) obs t)
    (hv : obs.filter race.visible = [some .a, some (.b 0)]) : False := by
  rcases IRun.inv h with ⟨_, rfl, _⟩ | ⟨k, u, o, os, rfl, hs, _, rest⟩ | ⟨c, ls, u, os, _, _, rest⟩ |
    ⟨c, ls₁, ls₂, u, u', v, om, os, n₁, n₂, hobs, hc, hup1, hne1, _, hmid, _, hfp, hup2, hne2, _, htail⟩
  · cases hv
  · rcases race_istep rfl hs with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · rw [List.filter_append] at hv
      change some .a :: os.filter race.visible = [some .a, some (.b 0)] at hv
      injection hv with _ hv2
      exact race_no_b0_done hE rest hv2
    · rw [List.filter_append] at hv
      change some (.b 0) :: os.filter race.visible = [some .a, some (.b 0)] at hv
      injection hv with h1
      injection h1 with h2
      cases h2
  · exact absurd (IRun.susp_nil hE race_noRelease rest) (List.cons_ne_nil _ _)
  · rcases race_upath_ctx hne1 hup1 with h | h
    · subst h
      rcases race_upath0 rfl hne1 hup1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hpc : u'.2.1 = 1 := race_irun_pc0 hmid (List.mem_cons_self)
        obtain ⟨rfl, rfl⟩ := race_upath0_pc1 hpc hne2 hup2
        rw [hobs] at hv
        simp only [List.filter_append, filter_shown_visible] at hv
        change ([some .a].filter race.visible ++ om.filter race.visible ++
            ([none].filter race.visible) ++ os.filter race.visible) =
          [some .a, some (.b 0)] at hv
        have hf1 : ([some .a].filter race.visible) = [some .a] := rfl
        have hf2 : ([none].filter race.visible) = [] := rfl
        rw [hf1, hf2] at hv
        simp only [List.nil_append, List.append_nil] at hv
        change some .a :: (om.filter race.visible ++ os.filter race.visible) =
          [some .a, some (.b 0)] at hv
        injection hv with _ hv2
        have hmemcontra : some (.b 0) ∈ om → False := by
          intro hmem
          have h0 := hfp none (List.mem_append_right _ (List.mem_singleton.mpr rfl)) rfl
            (some (.b 0)) hmem 0 rfl
          change (true : Bool) = false at h0
          cases h0
        by_cases hom : om.filter race.visible = []
        · rw [hom] at hv2
          simp only [List.nil_append] at hv2
          have hpc1 := race_irun_pc1_quiet hmid List.mem_cons_self hom
          rw [hpc1] at htail
          exact race_no_b0_done hE htail hv2
        · obtain ⟨x, hx⟩ : ∃ x, x ∈ om.filter race.visible := by
            by_contra hcon
            exact hom (List.eq_nil_iff_forall_not_mem.mpr fun y hy => hcon ⟨y, hy⟩)
          have hx2 : x ∈ om.filter race.visible ++ os.filter race.visible :=
            List.mem_append_left _ hx
          rw [hv2] at hx2
          have hxb : x = some (.b 0) := List.mem_singleton.mp hx2
          subst hxb
          exact hmemcontra (List.mem_filter.mp hx).1
      · have hpc : u'.2.1 = 2 := race_irun_pc0 hmid (List.mem_cons_self)
        exact race_upath0_done hpc hne2 hup2
    · subst h
      obtain ⟨rfl, -⟩ := race_upath1 hne1 hup1
      rw [hobs] at hv
      simp only [List.filter_append] at hv
      change some (.b 0) :: (om.filter race.visible ++
          (ls₂.filter race.shown).filter race.visible ++ os.filter race.visible) =
        [some .a, some (.b 0)] at hv
      injection hv with h1
      injection h1 with h2
      cases h2
theorem race_not_refines : ¬ RefinesIdeal race ((0, 0, 0) : Nat × Nat × Nat) := by
  intro h
  have hp : Path race (fun _ _ => True) ((0, 0, 0) : Nat × Nat × Nat)
      [some .a, some (.b 0), none] ((1, 2, 1) : Nat × Nat × Nat) :=
    .cons (Or.inl ⟨rfl, rfl, rfl⟩) ⟨⟩ (.cons (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ⟨⟩
      (.cons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ⟨⟩ (.nil _)))
  have hdone : ∀ c, Done race c ((1, 2, 1) : Nat × Nat × Nat) := by
    intro c l u hs _
    rcases hs with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> cases h1
  obtain ⟨t, obs, ht, heq, hh⟩ := h.2 _ _ hp
  subst heq
  exact race_no_stale (fun c hc => hc (hdone c)) ht ((Hoist.visible hh).trans rfl)

end Gabbro.Core.IdealRun
