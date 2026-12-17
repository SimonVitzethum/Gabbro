module

public import Core.Trusted.Proofs.AB.Agree.Held

/-
  A and B agree on leak freedom. A handle B finds a context holding at its end is in A's list of the
  context's handles; its cell was created, and after its creation it is either still live in A's state or
  some step ended it. At the end of the context A forbids a live cell among its handles, so a step ended
  the cell before, and A orders that end before the end of the context, in happens-before.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- After its allocation a cell of A stays live in its place, or a later step ends it. -/
theorem alloc_fate {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {a : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (ha : run[a]? = some (.alloc c base size lb kd p du ly ex shp)) :
    ∀ d, a + 1 + d ≤ run.length →
      (∃ cell, ((State.empty dom dR).after (run.take (a + 1 + d))).cells base = some cell ∧
        cell.gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
        cell.state = .live) ∨
      (∃ f e, a < f ∧ f < a + 1 + d ∧ (run[f]?).bind Step.capEnded = some e ∧ e.loc = base ∧
        e.gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) ∨
      ∃ f, a < f ∧ f < a + 1 + d ∧ run[f]? = some .crash := by
  have hal : a < run.length := (List.getElem?_eq_some_iff.mp ha).1
  intro d
  induction d with
  | zero =>
    intro _
    left
    refine ⟨⟨size, ((State.empty dom dR).after (run.take a)).dom c,
      (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1), lb, kd, p, .live, ly, ex⟩,
      ?_, rfl, rfl⟩
    rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
    rw [List.getElem?_eq_getElem hal] at ha
    rw [Option.some.inj ha, apply_alloc_cells, if_pos rfl]
  | succ d ih =>
    intro hd
    have hk : a + 1 + d < run.length := by omega
    rcases ih (by omega) with ⟨cell, hcell, hgen, hlive⟩ | ⟨f, e, h1, h2, h3, h4, h5⟩ | ⟨f, h1, h2, h3⟩
    · rw [show a + 1 + (d + 1) = a + 1 + d + 1 from rfl, after_succ _ run hk]
      have hms := allSteps_at hR.guar.memorySafe hk
      have hget : run[a + 1 + d]? = some run[a + 1 + d] := List.getElem?_eq_getElem hk
      cases hr : run[a + 1 + d] with
      | alloc c' b' s' l' k' p' d' y' x' shp =>
        rw [apply_alloc_cells]
        split
        · next hb =>
          rw [hr] at hms
          have := hms.2.1 cell (by rw [← hb]; exact hcell)
          rw [hlive] at this
          cases this
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | free c' via d' shp =>
        rw [apply_free_cells]
        split
        · next hb =>
          rw [hr] at hms
          obtain ⟨_, cell', hcell', _, hg'⟩ := hms.1
          rw [← hb, hcell] at hcell'
          cases hcell'
          exact Or.inr (Or.inl ⟨a + 1 + d, via, by omega, by omega, by rw [hget, hr]; rfl, hb.symm, hg'.trans hgen⟩)
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | quarantine c' via =>
        rw [apply_quarantine_cells]
        split
        · next hb =>
          rw [hr] at hms
          obtain ⟨_, cell', hcell', _, hg'⟩ := hms
          rw [← hb, hcell] at hcell'
          cases hcell'
          exact Or.inr (Or.inl ⟨a + 1 + d, via, by omega, by omega, by rw [hget, hr]; rfl, hb.symm, hg'.trans hgen⟩)
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | revoke c' via =>
        rw [apply_revoke_cells]
        split
        · next hb =>
          rw [hr] at hms
          obtain ⟨_, cell', hcell', _, hg'⟩ := hms
          rw [← hb, hcell] at hcell'
          cases hcell'
          exact Or.inr (Or.inl ⟨a + 1 + d, via, by omega, by omega, by rw [hget, hr]; rfl, hb.symm, hg'.trans hgen⟩)
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | crash => exact Or.inr (Or.inr ⟨a + 1 + d, by omega, by omega, by rw [hget, hr]⟩)
      | _ =>
        rw [apply_cells_other _ _ rfl]
        exact Or.inl ⟨cell, hcell, hgen, hlive⟩
    · exact Or.inr (Or.inl ⟨f, e, h1, by omega, h3, h4, h5⟩)
    · exact Or.inr (Or.inr ⟨f, h1, by omega, h3⟩)

/-- The cell of a handle B finds held at `i` was created before `i`. -/
theorem created_of_holds {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {h : Handle} {i : Nat} (hh : (readX dom dR run).Holds c h i) :
    ∃ a size o lb kd p, (readX dom dR run).Created a h.base size h.gen o lb kd p ∧ a < i := by
  obtain ⟨s, hsi, hg, _⟩ := hh
  have hsi' := hR.hb _ _ hsi
  rcases hg with ⟨size, o, lb, kd, p, du, ly, shp, hes, _⟩ | ⟨d, a, hes⟩ | ⟨d, hes⟩ | ⟨h0, hes, hb0, hg0, _⟩ |
    ⟨c3, hs3, hes, _, hm3⟩
  rotate_left 4
  · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hm3
    obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_preempt hR s
      (fun k _ r cap hr hu => created_hb hR (k + 1) k (Nat.lt_succ_self k) r cap hr hu) s (Nat.le_refl s) _ c3 cap0
      (by rw [List.getElem?_eq_getElem hsl, hrr]) hcap0
    rw [show cap0.loc = h.base from congrArg Handle.base hch, show cap0.gen = h.gen from congrArg Handle.gen hch] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · exact ⟨s, size, o, lb, kd, p, ⟨c, du, ly, shp, hes⟩, hsi'⟩
  · obtain ⟨cap, a', hrs, hcap⟩ := run_grant_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · obtain ⟨cap, hrs, hcap⟩ := run_share_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ via hrs rfl
    rw [show via.loc = h.base from (congrArg Handle.base hvia).trans hb0,
      show via.gen = h.gen from (congrArg Handle.gen hvia).trans hg0] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩

/-- One step leaves the creator of a creation recorded, unless it creates the cell at that base and generation. -/
theorem apply_creator (s : State) (r : Step) (base g : Nat) :
    (Step.apply s r).creator base g = s.creator base g ∨ ∃ c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂,
      r = .alloc c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ ∧ (s.cells base).elim 0 (fun cell => cell.gen + 1) = g := by
  cases r with
  | alloc c₂ b₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ =>
    show (if base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1) then c₂ else s.creator base g) = _ ∨ _
    by_cases h : base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1)
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨_, _, _, _, _, _, _, _, shp₂, rfl, rfl⟩
    · rw [if_neg h]
      exact Or.inl rfl
  | _ => exact Or.inl rfl

/-- After a creation at step `a`, its creator stays recorded for its base and generation, unless a later step
    creates a cell at that base with that generation. -/
theorem creator_until {s₀ : State} {run : Run} {a : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat}
    {ly : Nat → Option (Nat × Nat)} {ex : Bool} (ha : run[a]? = some (.alloc c base size lb kd p du ly ex shp)) :
    ∀ d, a + 1 + d ≤ run.length →
      (s₀.after (run.take (a + 1 + d))).creator base
          (((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) = c ∨
      ∃ k c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂, a < k ∧ k < a + 1 + d ∧
        run[k]? = some (.alloc c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂) ∧
        ((s₀.after (run.take k)).cells base).elim 0 (fun cell => cell.gen + 1) =
          ((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) := by
  have hal : a < run.length := (List.getElem?_eq_some_iff.mp ha).1
  have hra : run[a] = .alloc c base size lb kd p du ly ex shp := by
    rw [List.getElem?_eq_getElem hal] at ha
    exact Option.some.inj ha
  intro d
  induction d with
  | zero =>
    intro _
    left
    rw [show a + 1 + 0 = a + 1 from rfl, after_succ s₀ run hal, hra]
    show (if base = base ∧ _ = _ then c else _) = c
    rw [if_pos ⟨rfl, rfl⟩]
  | succ d ih =>
    intro hd
    have hkl : a + 1 + d < run.length := by omega
    rcases ih (by omega) with h | ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, h2, h3, h4⟩
    · rw [show a + 1 + (d + 1) = a + 1 + d + 1 by omega, after_succ s₀ run hkl]
      rcases apply_creator (s₀.after (run.take (a + 1 + d))) run[a + 1 + d] base
          (((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) with h' |
          ⟨c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, hr3, hg3⟩
      · exact Or.inl (h'.trans h)
      · exact Or.inr ⟨a + 1 + d, c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, by omega, by omega,
          by rw [List.getElem?_eq_getElem hkl, hr3], hg3⟩
    · exact Or.inr ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, by omega, h3, h4⟩

/-- No event of the reading gives a handle of a cell after a crash that follows the creation of the cell: a
    crash ends every cell and every handle, and a forced exit passes on only handles held since the crash. -/
theorem gives_noCrash {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {a size o lb : Nat} {kd : CellKind} {p : Nat} {base gen : Nat}
    (hcr : (readX dom dR run).Created a base size gen o lb kd p) :
    ∀ s c h, h.base = base → h.gen = gen → (readX dom dR run).Gives c h s →
      ¬ (readX dom dR run).CrashBetween a s := by
  have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
    fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro c h hb hg hgv hcrs
  obtain ⟨f, hfB, hf1, hf2⟩ := hcrs
  have haf := hR.hb _ _ hf1
  have hfs := hR.hb _ _ hf2
  rcases hgv with ⟨size', o', lb', kd', p', du', ly', shp', hes, _⟩ | ⟨d, a', hes⟩ | ⟨d, hes⟩ | ⟨h0, hes, hb0, hg0, _⟩ |
    ⟨c'', hs, hes, _, hmem⟩
  · obtain ⟨c0, du0, ly0, shp0, hea⟩ := hcr
    rw [hb, hg] at hes
    exact reading_freshGen _ run dom a s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hea hes
  · obtain ⟨cap', a'', hrs, hcap'⟩ := run_grant_of hes
    refine noCrash_of_use hR hrs rfl (a := a) (size := size) (o := o) (lb := lb) (kd := kd) (p := p) ?_ ⟨f, hfB, hf1, hf2⟩
    rw [show cap'.loc = base from (congrArg Handle.base hcap').trans hb,
      show cap'.gen = gen from (congrArg Handle.gen hcap').trans hg]
    exact hcr
  · obtain ⟨cap', hrs, hcap'⟩ := run_share_of hes
    refine noCrash_of_use hR hrs rfl (a := a) (size := size) (o := o) (lb := lb) (kd := kd) (p := p) ?_ ⟨f, hfB, hf1, hf2⟩
    rw [show cap'.loc = base from (congrArg Handle.base hcap').trans hb,
      show cap'.gen = gen from (congrArg Handle.gen hcap').trans hg]
    exact hcr
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    refine noCrash_of_use hR hrs rfl (a := a) (size := size) (o := o) (lb := lb) (kd := kd) (p := p) ?_ ⟨f, hfB, hf1, hf2⟩
    rw [show via.loc = base from ((congrArg Handle.base hvia).trans hb0).trans hb,
      show via.gen = gen from ((congrArg Handle.gen hvia).trans hg0).trans hg]
    exact hcr
  · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨_, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hmem
    obtain ⟨cap, hcap, hch⟩ := List.mem_map.mp hmem
    obtain ⟨g, hgs, hgive, hnone⟩ := held_inv' dom run dom s (Nat.le_of_lt hsl) c'' cap hcap
    rcases Nat.lt_trichotomy g f with hgf | hgf | hgf
    · exact hnone f hgf hfs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB)))))))
    · subst hgf
      rcases hgive with ⟨_, _, _, _, _, _, _, shp, hes', _⟩ | ⟨_, _, hes'⟩ | ⟨_, hes'⟩ | ⟨_, hes', _⟩ | ⟨_, _, hes', _⟩ <;>
        exact absurd (hes'.symm.trans hfB) (fun h => by cases h)
    · exact ih g hgs c'' (toHandle cap) (by rw [hch]; exact hb) (by rw [hch]; exact hg) hgive
        ⟨f, hfB, hf1, hb_from_crash hgf hfB (hsome g (by omega))⟩

/-- When a context of the reading of a run of A ends, every cell whose handle it holds has ended before. -/
theorem agree_noLeak {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    NoLeak (readX dom dR run) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h he hh hprog
    have hri : run[i]? = some (.endCtx c) := by
      obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
      rw [List.getElem?_eq_getElem hk]
      revert hs
      generalize run[i] = st
      intro hs
      cases st <;> cases hs
      rfl
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hnend : ((State.empty dom dR).after (run.take i)).ended c = false := by
      have ho := allSteps_at hR.origin hil
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri] at ho
      rcases ho with ⟨c0, _, hend, _, hc0, _⟩ | ho | ⟨hT, _⟩
      · have hcc : c = c0 := hc0
        rw [hcc]
        exact hend
      · exact (ho : False).elim
      · cases hT
    obtain ⟨cap, hcap, hch⟩ := holds_to_held hR he rfl rfl hh hnend
    obtain ⟨a, size, o, lb, kd, p, ⟨c', du, ly, shp', hea⟩, hai⟩ := created_of_holds hR hh
    obtain ⟨kd', ex, shp₂, hra, hgen, _⟩ := run_alloc_of hea
    have hloc : cap.loc = h.base := congrArg Handle.base hch
    have hgn : cap.gen = h.gen := congrArg Handle.gen hch
    rcases alloc_fate hR hra (i - (a + 1)) (by omega) with ⟨cell, hcell, hcg, hlive⟩ | ⟨f, e, h1, h2, h3, h4, h5⟩ |
      ⟨f, h1, h2, h3⟩
    rotate_left 2
    · exfalso
      rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
      have hfB := (crash_reading (dR := dR) (dom := dom)).mp h3
      have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
        fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
      obtain ⟨s, hsi, hg, hnl⟩ := hh
      have hsi' := hR.hb _ _ hsi
      by_cases hsf : s < f
      · exact hnl f (hb_to_crash hsf (hsome s (by omega)) hfB) (hb_from_crash h2 hfB (hsome i hil))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB)))))))
      · have hfs : f < s := by
          rcases Nat.lt_or_ge f s with h | h
          · exact h
          · exfalso
            have hfs' : f = s := by omega
            subst hfs'
            rcases hg with ⟨_, _, _, _, _, _, _, shp, hes, _⟩ | ⟨_, _, hes⟩ | ⟨_, hes⟩ | ⟨_, hes, _⟩ | ⟨_, _, hes, _⟩ <;>
              exact absurd (hes.symm.trans hfB) (fun h => by cases h)
        have hcrs : (readX dom dR run).CrashBetween a s :=
          ⟨f, hfB, hb_to_crash h1 (hsome a (by omega)) hfB, hb_from_crash hfs hfB (hsome s (by omega))⟩
        exact gives_noCrash hR ⟨c', du, ly, shp', hea⟩ s c h rfl rfl hg hcrs
    · exfalso
      rw [show a + 1 + (i - (a + 1)) = i by omega] at hcell
      have hlk := allSteps_at hR.guar.leakFree hil
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri] at hlk
      refine hlk.1 cap hcap cell (by rw [hloc]; exact hcell) (by rw [hgn, hcg, hgen]) ?_ hlive
      have hcr : ((State.empty dom dR).after (run.take i)).creator cap.loc cap.gen = c' := by
        rw [hloc, hgn, hgen]
        rcases creator_until (s₀ := State.empty dom dR) hra (i - (a + 1)) (by omega) with hc' |
            ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, h2, h3, h4⟩
        · rw [show a + 1 + (i - (a + 1)) = i by omega] at hc'
          exact hc'
        · exfalso
          have hek : (readX dom dR run).event k = some (.alloc c₂ h.base s₂
              ((((State.empty dom dR).after (run.take k)).cells h.base).elim 0 (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂) :=
            reading_at_step (s₀ := State.empty dom dR) h3
          rw [h4] at hek
          rw [hgen] at hea
          exact reading_freshGen _ run dom a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hea hek
      rw [hcr]
      rcases hprog a c' size o lb kd p du ly shp' hea with h0 | ⟨s, c₀, d, hs, hsi, hnc⟩
      · rw [h0]
        exact started_zero dom run i (by omega)
      · obtain ⟨hsl, hsr⟩ := reading_at (hs : (readRun (State.empty dom dR) [] run)[s]? = _)
        have hrs : run[s] = .spawn c₀ c' d := by
          revert hsr
          generalize run[s] = st
          intro hsr
          cases st <;> cases hsr
          rfl
        have hst : ((State.empty dom dR).after (run.take (s + 1))).started c' = true := by
          rw [after_succ _ run hsl, hrs]
          exact apply_spawn_started _ _ _ _
        rcases started_until hst i (by omega) (by omega) with h' | ⟨k, h1, h2, h3⟩
        · exact h'
        · exact absurd ((crash_reading (dR := dR) (dom := dom)).mp h3) (hnc k (by omega) h2)
    · rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
      rw [← hgen] at h5
      have hsh := hR.guar.raceFree.2.1 i f c cap e hri hcap h3 (h4.trans hloc.symm) (h5.trans hgn.symm) h2
      refine ⟨f, ?_, stepHb_read hR hsh⟩
      have hfl : f < run.length := by omega
      have hget : run[f]? = some run[f] := List.getElem?_eq_getElem hfl
      rw [hget] at h3
      revert hget h3
      generalize run[f] = st
      intro h3 hget
      cases st with
      | free c'' via d shp =>
        have h3' : via = e := Option.some.inj (h3 : some via = some e)
        subst h3'
        exact Or.inl ⟨c'', toHandle via, d, shp, ev_of_run hget, h4, h5⟩
      | quarantine c'' via =>
        have h3' : via = e := Option.some.inj (h3 : some via = some e)
        subst h3'
        exact Or.inr (Or.inl ⟨c'', toHandle via, ev_of_run hget, h4, h5⟩)
      | revoke c'' via =>
        have h3' : via = e := Option.some.inj (h3 : some via = some e)
        subst h3'
        exact Or.inr (Or.inr ⟨c'', toHandle via, ev_of_run hget, h4, h5⟩)
      | _ => exact absurd (h3 : none = some e) (by intro h; cases h)

  · intro i c l r hev
    have hri : run[i]? = some (.endCtx c) := by
      obtain ⟨hk, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[i]? = _)
      rw [List.getElem?_eq_getElem hk]
      revert hs
      generalize run[i] = st
      intro hs
      cases st <;> cases hs
      rfl
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hri' : run[i] = .endCtx c := by
      have hh := hri
      rw [List.getElem?_eq_getElem hil] at hh
      exact Option.some.inj hh
    have hleak := allSteps_at hR.guar.leakFree hil
    rw [hri'] at hleak
    simp only [leakFreeAt] at hleak
    have hss : ∀ {k : Nat} {r : Step}, run[k]? = some r →
        ((readRun (State.empty dom dR) [] run)[k]?).isSome = true :=
      fun {k r} h => by rw [reading_at_step h]; exact rfl
    refine ⟨fun a ha hai => ?_, fun w hw hwi => ?_⟩
    · by_cases hcr : (readX dom dR run).CrashBetween a i
      · exact Or.inl hcr
      · right
        by_contra hno
        push_neg at hno
        have hai' : a < i := hR.hb _ _ hai
        have hacq : run[a]? = some (.lockAcquire c l r) := run_acquire_of ha
        have hnc : ∀ t, a < t → t < i → run[t]? ≠ some .crash := by
          intro t ht1 ht2 htc
          apply hcr
          have hkB : (readX dom dR run).event t = some .crash :=
            (crash_reading (dR := dR) (dom := dom)).mp htc
          exact ⟨t, hkB, hb_to_crash ht1 (hss hacq) hkB, hb_from_crash ht2 hkB (hss hri)⟩
        have hnrel : ∀ t, a < t → t < i → run[t]? ≠ some (.lockRelease c l) := by
          intro t ht1 ht2 htr
          have htB : (readX dom dR run).event t = some (.lockRelease c l) := ev_of_run htr
          have hb1 : Hb (readX dom dR run) a t :=
            stepHb_read hR (StepHb.po ht1 hacq htr rfl rfl rfl)
          have hb2 : Hb (readX dom dR run) t i :=
            stepHb_read hR (StepHb.po ht2 htr hri rfl rfl rfl)
          exact hno t hb1 hb2 htB
        exact hleak.2.1 l r (held_forward hR.guar.lockDiscipline hacq hai' (Nat.le_of_lt hil) hnc hnrel)
    · have hwi' : w < i := hR.hb _ _ hwi
      have hrw : run[w]? = some (.lockWait c l) := by
        obtain ⟨hk, hs⟩ := reading_at (hw : (readRun (State.empty dom dR) [] run)[w]? = _)
        rw [List.getElem?_eq_getElem hk]
        revert hs
        generalize run[w] = st
        intro hs
        cases st <;> cases hs
        rfl
      obtain ⟨k, hk1, hk2, hk3⟩ := ticket_none_between dom run c l i (Nat.le_of_lt hil) (hleak.2.2 l) w hwi' hrw
      rcases hk3 with hcrash | ⟨rk, hacq⟩
      · exact Or.inl ⟨k, (crash_reading (dR := dR) (dom := dom)).mp hcrash,
          hb_to_crash hk1 (hss hrw) ((crash_reading (dR := dR) (dom := dom)).mp hcrash),
          hb_from_crash hk2 ((crash_reading (dR := dR) (dom := dom)).mp hcrash) (hss hri)⟩
      · exact Or.inr ⟨k, rk, ev_of_run hacq, stepHb_read hR (StepHb.po hk1 hrw hacq rfl rfl rfl),
          stepHb_read hR (StepHb.po hk2 hacq hri rfl rfl rfl)⟩
  · intro i c d h he hh hprog
    sorry
  · intro i c d l r hev
    sorry
  · intro i c₀ c hs l r hev
    have hri : run[i]? = some (.preempt c₀ c) := by
      obtain ⟨hk, hst⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[i]? = _)
      rw [List.getElem?_eq_getElem hk]
      revert hst
      generalize run[i] = st
      intro hst
      cases st with
      | preempt a b =>
        cases hst
        rfl
      | _ => cases hst
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hri' : run[i] = .preempt c₀ c := by
      have hh := hri
      rw [List.getElem?_eq_getElem hil] at hh
      exact Option.some.inj hh
    have hleak := allSteps_at hR.guar.leakFree hil
    rw [hri'] at hleak
    simp only [leakFreeAt] at hleak
    have hss : ∀ {k : Nat} {r : Step}, run[k]? = some r →
        ((readRun (State.empty dom dR) [] run)[k]?).isSome = true :=
      fun {k r} h => by rw [reading_at_step h]; exact rfl
    have hb_preempt : ∀ {t : Nat} {st : Step}, t < i → run[t]? = some st → st.ctx = c → st.ofHw = false →
        (∀ k, t < k → k < i → run[k]? ≠ some .crash) → Hb (readX dom dR run) t i := by
      intro t st ht hst hctx hof hnc
      exact stepHb_read hR (StepHb.sync ⟨ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c₀, c, st, hri, hst, Or.inl ⟨hctx, hof⟩, hnc⟩)))))))))⟩)
    refine ⟨fun a ha hai => ?_, fun w hw hwi => ?_⟩
    · by_cases hcr : (readX dom dR run).CrashBetween a i
      · exact Or.inl hcr
      · right
        by_contra hno
        push_neg at hno
        have hai' : a < i := hR.hb _ _ hai
        have hacq : run[a]? = some (.lockAcquire c l r) := run_acquire_of ha
        have hnc : ∀ t, a < t → t < i → run[t]? ≠ some .crash := by
          intro t ht1 ht2 htc
          apply hcr
          have hkB : (readX dom dR run).event t = some .crash :=
            (crash_reading (dR := dR) (dom := dom)).mp htc
          exact ⟨t, hkB, hb_to_crash ht1 (hss hacq) hkB, hb_from_crash ht2 hkB (hss hri)⟩
        have hnrel : ∀ t, a < t → t < i → run[t]? ≠ some (.lockRelease c l) := by
          intro t ht1 ht2 htr
          have htB : (readX dom dR run).event t = some (.lockRelease c l) := ev_of_run htr
          have hb1 : Hb (readX dom dR run) a t :=
            stepHb_read hR (StepHb.po ht1 hacq htr rfl rfl rfl)
          have hb2 : Hb (readX dom dR run) t i := hb_preempt ht2 htr rfl rfl (fun k hk1 hk2 hkc =>
            hnc k (Nat.lt_trans ht1 hk1) hk2 hkc)
          exact hno t hb1 hb2 htB
        exact hleak.1 l r (held_forward hR.guar.lockDiscipline hacq hai' (Nat.le_of_lt hil) hnc hnrel)
    · by_cases hcrw : (readX dom dR run).CrashBetween w i
      · exact Or.inl hcrw
      · have hwi' : w < i := hR.hb _ _ hwi
        have hrw : run[w]? = some (.lockWait c l) := by
          obtain ⟨hk, hs⟩ := reading_at (hw : (readRun (State.empty dom dR) [] run)[w]? = _)
          rw [List.getElem?_eq_getElem hk]
          revert hs
          generalize run[w] = st
          intro hs
          cases st <;> cases hs
          rfl
        obtain ⟨k, hk1, hk2, hk3⟩ := ticket_none_between dom run c l i (Nat.le_of_lt hil) (hleak.2 l) w hwi' hrw
        rcases hk3 with hcrash | ⟨rk, hacq⟩
        · exact Or.inl ⟨k, (crash_reading (dR := dR) (dom := dom)).mp hcrash,
            hb_to_crash hk1 (hss hrw) ((crash_reading (dR := dR) (dom := dom)).mp hcrash),
            hb_from_crash hk2 ((crash_reading (dR := dR) (dom := dom)).mp hcrash) (hss hri)⟩
        · refine Or.inr ⟨k, rk, ev_of_run hacq, stepHb_read hR (StepHb.po hk1 hrw hacq rfl rfl rfl), ?_⟩
          exact hb_preempt hk2 hacq rfl rfl (fun kk hkk1 hkk2 hkc => by
            apply hcrw
            have hkB : (readX dom dR run).event kk = some .crash :=
              (crash_reading (dR := dR) (dom := dom)).mp hkc
            exact ⟨kk, hkB, hb_to_crash (Nat.lt_trans hk1 hkk1) (hss hrw) hkB,
              hb_from_crash hkk2 hkB (hss hri)⟩)
end Gabbro.Core.AB
