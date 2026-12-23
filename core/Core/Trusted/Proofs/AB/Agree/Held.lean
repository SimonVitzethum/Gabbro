module

public import Core.Trusted.Proofs.AB.Agree.Memory.Memory

/-
  A handle B finds held by a context at an event of the context is in A's list of the context's handles
  there: the event that gave it put it into the list, and only a step of the context that loses it, which
  B would see between the giving and the event, takes it out again.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The step makes the context `c` lose the handle `cap` from its list. -/
def LosesStep (r : Step) (c : Ctx) (cap : Cap) : Prop :=
  (∃ d shp, r = .free c cap d shp) ∨ (∃ d a shp, r = .grant c d cap a shp ∧ d ≠ c) ∨ (∃ shp, r = .quarantine c cap shp) ∨
    (∃ via shp, r = .protect c via shp ∧ cap.loc = via.loc ∧ cap.gen = via.gen) ∨ (∃ shp, r = .revoke c cap shp) ∨ (∃ shp, r = .endCtx c shp) ∨ r = .crash ∨ r = .crashWarm ∨ r = .resetDev c ∨ (∃ c₀ shp, r = .preempt c₀ c shp) ∨
    ∃ d shp, r = .switchDomain c d shp

/-- A step keeps a handle in a context's list unless it makes the context lose it. -/
theorem apply_held_keep (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) {c : Ctx} {cap : Cap} (hc : cap ∈ s.held c) :
    cap ∈ (Step.apply s r).held c ∨ LosesStep r c cap := by
  cases r with
  | alloc c' b sz lb kd p du ly ex shp =>
    left
    show cap ∈ (if c = c' then _ else s.held c)
    split
    · next h => subst h; exact List.mem_cons_of_mem _ hc
    · exact hc
  | allocFresh c' b sz lb kd p du ly ex shp content =>
    left
    show cap ∈ (if c = c' then _ else s.held c)
    split
    · next h => subst h; exact List.mem_cons_of_mem _ hc
    · exact hc
  | free c' via d shp =>
    show cap ∈ (if c = c' then _ else s.held c) ∨ _
    split
    · next h =>
      subst h
      by_cases hv : cap = via
      · subst hv
        exact Or.inr (Or.inl ⟨d, shp, rfl⟩)
      · exact Or.inl (List.mem_filter.mpr ⟨hc, decide_eq_true hv⟩)
    · exact Or.inl hc
  | grant c' d' cap' a shp' =>
    show cap ∈ (if c = d' then _ else (if c = c' then _ else s.held c)) ∨ _
    split
    · next h => subst h; exact Or.inl (mem_given.mpr (Or.inr hc))
    · next hd =>
      split
      · next h =>
        subst h
        by_cases hv : cap = cap'
        · subst hv
          exact Or.inr (Or.inr (Or.inl ⟨d', a, shp', rfl, fun e => hd e.symm⟩))
        · exact Or.inl (List.mem_filter.mpr ⟨hc, decide_eq_true hv⟩)
      · exact Or.inl hc
  | quarantine c' via shp =>
    show cap ∈ (if c = c' then _ else s.held c) ∨ _
    split
    · next h =>
      subst h
      by_cases hv : cap = via
      · subst hv
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
      · exact Or.inl (List.mem_filter.mpr ⟨hc, decide_eq_true hv⟩)
    · exact Or.inl hc
  | protect c' via shp =>
    show cap ∈ (if c = c' then _ else s.held c) ∨ _
    split
    · next h =>
      subst h
      by_cases hv : cap.loc = via.loc ∧ cap.gen = via.gen
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨via, shp, rfl, hv⟩))))
      · exact Or.inl (List.mem_map.mpr ⟨cap, hc, if_neg hv⟩)
    · exact Or.inl hc
  | revoke c' via shp =>
    show cap ∈ (if c = c' then _ else s.held c) ∨ _
    split
    · next h =>
      subst h
      by_cases hv : cap = via
      · subst hv
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))
      · exact Or.inl (List.mem_filter.mpr ⟨hc, decide_eq_true hv⟩)
    · exact Or.inl hc
  | endCtx c' shp =>
    show cap ∈ (if c = c' then _ else s.held c) ∨ _
    split
    · next h =>
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))))
    · exact Or.inl hc
  | share c' d' cap' shp' =>
    left
    show cap ∈ (if c = d' then _ else s.held c)
    split
    · next h => subst h; exact mem_given.mpr (Or.inr hc)
    · exact hc
  | resetDev d =>
    show cap ∈ (if c = d then [] else s.held c) ∨ _
    split
    · next h =>
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    · exact Or.inl hc
  | crashWarm => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | crash => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | preempt c₀ c' shp =>
    show cap ∈ (if c = c' then [] else (if c = c₀ then s.held c' ++ s.held c₀ else s.held c)) ∨ _
    split
    · next h =>
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, shp, rfl⟩))))))))))
    · split
      · next h =>
        subst h
        exact Or.inl (List.mem_append_right _ hc)
      · exact Or.inl hc
  | switchDomain c' d shp =>
    show cap ∈ (if c = c' then [] else s.held c) ∨ _
    split
    · next h =>
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨d, shp, rfl⟩)))))))))))
    · exact Or.inl hc
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact Or.inl hc

/-- A step that makes a context lose a handle is read as an event by which B sees it lose it. -/
theorem loses_read {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {cap : Cap} (hk : k < run.length)
    (h : LosesStep run[k] c cap) : (readX dom dR ua run).Loses c (toHandle cap) k := by
  have hr : run[k]? = some run[k] := List.getElem?_eq_getElem hk
  rcases h with ⟨d, shp, he⟩ | ⟨d, a, shp, he, _⟩ | ⟨_shp, he⟩ | ⟨via, _shp, he, hloc, hgen⟩ | ⟨_shp, he⟩ | ⟨_shp, he⟩ | he | he | he | ⟨c₀, _shp, he⟩ | ⟨d, _shp, he⟩ <;> rw [he] at hr
  · exact Or.inr (Or.inl ⟨d, shp, ev_of_run hr⟩)
  · exact Or.inl ⟨d, _, _, ev_of_run hr⟩
  · exact Or.inr (Or.inr (Or.inl ⟨_, ev_of_run hr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle via, _, ev_of_run hr, hloc.symm, hgen.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ev_of_run hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ev_of_run hr⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ev_of_run hr)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ev_of_run hr))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ev_of_run hr)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, _, _, ev_of_run hr⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨d, _, ev_of_run hr⟩))))))))))

/-- A handle in a context's list right after an event stays there to `i` while B sees the context not
    lose it in between. -/
theorem held_stays {dom : Ctx → Domain} {run : Run} {s i : Nat} {c : Ctx} {cap : Cap}
    (hres : ∀ snap : Snap, Step.restore snap ∉ run)
    (hnl : ∀ k, s < k → k < i → ¬ (readX dom dR ua run).Loses c (toHandle cap) k) (hi : i ≤ run.length) :
    ∀ d, s + 1 + d ≤ i → cap ∈ ((State.empty dom dR).after (run.take (s + 1))).held c →
      cap ∈ ((State.empty dom dR).after (run.take (s + 1 + d))).held c := by
  intro d
  induction d with
  | zero => intro _ h; exact h
  | succ d ih =>
    intro hd h
    have hk : s + 1 + d < run.length := by omega
    rw [show s + 1 + (d + 1) = s + 1 + d + 1 from rfl, after_succ _ run hk]
    rcases apply_held_keep _ run[s + 1 + d] (fun snap heq => hres snap (heq ▸ List.getElem_mem hk)) (ih (by omega) h) with h' | hl
    · exact h'
    · exact (hnl _ (by omega) (by omega) (loses_read hk hl)).elim

/-- Every later event of the context a handle was given to happens after the giving. -/
theorem gives_before {dom : Ctx → Domain} {run : Run} {c : Ctx} {h : Handle} {s k : Nat} {e' : Ev}
    (hg : (readX dom dR ua run).Gives c h s) (hsk : s < k)
    (hek : (readX dom dR ua run).event k = some e') (hck : e'.ctx = c) (hfk : e'.ofHw = false) :
    Hb (readX dom dR ua run) s k := by
  rcases hg with ⟨_, _, _, _, _, _, _, shp, hes, _⟩ | ⟨_, _, _, _, _, _, _, shp, _, hes, _⟩ | ⟨d, a, shp2, hes⟩ |
    ⟨d, shp2, hes⟩ | ⟨h0, _, hes, _, _⟩ | ⟨c3, hs3, _shp, hes, _, _⟩
  · exact Hb.po ⟨hsk, _, _, hes, hek, hck.symm, rfl, hfk⟩
  · exact Hb.po ⟨hsk, _, _, hes, hek, hck.symm, rfl, hfk⟩
  · exact Hb.sw (Or.inr (Or.inl ⟨hsk, Or.inr (Or.inl ⟨d, c, h, a, shp2, e', hes, hek, hck, hfk⟩)⟩))
  · exact Hb.sw (Or.inr (Or.inl ⟨hsk, Or.inr (Or.inr (Or.inr (Or.inl ⟨d, c, h, shp2, e', hes, hek, hck, hfk⟩)))⟩))
  · exact Hb.po ⟨hsk, _, _, hes, hek, hck.symm, rfl, hfk⟩
  · exact Hb.po ⟨hsk, _, _, hes, hek, hck.symm, rfl, hfk⟩

/-- A later forced exit of the context a handle was given to happens after the giving. -/
theorem gives_forced {dom : Ctx → Domain} {run : Run} {c c₀ : Ctx} {h : Handle} {hs : List Handle} {s k shp : Nat}
    (hg : (readX dom dR ua run).Gives c h s) (hsk : s < k)
    (hek : (readX dom dR ua run).event k = some (.preempt c₀ c hs shp)) : Hb (readX dom dR ua run) s k := by
  have fin : ∀ e, (readX dom dR ua run).event s = some e →
      ((e.ctx = c ∧ e.ofHw = false) ∨ (∃ c₁ h1 a1 shp1, e = .grant c₁ c h1 a1 shp1) ∨
        ∃ c₁ h1 shp1, e = .share c₁ c h1 shp1) → Hb (readX dom dR ua run) s k := fun e hes hc =>
    Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsk, Or.inl ⟨c₀, c, hs, e, shp, hek, hes, hc⟩⟩)))))
  rcases hg with ⟨_, _, _, _, _, _, _, shp, hes, _⟩ | ⟨_, _, _, _, _, _, _, shp, _, hes, _⟩ | ⟨d, a, shp2, hes⟩ |
    ⟨d, shp2, hes⟩ | ⟨h0, _, hes, _, _⟩ | ⟨c3, hs3, _shp, hes, _, _⟩
  · exact fin _ hes (Or.inl ⟨rfl, rfl⟩)
  · exact fin _ hes (Or.inl ⟨rfl, rfl⟩)
  · exact fin _ hes (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))
  · exact fin _ hes (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
  · exact fin _ hes (Or.inl ⟨rfl, rfl⟩)
  · exact fin _ hes (Or.inl ⟨rfl, rfl⟩)

/-- A handle B sees not lost between its giving at `s` and `i` is lost at no index between them, when the
    events of the context before `i` happen before `i` and the context has not ended there, or every forced exit of it
    before `i` happens before `i`. -/
theorem kept_between {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {s i : Nat} {c : Ctx} {h : Handle} (hil : i < run.length) (hg : (readX dom dR ua run).Gives c h s) (hsi' : s < i)
    (hnl : ∀ l, Hb (readX dom dR ua run) s l → Hb (readX dom dR ua run) l i → ¬ (readX dom dR ua run).Loses c h l)
    (hown : ∀ k e', k < i → (readX dom dR ua run).event k = some e' → e'.ctx = c → e'.ofHw = false →
      Hb (readX dom dR ua run) k i)
    (hnend : ((State.empty dom dR).after (run.take i)).ended c = false ∨ ∀ k c₀ hs shp, k < i →
      (readX dom dR ua run).event k = some (.preempt c₀ c hs shp) → Hb (readX dom dR ua run) k i) :
    ∀ k, s < k → k < i → ¬ (readX dom dR ua run).Loses c h k := by
  intro k h1 h2 hlos
  have hsr : ((readRun (State.empty dom dR) [] run)[s]?).isSome = true :=
    isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
  have hir : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true :=
    isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
  rcases loses_ctx hlos with ⟨e', hek, hck, hfk⟩ | hcr | hcrw | ⟨c₀, hs, _shp, hpk⟩
  · exact hnl k (gives_before hg h1 hek hck hfk) (hown k e' h2 hek hck hfk) hlos
  · exact hnl k (hb_to_crash h1 hsr hcr) (hb_from_crash h2 hcr hir) hlos
  · exact hnl k (hb_to_crashWarm h1 hsr hcrw) (hb_from_crashWarm h2 hcrw hir) hlos
  · rcases hnend with hnend | hforce
    rotate_left
    · exact hnl k (gives_forced hg h1 hpk) (hforce k _ _ _ h2 hpk) hlos
    -- a forced exit at `k` ends the context, so a crash lies between it and `i`
    obtain ⟨hkl, hst⟩ := reading_at (hpk : (readRun (State.empty dom dR) [] run)[k]? = _)
    obtain ⟨hrr, _⟩ := readStep_preempt_inv hst.symm
    have hin : ((State.empty dom dR).after (run.take (k + 1))).ended c = true := by
      rw [after_succ _ run hkl, hrr]
      show (upd _ c true) c = true
      unfold upd
      rw [if_pos rfl]
    obtain ⟨m, hm1, hm2, hm3⟩ := crash_between_of_ended (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
      hin (i - (k + 1)) (by omega) (by rw [show k + 1 + (i - (k + 1)) = i by omega]; exact hnend)
    rcases hm3 with hm3 | hm3
    · have hcr := (crash_reading (dR := dR) (dom := dom)).mp hm3
      exact hnl m (hb_to_crash (by omega) hsr hcr) (hb_from_crash (by omega) hcr hir)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcr)))))))
    · have hcr := (crashWarm_reading (dR := dR) (dom := dom)).mp hm3
      exact hnl m (hb_to_crashWarm (by omega) hsr hcr) (hb_from_crashWarm (by omega) hcr hir)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcr))))))))

/-- A handle B finds given to `c` at an event is in A's list of `c`'s handles right after it. -/
theorem gives_to_held {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {s : Nat} {c : Ctx} {h : Handle} (hsl : s < run.length) (hg : (readX dom dR ua run).Gives c h s) :
    ∃ cap, cap ∈ ((State.empty dom dR).after (run.take (s + 1))).held c ∧ toHandle cap = h := by
  have finish : ∀ cap, toHandle cap = h → cap ∈ ((State.empty dom dR).after (run.take (s + 1))).held c →
      ∃ cap, cap ∈ ((State.empty dom dR).after (run.take (s + 1))).held c ∧ toHandle cap = h :=
    fun cap hcap hin => ⟨cap, hin, hcap⟩
  rw [after_succ _ run hsl] at finish ⊢
  rcases hg with ⟨size, o, lb, kd, p, du, ly, shp, hes, hw⟩ |
    ⟨size, o, lb, kd, p, du, ly, shp, content, hes, hw⟩ | ⟨d, a, shp2, hes⟩ | ⟨d, shp2, hes⟩ |
    ⟨h0, _, hes, hb0, hg0, hw0⟩ | ⟨c3, hs3, _shp, hes, hne, hm3⟩
  · obtain ⟨kd', ex, shp, hrs, hgen, _⟩ := run_alloc_of hes
    rw [List.getElem?_eq_getElem hsl] at hrs
    refine finish ⟨h.base, h.gen, true⟩ ?_ ?_
    · show (⟨h.base, h.gen, true⟩ : Handle) = h
      cases h with
      | mk b g w => rw [show w = true from hw]
    · rw [Option.some.inj hrs]
      show _ ∈ (if c = c then _ else _)
      rw [if_pos rfl, hgen]
      exact List.mem_cons_self ..
  · obtain ⟨kd', ex, shp, content, hrs, hgen, _⟩ := run_allocFresh_of hes
    rw [List.getElem?_eq_getElem hsl] at hrs
    refine finish ⟨h.base, h.gen, true⟩ ?_ ?_
    · show (⟨h.base, h.gen, true⟩ : Handle) = h
      cases h with
      | mk b g w => rw [show w = true from hw]
    · rw [Option.some.inj hrs]
      show _ ∈ (if c = c then _ else _)
      rw [if_pos rfl, hgen]
      exact List.mem_cons_self ..
  · obtain ⟨cap, a', _, hrs, hcap⟩ := run_grant_of hes
    rw [List.getElem?_eq_getElem hsl] at hrs
    refine finish cap hcap ?_
    rw [Option.some.inj hrs]
    show _ ∈ (if c = c then _ else _)
    rw [if_pos rfl]
    exact mem_given.mpr (Or.inl rfl)
  · obtain ⟨cap, _, hrs, hcap⟩ := run_share_of hes
    rw [List.getElem?_eq_getElem hsl] at hrs
    refine finish cap hcap ?_
    rw [Option.some.inj hrs]
    show _ ∈ (if c = c then _ else _)
    rw [if_pos rfl]
    exact mem_given.mpr (Or.inl rfl)
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    have hv : via ∈ ((State.empty dom dR).after (run.take s)).held c := (usable_of_use hR hrs rfl).1
    rw [List.getElem?_eq_getElem hsl] at hrs
    refine finish { via with write := false } ?_ ?_
    · have hl : via.loc = h.base := (congrArg Handle.base hvia).trans hb0
      have hgg : via.gen = h.gen := (congrArg Handle.gen hvia).trans hg0
      show (⟨via.loc, via.gen, false⟩ : Handle) = h
      rw [hl, hgg, ← hw0]
    · rw [Option.some.inj hrs]
      show _ ∈ (if c = c then _ else _)
      rw [if_pos rfl]
      exact List.mem_map.mpr ⟨via, hv, if_pos ⟨rfl, rfl⟩⟩
  · obtain ⟨_, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hm3
    obtain ⟨cap, hcap, hch⟩ := List.mem_map.mp hm3
    refine finish cap hch ?_
    rw [hrr]
    show cap ∈ (if c = c3 then [] else (if c = c then _ ++ _ else _))
    rw [if_neg (fun h => hne h.symm), if_pos rfl]
    exact List.mem_append_left _ hcap

/-- A handle B finds held by `c` at an event of `c` is in A's list of `c`'s handles there. -/
theorem holds_to_held {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {h : Handle} {e : Ev} (he : (readX dom dR ua run).event i = some e) (hctx : e.ctx = c)
    (hhw : e.ofHw = false) (hh : (readX dom dR ua run).Holds c h i)
    (hnend : ((State.empty dom dR).after (run.take i)).ended c = false) :
    ∃ cap, cap ∈ ((State.empty dom dR).after (run.take i)).held c ∧ toHandle cap = h := by
  obtain ⟨s, hsi, hg, hnl⟩ := hh
  have hsi' := hR.hb _ _ hsi
  have hil : i < run.length := (reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)).1
  have hnl' : ∀ cap, toHandle cap = h → ∀ k, s < k → k < i → ¬ (readX dom dR ua run).Loses c (toHandle cap) k := by
    intro cap hcap
    rw [hcap]
    exact kept_between hR hil hg hsi' hnl
      (fun k e' h2 hek hck hfk => Hb.po ⟨h2, _, _, hek, he, hck.trans hctx.symm, hfk, hhw⟩) (Or.inl hnend)
  have hsl : s < run.length := by omega
  have finish : ∀ cap, toHandle cap = h → cap ∈ ((State.empty dom dR).after (run.take (s + 1))).held c →
      ∃ cap, cap ∈ ((State.empty dom dR).after (run.take i)).held c ∧ toHandle cap = h := by
    intro cap hcap hin
    have := held_stays (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (hnl' cap hcap) (Nat.le_of_lt hil) (i - (s + 1)) (by omega) hin
    rw [show s + 1 + (i - (s + 1)) = i by omega] at this
    exact ⟨cap, this, hcap⟩
  obtain ⟨cap, hin, hcap⟩ := gives_to_held hR hsl hg
  exact finish cap hcap hin

end Gabbro.Core.AB
