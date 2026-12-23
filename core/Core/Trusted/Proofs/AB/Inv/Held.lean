module

public import Core.Trusted.Proofs.AB.Runtime.Holds

/-
  Every handle a context of A holds while it has not ended was given to it by an earlier event of the
  reading (`Gives`: its allocation, a grant or share to it, or a protection by it) and not lost since
  (`Loses`). So when the context, or a confined outside party, uses a held handle at an event of its own,
  B finds that it holds the handle there (`Holds`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem toHandle_inj {a b : Cap} (h : toHandle a = toHandle b) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- The handle a step newly gives context `c`. -/
def NewHeld (s : State) (c : Ctx) (cap : Cap) : Step → Prop
  | .alloc c' base _ _ _ _ _ _ _ shp =>
      c' = c ∧ cap = { loc := base, gen := (s.cells base).elim 0 (fun cell => cell.gen + 1), write := true }
  | .allocFresh c' base _ _ _ _ _ _ _ _ _ =>
      c' = c ∧ cap = { loc := base, gen := (s.cells base).elim 0 (fun cell => cell.gen + 1), write := true }
  | .grant _ d cap' _ _ => d = c ∧ cap = cap'
  | .share _ d cap' _ => d = c ∧ cap = cap'
  | .protect c' via _ => c' = c ∧ cap = { via with write := false }
  | .preempt c₀ c' shp => c₀ = c ∧ c' ≠ c ∧ cap ∈ s.held c'
  | _ => False

theorem mem_filter_ne {cap via : Cap} {l : List Cap} (h : cap ∈ l.filter fun x => decide (x ≠ via)) :
    cap ∈ l ∧ cap ≠ via := by
  rw [List.mem_filter] at h
  refine ⟨h.1, fun he => ?_⟩
  have h2 := h.2
  rw [he, decide_eq_false (fun h' : via ≠ via => h' rfl)] at h2
  cases h2

/-- A held handle was held before the step or is newly given by it. -/
theorem held_sub (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (c : Ctx) (cap : Cap) (h : cap ∈ (Step.apply s r).held c) :
    cap ∈ s.held c ∨ NewHeld s c cap r := by
  cases r with
  | alloc c0 base size label kind purpose dur layout exec shp =>
    change cap ∈ (if c = c0 then (⟨base, (s.cells base).elim 0 (fun cell => cell.gen + 1), true⟩ : Cap) ::
      s.held c0 else s.held c) at h
    split at h
    · next hc =>
      subst hc
      rcases List.mem_cons.mp h with he | hm
      · exact Or.inr ⟨rfl, he⟩
      · exact Or.inl hm
    · exact Or.inl h
  | free c0 via dur shp =>
    change cap ∈ (if c = c0 then (s.held c0).filter (fun x => decide (x ≠ via)) else s.held c) at h
    split at h
    · next hc =>
      subst hc
      exact Or.inl (mem_filter_ne h).1
    · exact Or.inl h
  | quarantine c0 via =>
    change cap ∈ (if c = c0 then (s.held c0).filter (fun x => decide (x ≠ via)) else s.held c) at h
    split at h
    · next hc =>
      subst hc
      exact Or.inl (mem_filter_ne h).1
    · exact Or.inl h
  | revoke c0 via =>
    change cap ∈ (if c = c0 then (s.held c0).filter (fun x => decide (x ≠ via)) else s.held c) at h
    split at h
    · next hc =>
      subst hc
      exact Or.inl (mem_filter_ne h).1
    · exact Or.inl h
  | grant c0 d cap0 auth =>
    change cap ∈ (if c = d then s.given c0 d cap0 else
      (if c = c0 then (s.held c0).filter (fun x => decide (x ≠ cap0)) else s.held c)) at h
    split at h
    · next hd =>
      subst hd
      rcases mem_given.mp h with he | hm
      · exact Or.inr ⟨rfl, he⟩
      · exact Or.inl hm
    · split at h
      · next hc =>
        subst hc
        exact Or.inl (mem_filter_ne h).1
      · exact Or.inl h
  | share c0 d cap0 =>
    change cap ∈ (if c = d then s.given c0 d cap0 else s.held c) at h
    split at h
    · next hd =>
      subst hd
      rcases mem_given.mp h with he | hm
      · exact Or.inr ⟨rfl, he⟩
      · exact Or.inl hm
    · exact Or.inl h
  | protect c0 via =>
    change cap ∈ (if c = c0 then (s.held c0).map
        (fun x => if x.loc = via.loc ∧ x.gen = via.gen then { x with write := false } else x)
      else s.held c) at h
    split at h
    · next hc =>
      subst hc
      obtain ⟨a, ha, hfa⟩ := List.mem_map.mp h
      by_cases hav : a.loc = via.loc ∧ a.gen = via.gen
      · have hcap : cap = { via with write := false } := by
          rw [← hfa, if_pos hav]
          obtain ⟨la, ga, wa⟩ := a
          obtain ⟨lv, gv, wv⟩ := via
          simp only [Cap.mk.injEq] at hav ⊢
          exact ⟨hav.1, hav.2, trivial⟩
        exact Or.inr ⟨rfl, hcap⟩
      · rw [if_neg hav] at hfa
        rw [← hfa]
        exact Or.inl ha
    · exact Or.inl h
  | endCtx c0 =>
    change cap ∈ (if c = c0 then [] else s.held c) at h
    split at h
    · exact absurd h List.not_mem_nil
    · exact Or.inl h
  | crash =>
    change cap ∈ ([] : List Cap) at h
    exact absurd h List.not_mem_nil
  | preempt c0 c' =>
    change cap ∈ (if c = c' then [] else (if c = c0 then s.held c' ++ s.held c0 else s.held c)) at h
    split at h
    · exact absurd h List.not_mem_nil
    · next hcc =>
      split at h
      · next hc =>
        subst hc
        rcases List.mem_append.mp h with h1 | h2
        · exact Or.inr ⟨rfl, fun he => hcc he.symm, h1⟩
        · exact Or.inl h2
      · exact Or.inl h
  | switchDomain c0 d =>
    change cap ∈ (if c = c0 then [] else s.held c) at h
    split at h
    · exact absurd h List.not_mem_nil
    · exact Or.inl h
  | allocFresh c0 base size label kind purpose dur layout exec shp content =>
    change cap ∈ (if c = c0 then (⟨base, (s.cells base).elim 0 (fun cell => cell.gen + 1), true⟩ : Cap) ::
      s.held c0 else s.held c) at h
    split at h
    · next hc =>
      subst hc
      rcases List.mem_cons.mp h with he | hm
      · exact Or.inr ⟨rfl, he⟩
      · exact Or.inl hm
    · exact Or.inl h
  | resetDev d =>
    change cap ∈ (if c = d then [] else s.held c) at h
    split at h
    · exact absurd h List.not_mem_nil
    · exact Or.inl h
  | crashWarm =>
    change cap ∈ ([] : List Cap) at h
    exact absurd h List.not_mem_nil
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact Or.inl h

theorem readStep_preempt_inv {s : State} {evs : List Ev} {r : Step} {c c' : Ctx} {hs : List Handle}
    (hr : readStep s evs r = .preempt c c' hs shp) : r = .preempt c c' shp ∧ hs = (s.held c').map toHandle := by
  cases r with
  | preempt a b => cases hr; exact ⟨rfl, rfl⟩
  | _ => cases hr

theorem readStep_grant_inv {s : State} {evs : List Ev} {r : Step} {c d : Ctx} {h : Handle}
    {a : Option Nat} {shp : Nat}
    (hr : readStep s evs r = .grant c d h a shp) : ∃ cap auth, r = .grant c d cap auth shp ∧
      h = toHandle cap := by
  cases r with
  | grant c' d' cap auth shp' => cases hr; exact ⟨cap, auth, rfl, rfl⟩
  | _ => cases hr

theorem readStep_persist_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {h : Handle}
    (hr : readStep s evs r = .persist c h) : ∃ cap, r = .persist c cap ∧ h = toHandle cap := by
  cases r with
  | persist c' cap => cases hr; exact ⟨cap, rfl, rfl⟩
  | _ => cases hr

theorem readStep_free_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {h : Handle} {d shp : Nat}
    (hr : readStep s evs r = .free c h d shp) : ∃ cap shp, r = .free c cap d shp ∧ h = toHandle cap := by
  cases r with
  | free c' cap d' shp => cases hr; exact ⟨cap, shp, rfl, rfl⟩
  | _ => cases hr

theorem readStep_quarantine_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {h : Handle}
    (hr : readStep s evs r = .quarantine c h shp) : ∃ cap shp, r = .quarantine c cap shp ∧ h = toHandle cap := by
  cases r with
  | quarantine c' cap shp => cases hr; exact ⟨cap, shp, rfl, rfl⟩
  | _ => cases hr

theorem readStep_revoke_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {h : Handle}
    (hr : readStep s evs r = .revoke c h shp) : ∃ cap shp, r = .revoke c cap shp ∧ h = toHandle cap := by
  cases r with
  | revoke c' cap shp => cases hr; exact ⟨cap, shp, rfl, rfl⟩
  | _ => cases hr

theorem readStep_protect_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {h : Handle}
    (hr : readStep s evs r = .protect c h shp) : ∃ cap, r = .protect c cap shp ∧ h = toHandle cap := by
  cases r with
  | protect c' cap shp' => cases hr; exact ⟨cap, rfl, rfl⟩
  | _ => cases hr

/-- A handle a step takes from its context and that the context still holds after it was given again by
    the step; or the context has ended. -/
theorem lose_kept {s : State} {pre : List Ev} {r : Step} {x : Execution} {n : Nat} {c : Ctx} {cap : Cap}
    (hev : x.event n = some (readStep s pre r)) (hl : x.Loses c (toHandle cap) n)
    (h : cap ∈ (Step.apply s r).held c) : NewHeld s c cap r := by
  rcases hl with ⟨d, a, _, he⟩ | ⟨d, _, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨h0, _, he, hb0, hg0⟩ | ⟨_, he⟩ | he | he | he | ⟨c₀, hs, _, he⟩ | ⟨d, shp, he⟩ <;> rw [hev] at he <;>
    have he := Option.some.inj he
  · obtain ⟨cap0, auth, rfl, hh⟩ := readStep_grant_inv he
    have hc := toHandle_inj hh
    subst cap0
    change cap ∈ (if c = d then s.given c d cap else
      (if c = c then (s.held c).filter (fun x => decide (x ≠ cap)) else s.held c)) at h
    by_cases hcd : c = d
    · subst hcd
      exact ⟨rfl, rfl⟩
    · rw [if_neg hcd, if_pos rfl] at h
      exact absurd rfl (mem_filter_ne h).2
  · obtain ⟨cap0, _shp, rfl, hh⟩ := readStep_free_inv he
    have hc := toHandle_inj hh
    subst cap0
    change cap ∈ (if c = c then (s.held c).filter (fun x => decide (x ≠ cap)) else s.held c) at h
    rw [if_pos rfl] at h
    exact absurd rfl (mem_filter_ne h).2
  · obtain ⟨cap0, _shp, rfl, hh⟩ := readStep_quarantine_inv he
    have hc := toHandle_inj hh
    subst cap0
    change cap ∈ (if c = c then (s.held c).filter (fun x => decide (x ≠ cap)) else s.held c) at h
    rw [if_pos rfl] at h
    exact absurd rfl (mem_filter_ne h).2
  · obtain ⟨cap0, _shp, rfl, hh⟩ := readStep_revoke_inv he
    have hc := toHandle_inj hh
    subst cap0
    change cap ∈ (if c = c then (s.held c).filter (fun x => decide (x ≠ cap)) else s.held c) at h
    rw [if_pos rfl] at h
    exact absurd rfl (mem_filter_ne h).2
  · obtain ⟨cap0, rfl, hh⟩ := readStep_protect_inv he
    have hl : cap0.loc = cap.loc := by
      rw [hh] at hb0
      exact hb0
    have hg : cap0.gen = cap.gen := by
      rw [hh] at hg0
      exact hg0
    change cap ∈ (if c = c then (s.held c).map
        (fun x => if x.loc = cap0.loc ∧ x.gen = cap0.gen then { x with write := false } else x)
      else s.held c) at h
    rw [if_pos rfl] at h
    obtain ⟨a, _, hfa⟩ := List.mem_map.mp h
    by_cases hav : a.loc = cap0.loc ∧ a.gen = cap0.gen
    · have hcap : cap = { cap0 with write := false } := by
        rw [← hfa, if_pos hav]
        obtain ⟨la, ga, wa⟩ := a
        obtain ⟨lc, gc, wc⟩ := cap0
        simp only [Cap.mk.injEq] at hav ⊢
        exact ⟨hav.1, hav.2, trivial⟩
      exact ⟨rfl, hcap⟩
    · rw [if_neg hav] at hfa
      subst hfa
      exact (hav ⟨hl.symm, hg.symm⟩).elim
  · have hr := readStep_endCtx he
    subst hr
    change cap ∈ (if c = c then [] else s.held c) at h
    rw [if_pos rfl] at h
    exact absurd h List.not_mem_nil
  · have hr : r = .crash := by cases r <;> first | rfl | cases he
    subst hr
    change cap ∈ ([] : List Cap) at h
    exact absurd h List.not_mem_nil
  · have hr : r = .crashWarm := by cases r <;> first | rfl | cases he
    subst hr
    change cap ∈ ([] : List Cap) at h
    exact absurd h List.not_mem_nil
  · have hr : r = .resetDev c := by
      cases r with
      | resetDev d => cases he; rfl
      | _ => cases he
    subst hr
    change cap ∈ (if c = c then [] else s.held c) at h
    rw [if_pos rfl] at h
    exact absurd h List.not_mem_nil
  · obtain ⟨rfl, -⟩ := readStep_preempt_inv he
    change cap ∈ (if c = c then [] else _) at h
    rw [if_pos rfl] at h
    exact absurd h List.not_mem_nil
  · have hr : r = .switchDomain c d shp := by
      cases r with
      | switchDomain c' d' shp' => cases he; rfl
      | _ => cases he
    subst hr
    change cap ∈ (if c = c then [] else s.held c) at h
    rw [if_pos rfl] at h
    exact absurd h List.not_mem_nil

/-- A newly given handle is given by the event of the step. -/
theorem new_gives {s : State} {pre : List Ev} {r : Step} {x : Execution} {n : Nat} {c : Ctx} {cap : Cap}
    (hev : x.event n = some (readStep s pre r)) (hnew : NewHeld s c cap r) : x.Gives c (toHandle cap) n := by
  cases r with
  | alloc c0 base size label kind purpose dur layout exec shp =>
    obtain ⟨rfl, rfl⟩ := hnew
    exact Or.inl ⟨size, _, label, _, purpose, dur, _, shp, hev, rfl⟩
  | allocFresh c0 base size label kind purpose dur layout exec shp content =>
    obtain ⟨rfl, rfl⟩ := hnew
    exact Or.inr (Or.inl ⟨size, _, label, _, purpose, dur, _, shp, _, hev, rfl⟩)
  | grant c0 d cap0 auth shp =>
    obtain ⟨rfl, rfl⟩ := hnew
    exact Or.inr (Or.inr (Or.inl ⟨c0, _, shp, hev⟩))
  | share c0 d cap0 shp =>
    obtain ⟨rfl, rfl⟩ := hnew
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, shp, hev⟩)))
  | protect c0 via shp =>
    obtain ⟨rfl, rfl⟩ := hnew
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle via, shp, hev, rfl, rfl, rfl⟩))))
  | preempt c0 c' shp =>
    obtain ⟨rfl, hne, hm⟩ := hnew
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c', _, shp, hev, hne, List.mem_map_of_mem hm⟩))))
  | _ => exact hnew.elim

/-- Every handle a context holds was given to it by an earlier event and not lost since. -/
theorem held_inv' (dom : Ctx → Domain) (run : Run) (domB : Ctx → Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ c cap, cap ∈ ((State.empty dom dR).after (run.take n)).held c →
      ∃ g, g < n ∧ (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).Gives c (toHandle cap) g ∧
        ∀ l, g < l → l < n → ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).Loses c (toHandle cap) l := by
  intro n
  induction n with
  | zero =>
    intro _ c cap h
    exact absurd h List.not_mem_nil
  | succ n ih =>
    intro hn c cap h
    have hnl : n < run.length := by omega
    have hev : (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).event n =
        some (readStep ((State.empty dom dR).after (run.take n)) (readRun (State.empty dom dR) [] (run.take n)) run[n]) :=
      readRun_get _ run n hnl
    rw [after_succ _ run hnl] at h
    by_cases hnew : NewHeld ((State.empty dom dR).after (run.take n)) c cap run[n]
    · exact ⟨n, by omega, new_gives hev hnew, fun l h1 h2 => absurd h2 (by omega)⟩
    · have hold := (held_sub _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) c cap h).resolve_right hnew
      obtain ⟨g, hg, hgive, hnone⟩ := ih (by omega) c cap hold
      refine ⟨g, by omega, hgive, fun l h1 h2 hl => ?_⟩
      by_cases hln : l = n
      · subst hln
        exact hnew (lose_kept hev hl h)
      · exact hnone l h1 (by omega) hl

/-- Every handle a context holds while it has not ended was given to it by an earlier event and not lost
    since. -/
theorem held_inv (dom : Ctx → Domain) (run : Run) (domB : Ctx → Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) (n : Nat) (hn : n ≤ run.length) (c : Ctx)
    (cap : Cap) (h : cap ∈ ((State.empty dom dR).after (run.take n)).held c)
    (_ : ((State.empty dom dR).after (run.take n)).ended c = false) :
    ∃ g, g < n ∧ (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).Gives c (toHandle cap) g ∧
      ∀ l, g < l → l < n → ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).Loses c (toHandle cap) l :=
  held_inv' dom run domB hres n hn c cap h

/-- An event that loses a handle of a context is an event of that context, a crash, or a forced exit of the
    context by another. -/
theorem loses_ctx {x : Execution} {c : Ctx} {h : Handle} {l : Nat} (hl : x.Loses c h l) :
    (∃ e, x.event l = some e ∧ e.ctx = c ∧ e.ofHw = false) ∨ x.event l = some .crash ∨
      x.event l = some .crashWarm ∨ ∃ c₀ hs shp, x.event l = some (.preempt c₀ c hs shp) := by
  rcases hl with ⟨d, a, _, he⟩ | ⟨d, _, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨h0, _, he, -, -⟩ | ⟨_, he⟩ | he | he | he | ⟨c₀, hs, shp, he⟩ | ⟨d, _, he⟩
  all_goals first
    | exact Or.inl ⟨_, he, rfl, rfl⟩ | exact Or.inr (Or.inl he) | exact Or.inr (Or.inr (Or.inl he)) |
      exact Or.inr (Or.inr (Or.inr ⟨c₀, hs, shp, he⟩))

/-- A handle given before `n` and not lost before `n` is held at an event `i` of the context or a crash from
    `n` on, if the context has no event in between and is not forced out in between. -/
theorem holds_of_given {evs : List Ev} {domB : Ctx → Nat}
    (hsw : ∀ i j, Sw (Execution.ofList evs domB dR (ua0 := ua)) i j → i < j) {c : Ctx} {h : Handle} {n i g : Nat} {e : Ev}
    (hni : n ≤ i) (hi : (Execution.ofList evs domB dR (ua0 := ua)).event i = some e) (hctx : Mine c e)
    (hnoc : ∀ l e', n ≤ l → l < i → (Execution.ofList evs domB dR (ua0 := ua)).event l = some e' → ¬ Mine c e')
    (hg : g < n) (hgive : (Execution.ofList evs domB dR (ua0 := ua)).Gives c h g)
    (hnone : ∀ l, g < l → l < n → ¬ (Execution.ofList evs domB dR (ua0 := ua)).Loses c h l)
    (hnop : ∀ l c₀ hs shp, n ≤ l → l < i → (Execution.ofList evs domB dR (ua0 := ua)).event l ≠ some (.preempt c₀ c hs shp) := by
      intro l _ _ _ h1 h2; exact absurd h2 (by omega))
    (hncw : ∀ l, n ≤ l → l < i → (Execution.ofList evs domB dR (ua0 := ua)).event l ≠ some Ev.crashWarm := by
      intro l h1 h2 _; exact absurd h2 (by omega)) :
    (Execution.ofList evs domB dR (ua0 := ua)).Holds c h i := by
  have hgi : g < i := by omega
  have hb : Hb (Execution.ofList evs domB dR (ua0 := ua)) g i := by
    rcases (mine_iff.mp hctx) with hctx | hcr
    rotate_left
    · have hg' : (evs[g]?).isSome = true := by
        rcases hgive with ⟨_, _, _, _, _, _, _, _, hgv, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hgv, _⟩ |
          ⟨_, _, _, hgv⟩ | ⟨_, _, hgv⟩ | ⟨_, _, hgv, _⟩ | ⟨_, _, _, hgv, _⟩ <;>
          exact Option.isSome_iff_exists.mpr ⟨_, hgv⟩
      rcases hcr with rfl | rfl
      · exact hb_to_crash hgi hg' hi
      · exact hb_to_crashWarm hgi hg' hi
    rcases hgive with ⟨size, owner, label, kind, purpose, dur, _, _, hgv, _⟩ |
      ⟨size, owner, label, kind, purpose, dur, _, _, _, hgv, _⟩ | ⟨d, a, _, hgv⟩ | ⟨d, _, hgv⟩ |
      ⟨h0, _, hgv, _, _⟩ | ⟨c', hs, _, hgv, _⟩
    · exact Hb.po ⟨hgi, _, _, hgv, hi, hctx.1.symm, rfl, hctx.2⟩
    · exact Hb.po ⟨hgi, _, _, hgv, hi, hctx.1.symm, rfl, hctx.2⟩
    · exact Hb.sw (Or.inr (Or.inl ⟨hgi, Or.inr (Or.inl ⟨d, c, h, a, _, e, hgv, hi, hctx⟩)⟩))
    · exact Hb.sw (Or.inr (Or.inl ⟨hgi, Or.inr (Or.inr (Or.inr (Or.inl ⟨d, c, h, _, e, hgv, hi, hctx⟩)))⟩))
    · exact Hb.po ⟨hgi, _, _, hgv, hi, hctx.1.symm, rfl, hctx.2⟩
    · exact Hb.po ⟨hgi, _, _, hgv, hi, hctx.1.symm, rfl, hctx.2⟩
  refine ⟨g, hb, hgive, fun l hgl hli hl => ?_⟩
  have h1 := hb_forward_of (ofList_po_forward _ domB) hsw hgl
  have h2 := hb_forward_of (ofList_po_forward _ domB) hsw hli
  by_cases hln : l < n
  · exact hnone l h1 hln hl
  · rcases loses_ctx hl with ⟨e', he', hc', hf'⟩ | hcr | hcrw | ⟨c₀, hs, shp, hpe⟩
    · exact hnoc l e' (by omega) h2 he' (Or.inl ⟨hc', hf'⟩)
    · exact hnoc l .crash (by omega) h2 hcr (Or.inr rfl)
    · exact hncw l (by omega) (hb_forward_of (ofList_po_forward _ domB) hsw hli) hcrw
    · exact hnop l c₀ hs shp (by omega) h2 hpe

end Gabbro.Core.AB
