module

public import Core.Trusted.Proofs.K3.NoiseB
public import Core.Trusted.Proofs.Ideal.IdealSound
public import Core.Trusted.Proofs.Ideal.LawfulB
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The gate for assignment A3 (the `implB` refinement leg for `p0`): the leg is false. The execution
  `xNoise` of `NoiseB` (a send of context `0`, a hardware noise event, its tick and its touch) is an
  execution of `p0` under hardware holding the selected rows, and no ideal run groups its four steps:
  the send can only end its unit where the next step of context `0` is visible, but the tick after
  the noise is invisible, and the noise step itself stands in no unit of context `0` (it is no error,
  probe, peek or mid step), so the send is at most a beginning of a unit; the noise then does not
  release context `0`, and its tick can never be taken. This file proves `implB_refines_p0_false`.
-/

/-- The actor of a send label of context `0` is `some 0` when context `0` is no outside party. -/
theorem actor_sendU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (hout : out 0 = false) (s : List Ev) (v : Bool) :
    (implB E out dur).actor s (some (sendEvN.untimed, v)) = some 0 := by
  change (if sendEvN.untimed.ofEnv out then none else some sendEvN.untimed.ctx) = some 0
  change (if out 0 then none else some 0) = some 0
  simp only [hout, Bool.false_eq_true, ↓reduceIte]

/-- The actor of a noise label is the environment (`none`). -/
theorem actor_noiseU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (s : List Ev) (v : Bool) :
    (implB E out dur).actor s (some (noiseEvN.untimed, v)) = none := by
  change (if noiseEvN.untimed.ofEnv out then none else some noiseEvN.untimed.ctx) = none
  change (if true then none else some 0) = (none : Option Nat)
  rfl

/-- The actor of a tick label of context `0` is `some 0` when context `0` is no outside party. -/
theorem actor_tickU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (hout : out 0 = false) (s : List Ev) (v : Bool) :
    (implB E out dur).actor s (some (tickEvN.untimed, v)) = some 0 := by
  change (if tickEvN.untimed.ofEnv out then none else some tickEvN.untimed.ctx) = some 0
  change (if out 0 then none else some 0) = some 0
  simp only [hout, Bool.false_eq_true, ↓reduceIte]

/-- A noise label is no error step. -/
theorem error_noiseU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (v : Bool) :
    (implB E out dur).error (some (noiseEvN.untimed, v)) = false := rfl

/-- A noise label is no probe. -/
theorem probe_noiseU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (v : Bool) :
    (implB E out dur).probe (some (noiseEvN.untimed, v)) = none := rfl

/-- A noise label is no peek. -/
theorem peek_noiseU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (v : Bool) :
    (implB E out dur).peek (some (noiseEvN.untimed, v)) = false := rfl

/-- A noise label is no mid step of any context. -/
theorem mid_noiseU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (s : List Ev) (v : Bool) :
    (implB E out dur).mid s (some (noiseEvN.untimed, v)) = none := rfl

/-- A noise label forces no context out. -/
theorem forces_noiseU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (v : Bool) :
    (implB E out dur).forces (some (noiseEvN.untimed, v)) = none := rfl

/-- A noise label does not end every context. -/
theorem endsAll_noiseU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (v : Bool) :
    (implB E out dur).endsAll (some (noiseEvN.untimed, v)) = false := rfl

/-- The visibility of a tick label is its shown flag. -/
theorem visible_tickU {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (v : Bool) :
    (implB E out dur).visible (some (tickEvN.untimed, v)) = v := rfl

/-- The tick of the send instruction after the send alone is not shown: no answer arrived since the
    previous reading point. -/
theorem shown_tick_send {out : Ctx → Bool} {dur : Option (Nat × Nat)} (hout : out 0 = false) :
    tickEvN.shown out dur [sendEvN] = false := by
  change (out 0 || arrivedSince [sendEvN] 0) = false
  rw [hout]
  rfl

/-- An event whose untimed reading is the send event is an effect of context `0`. -/
theorem effectsOf_send_untimed {e : Ev} (h : e.untimed = sendEvN.untimed) :
    e.effectsOf 0 = true := by
  cases e with
  | send c m ch rel auth =>
      simp only [Ev.untimed, sendEvN, Ev.send.injEq] at h
      obtain ⟨rfl, -, -, -, -⟩ := h
      rfl
  | _ => simp only [Ev.untimed, sendEvN, reduceCtorEq] at h

/-- A path of machine B appends its events to the start state. -/
theorem implB_path_append : ∀ {E : Execution → Prop} {out : Ctx → Bool}
    {dur : Option (Nat × Nat)} {P : List Ev → Option (Ev × Bool) → Prop} {s t : List Ev}
    {ls' : List (Option (Ev × Bool))},
    Path (implB E out dur) P s ls' t → ∃ evs, t = s ++ evs
  | _, _, _, _, _, _, _, .nil s => ⟨[], (List.append_nil _).symm⟩
  | _, _, _, _, _, _, _, .cons hs _ rest =>
      match implB_path_append rest with
      | ⟨evs, hevs⟩ =>
          match hs with
          | ⟨e, x, hx, hst, hu, hl⟩ => ⟨[e] ++ evs, by rw [hevs, hu]; exact List.append_assoc _ _ _⟩

/-- The first event of a nonempty path of machine B, and the rest of the end state. -/
theorem implB_path_first {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    {P : List Ev → Option (Ev × Bool) → Prop} {s t : List Ev} {l : Option (Ev × Bool)}
    {ls : List (Option (Ev × Bool))}
    (h : Path (implB E out dur) P s (l :: ls) t) :
    ∃ e evs, l = some (e.untimed, e.shown out dur s) ∧ t = s ++ e :: evs := by
  rcases Path.inv h with ⟨h1, -⟩ | ⟨l0, u1, ms, hls, hs0, -, hrest0⟩
  · exact absurd h1 (List.cons_ne_nil _ _)
  · injection hls with hl0 _
    subst hl0
    obtain ⟨e, x, hx, hst, hu, hl⟩ := hs0
    obtain ⟨evs, hevs⟩ := implB_path_append hrest0
    exact ⟨e, evs, hl, by rw [hevs, hu]; exact List.append_assoc _ _ _⟩

/-- Context `0` is not at a unit end after a send event alone: the tick step of the plain
    execution is a step of context `0` there and is invisible. -/
theorem not_done_send {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    {e0 : Ev} (heu0 : e0.untimed = sendEvN.untimed) (hout : out 0 = false) (hyE : E xPlain) :
    ¬ IdealRun.Done (implB E out dur) 0 [e0] := by
  intro hdone
  have hshown : tickEvN.shown out dur [e0] = false := by
    change (out 0 || arrivedSince [e0] 0) = false
    rw [hout]
    have hstep : arrivedStep 0 (0, false, false) e0 = (1, false, false) := by
      cases e0 with
      | send c m ch rel auth =>
          simp only [Ev.untimed, sendEvN, Ev.send.injEq] at heu0
          obtain ⟨rfl, -, -, -, -⟩ := heu0
          simp only [arrivedStep, Ev.effectsOf, Ev.ctx, Ev.ofHw, beq_self_eq_true,
            Bool.not_false, Bool.and_true, ↓reduceIte]
      | _ => simp only [Ev.untimed, sendEvN, reduceCtorEq] at heu0
    have harr : arrivedSince [e0] 0 = false := by
      change (List.foldl (arrivedStep 0) (0, false, false) [e0]).2.1 = false
      simp only [List.foldl_cons, List.foldl_nil, hstep]
    rw [harr]
    rfl
  have hstart : xPlain.StartsWithUntimed ([e0] ++ [tickEvN]) := by
    intro i hi
    have hi2 : i < 2 := hi
    interval_cases i
    · show (some sendEvN.untimed) = (some e0.untimed)
      rw [heu0]
    · rfl
  have hstep : (implB E out dur).step [e0]
      (some (tickEvN.untimed, tickEvN.shown out dur [e0])) [e0, tickEvN] :=
    ⟨tickEvN, xPlain, hyE, hstart, rfl, rfl⟩
  have hvis := hdone _ _ hstep (actor_tickU hout _ _)
  rw [visible_tickU, hshown] at hvis
  cases hvis

/-- No unit path of a context other than `0` begins with the tick of context `0`, and no unit path
    of context `0` begins with it while `0` is suspended is contradictory in itself: the tick
    predicate case. This is the first-step contradiction for the tick at the last stage. -/
theorem tick_not_unit_first {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (hout : out 0 = false) {c : Nat} {s : List Ev} {v : Bool}
    (hP : (implB E out dur).actor s (some (tickEvN.untimed, v)) = some c ∧
        (implB E out dur).error (some (tickEvN.untimed, v)) = false ∨
      (implB E out dur).actor s (some (tickEvN.untimed, v)) = none ∧
        ((implB E out dur).error (some (tickEvN.untimed, v)) = true ∨
          (implB E out dur).probe (some (tickEvN.untimed, v)) = some c ∨
          (implB E out dur).peek (some (tickEvN.untimed, v)) = true ∨
          (implB E out dur).mid s (some (tickEvN.untimed, v)) = some c)) :
    c = 0 := by
  rcases hP with ⟨hact, -⟩ | ⟨hact, -⟩
  · rw [actor_tickU hout] at hact
    exact Option.some.inj hact.symm
  · rw [actor_tickU hout] at hact
    cases hact

/-- The noise step satisfies no unit predicate of any context. -/
theorem noise_not_unit {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    {c : Nat} {s : List Ev} {v : Bool}
    (hP : (implB E out dur).actor s (some (noiseEvN.untimed, v)) = some c ∧
        (implB E out dur).error (some (noiseEvN.untimed, v)) = false ∨
      (implB E out dur).actor s (some (noiseEvN.untimed, v)) = none ∧
        ((implB E out dur).error (some (noiseEvN.untimed, v)) = true ∨
          (implB E out dur).probe (some (noiseEvN.untimed, v)) = some c ∨
          (implB E out dur).peek (some (noiseEvN.untimed, v)) = true ∨
          (implB E out dur).mid s (some (noiseEvN.untimed, v)) = some c)) : False := by
  rcases hP with ⟨hact, -⟩ | ⟨-, hrest⟩
  · rw [actor_noiseU] at hact
    cases hact
  · rcases hrest with h | h | h | h
    · rw [error_noiseU] at h
      cases h
    · rw [probe_noiseU] at h
      cases h
    · rw [peek_noiseU] at h
      cases h
    · rw [mid_noiseU] at h
      cases h

/-- The first event of a path from a state whose untimed reading is the two first gate events,
    ending in the full gate list, is the tick. -/
theorem first_is_tick {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    {P : List Ev → Option (Ev × Bool) → Prop} {s t : List Ev} {l : Option (Ev × Bool)}
    {ls : List (Option (Ev × Bool))}
    (hsmap : s.map Ev.untimed = [sendEvN.untimed, noiseEvN.untimed])
    (htmap : t.map Ev.untimed = evsNoise.map Ev.untimed)
    (h : Path (implB E out dur) P s (l :: ls) t) :
    ∃ e evs, l = some (e.untimed, e.shown out dur s) ∧ e.untimed = tickEvN.untimed ∧
      t = s ++ e :: evs := by
  obtain ⟨e, evs, hl, ht⟩ := implB_path_first h
  refine ⟨e, evs, hl, ?_, ht⟩
  have hEq : t.map Ev.untimed = s.map Ev.untimed ++ e.untimed :: evs.map Ev.untimed := by
    rw [ht, List.map_append, List.map_cons]
  rw [htmap, hsmap] at hEq
  simp only [evsNoise, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq] at hEq
  obtain ⟨-, ⟨-, he, -⟩⟩ := hEq
  exact he.symm

/-- The first event of a path from a state whose untimed reading is the first gate event, ending
    in the full gate list, is the noise. -/
theorem first_is_noise {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    {P : List Ev → Option (Ev × Bool) → Prop} {s t : List Ev} {l : Option (Ev × Bool)}
    {ls : List (Option (Ev × Bool))}
    (hsmap : s.map Ev.untimed = [sendEvN.untimed])
    (htmap : t.map Ev.untimed = evsNoise.map Ev.untimed)
    (h : Path (implB E out dur) P s (l :: ls) t) :
    ∃ e evs, l = some (e.untimed, e.shown out dur s) ∧ e.untimed = noiseEvN.untimed ∧
      t = s ++ e :: evs := by
  obtain ⟨e, evs, hl, ht⟩ := implB_path_first h
  refine ⟨e, evs, hl, ?_, ht⟩
  have hEq : t.map Ev.untimed = s.map Ev.untimed ++ e.untimed :: evs.map Ev.untimed := by
    rw [ht, List.map_append, List.map_cons]
  rw [htmap, hsmap] at hEq
  simp only [evsNoise, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq] at hEq
  obtain ⟨-, he, -⟩ := hEq
  exact he.symm

/-- The last stage: from the state whose untimed reading is `[send, noise]` with context `0`
    suspended, no ideal run reaches the full gate list. The next step would be the tick of
    context `0`: as an environment step its actor is `some 0`, not `none`; a unit or beginning
    of context `0` is blocked by the suspension; a unit of any other context begins with a step
    satisfying no unit predicate of that context. -/
theorem gate_level2 {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (hout : out 0 = false) {E' : Nat → Prop} {susp s obs t}
    (h : IRun (implB E out dur) E' susp s obs t) (hsusp : 0 ∈ susp)
    (hsmap : s.map Ev.untimed = [sendEvN.untimed, noiseEvN.untimed])
    (htmap : t.map Ev.untimed = evsNoise.map Ev.untimed) : False := by
  cases h with
  | nil _ =>
      have hlen := congrArg List.length htmap
      simp only [hsmap, List.length_map, evsNoise, List.length_cons, List.length_nil] at hlen
      omega
  | cons hs hk rest =>
      obtain ⟨lsR, hpR, -⟩ := IRun.sound rest
      rcases IStep.inv hs with ⟨c, ls, hkk, -, hne, ⟨n, hUP, -⟩, -⟩ | ⟨l, -, -, hst, hact⟩
      · by_cases hc : c = 0
        · subst hc
          exact hk 0 hkk hsusp
        · rcases Path.inv hUP.path with ⟨hls, -⟩ | ⟨l0, u1, ms, hls, hs0, hP0, hrest0⟩
          · exact absurd hls hne
          · subst hls
            obtain ⟨e, evs, hl, heu, -⟩ := first_is_tick hsmap htmap
              (Path.append (Path.mono (fun _ _ _ => trivial) hUP.path) hpR)
            rw [hl, heu] at hP0
            exact hc (tick_not_unit_first hout hP0)
      · obtain ⟨e, evs, hl, heu, -⟩ :=
          first_is_tick hsmap htmap (Path.cons hst trivial hpR)
        have hact2 : (implB E out dur).actor s l = some 0 := by
          rw [hl, heu]
          exact actor_tickU hout _ _
        rw [hact2] at hact
        cases hact
  | part hUPb hne hcnot rest =>
      obtain ⟨n, hUP, -⟩ := hUPb
      obtain ⟨lsR, hpR, -⟩ := IRun.sound rest
      cases hUP with
      | nil => exact hne rfl
      | cons hs0 hP0 hUPtail =>
          rename_i s0 u1 t1 l0 ls0 n0
          obtain ⟨e, evs, hl, heu, -⟩ :=
            first_is_tick hsmap htmap (Path.append
              (Path.mono (fun _ _ _ => trivial) (UnitPath.cons hs0 hP0 hUPtail).path) hpR)
          rw [hl, heu] at hP0
          have hc0 : _ = 0 := tick_not_unit_first hout hP0
          subst hc0
          exact hcnot hsusp

/-- The middle stage: from the state whose untimed reading is `[send]` with context `0`
    suspended, the noise step can be taken as an environment step and does not release context
    `0`; every other first step is blocked as in the last stage. -/
theorem gate_level1 {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (hout : out 0 = false) {E' : Nat → Prop} {susp s obs t}
    (h : IRun (implB E out dur) E' susp s obs t) (hsusp : 0 ∈ susp)
    (hsmap : s.map Ev.untimed = [sendEvN.untimed])
    (htmap : t.map Ev.untimed = evsNoise.map Ev.untimed) : False := by
  cases h with
  | nil _ =>
      have hlen := congrArg List.length htmap
      simp only [hsmap, List.length_map, evsNoise, List.length_cons, List.length_nil] at hlen
      omega
  | cons hs hk rest =>
      obtain ⟨lsR, hpR, -⟩ := IRun.sound rest
      rcases IStep.inv hs with ⟨c, ls, hkk, -, hne, ⟨n, hUP, -⟩, -⟩ | ⟨lab, -, ho, hst, hact⟩
      · by_cases hc : c = 0
        · subst hc
          exact hk 0 hkk hsusp
        · rcases Path.inv hUP.path with ⟨hls, -⟩ | ⟨l0, u1, ms, hls, hs0, hP0, hrest0⟩
          · exact absurd hls hne
          · subst hls
            obtain ⟨e, evs, hl, heu, -⟩ :=
              first_is_noise hsmap htmap (Path.append (Path.mono (fun _ _ _ => trivial) hUP.path) hpR)
            rw [hl, heu] at hP0
            exact noise_not_unit hP0
      · obtain ⟨e, x0, hx0, hstart0, hu, hl0⟩ := hst
        have hst' := (⟨e, x0, hx0, hstart0, hu, hl0⟩ :
          (implB E out dur).step s lab _)
        obtain ⟨ee, evs, hl, hunt, -⟩ :=
          first_is_noise hsmap htmap (Path.cons hst' trivial hpR)
        subst ho
        have hrel : IdealRun.Releases (implB E out dur) 0
            ([lab].filter (implB E out dur).shown) = false := by
          apply List.any_eq_false.mpr
          intro l' hl'
          have hl'l : l' = lab := List.mem_singleton.mp (List.mem_filter.mp hl').1
          rw [hl'l]
          have hf : (implB E out dur).forces lab = none := by
            rw [hl, hunt]
            exact forces_noiseU _
          have he2 : (implB E out dur).endsAll lab = false := by
            rw [hl, hunt]
            exact endsAll_noiseU _
          rw [hf, he2]
          intro hcon
          cases hcon
        have hsusp' : 0 ∈ susp.filter (fun d => !IdealRun.Releases (implB E out dur) d
            ([lab].filter (implB E out dur).shown)) :=
          List.mem_filter.mpr ⟨hsusp, by
            show (!IdealRun.Releases (implB E out dur) 0
              ([lab].filter (implB E out dur).shown)) = true
            simp only [hrel, Bool.not_false]⟩
        have hee : e.untimed = noiseEvN.untimed := by
          rw [← hunt]
          exact congrArg Prod.fst (Option.some.inj (hl0.symm.trans hl))
        exact gate_level2 hout rest hsusp' (by
          rw [hu]
          have h2 := List.map_append (f := Ev.untimed) (l₁ := s) (l₂ := [e])
          rw [h2, hsmap]
          simp only [List.map_cons, List.map_nil, hee, List.nil_append, List.cons_append]) htmap
  | part hUPb hne hcnot rest =>
      obtain ⟨n, hUP, -⟩ := hUPb
      obtain ⟨lsR, hpR, -⟩ := IRun.sound rest
      cases hUP with
      | nil => exact hne rfl
      | cons hs0 hP0 hUPtail =>
          obtain ⟨e, evs, hl, heu, -⟩ :=
            first_is_noise hsmap htmap
              (Path.append (Path.mono (fun _ _ _ => trivial)
                (UnitPath.cons hs0 hP0 hUPtail).path) hpR)
          rw [hl, heu] at hP0
          exact noise_not_unit hP0

end Gabbro.Core.Goal
