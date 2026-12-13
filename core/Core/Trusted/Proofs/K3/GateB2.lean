module

public import Core.Trusted.Proofs.K3.GateB
public import Core.Trusted.Proofs.Ideal.IdealSound
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-- The first stage: from a state whose untimed reading is empty, with no context suspended, no
    ideal run reaches the full gate list. The send step is either the whole of a unit of context
    `0` (then the unit does not end Done, since the invisible tick of the plain execution follows
    it), the beginning of a unit of context `0` (then the noise step is next and stands in no
    unit, or context `0` is suspended for the middle stage), or an environment step (its actor
    is `some 0`, not `none`). -/
theorem gate_level0 {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)}
    (hout : out 0 = false) (hyE : E xPlain) {E' : Nat → Prop} {susp s obs t}
    (h : IRun (implB E out dur) E' susp s obs t) (hsusp : susp = [])
    (hsmap : s.map Ev.untimed = [])
    (htmap : t.map Ev.untimed = evsNoise.map Ev.untimed) : False := by
  have hs0 : s = [] :=
    List.eq_nil_of_length_eq_zero ((List.length_map (f := Ev.untimed) (as := s)).symm.trans
      (congrArg List.length hsmap))
  cases h with
  | nil _ =>
      have hlen := congrArg List.length htmap
      simp only [hsmap, List.length_map, evsNoise, List.length_cons, List.length_nil] at hlen
      omega
  | cons hs hk rest =>
      obtain ⟨lsR, hpR, -⟩ := IRun.sound rest
      rcases IStep.inv hs with ⟨c, ls, -, -, hne, ⟨n, hUP, -⟩, hdone⟩ | ⟨lab, -, -, hst, hact⟩
      · cases hUP with
        | nil => exact hne rfl
        | cons hs0step hP0 hUPtail =>
            obtain ⟨e0, x0, -, -, hu0, hl0⟩ := hs0step
            obtain ⟨evs2, hevs2⟩ := implB_path_append
              (Path.append (Path.mono (fun _ _ _ => trivial) hUPtail.path) hpR)
            have hEq : evsNoise.map Ev.untimed =
                s.map Ev.untimed ++ e0.untimed :: evs2.map Ev.untimed := by
              have h1 : t.map Ev.untimed =
                  s.map Ev.untimed ++ e0.untimed :: evs2.map Ev.untimed :=
                (congrArg (List.map Ev.untimed) (hevs2.trans (congrArg (· ++ evs2) hu0))).trans
                  ((List.map_append).trans
                    ((congrArg (· ++ evs2.map Ev.untimed) (List.map_append)).trans
                      (List.append_assoc _ _ _)))
              rw [htmap] at h1
              exact h1
            have heu0 : e0.untimed = sendEvN.untimed := by
              rw [hsmap] at hEq
              simp only [evsNoise, List.map_cons, List.map_nil, List.nil_append,
                List.cons.injEq] at hEq
              exact hEq.1.symm
            have hact2 : (implB E out dur).actor s
                (some (e0.untimed, e0.shown out dur s)) = some 0 := by
              rw [heu0]
              exact actor_sendU hout _ _
            have hc0 : c = 0 := by
              rw [hl0] at hP0
              rcases hP0 with ⟨hact', -⟩ | ⟨hact', -⟩
              · exact Option.some.inj (hact2.symm.trans hact').symm
              · cases (hact2.symm.trans hact')
            subst hc0
            cases hUPtail with
            | nil =>
                rw [hu0, hs0] at hdone
                exact not_done_send heu0 hout hyE hdone
            | cons hs1 hP1 hUPtail2 =>
                obtain ⟨e1, x1, -, -, hu1, hl1⟩ := hs1
                obtain ⟨evs3, hevs3⟩ := implB_path_append
                  (Path.append (Path.mono (fun _ _ _ => trivial) hUPtail2.path) hpR)
                have hEq1 : evsNoise.map Ev.untimed =
                    s.map Ev.untimed ++ e0.untimed :: e1.untimed :: evs3.map Ev.untimed := by
                  have h1 : t.map Ev.untimed =
                      s.map Ev.untimed ++ e0.untimed :: e1.untimed :: evs3.map Ev.untimed :=
                    (congrArg (List.map Ev.untimed)
                      (hevs3.trans ((congrArg (· ++ evs3) hu1).trans
                        (congrArg (fun l => (l ++ [e1]) ++ evs3) hu0)))).trans
                    ((List.map_append).trans
                      ((congrArg (· ++ evs3.map Ev.untimed) (List.map_append)).trans
                        ((congrArg (fun l => (l ++ [e1].map Ev.untimed) ++ evs3.map Ev.untimed)
                          (List.map_append)).trans
                          ((List.append_assoc _ _ _).trans (List.append_assoc _ _ _)))))
                  rw [htmap] at h1
                  exact h1
                have heu1 : e1.untimed = noiseEvN.untimed := by
                  rw [hsmap] at hEq1
                  simp only [evsNoise, List.map_cons, List.map_nil, List.nil_append,
                    List.cons.injEq] at hEq1
                  obtain ⟨-, h1, -⟩ := hEq1
                  exact h1.symm
                rw [hl1, heu1] at hP1
                exact noise_not_unit hP1
      · obtain ⟨e0, x0, -, -, hu0, hl0⟩ := hst
        obtain ⟨evs2, hevs2⟩ := implB_path_append hpR
        have hEq : evsNoise.map Ev.untimed =
            s.map Ev.untimed ++ e0.untimed :: evs2.map Ev.untimed := by
          have h1 : t.map Ev.untimed =
              s.map Ev.untimed ++ e0.untimed :: evs2.map Ev.untimed :=
            (congrArg (List.map Ev.untimed) (hevs2.trans (congrArg (· ++ evs2) hu0))).trans
              ((List.map_append).trans
                ((congrArg (· ++ evs2.map Ev.untimed) (List.map_append)).trans
                  (List.append_assoc _ _ _)))
          rw [htmap] at h1
          exact h1
        have heu0 : e0.untimed = sendEvN.untimed := by
          rw [hsmap] at hEq
          simp only [evsNoise, List.map_cons, List.map_nil, List.nil_append,
            List.cons.injEq] at hEq
          exact hEq.1.symm
        have hact2 : (implB E out dur).actor s lab = some 0 := by
          rw [hl0, heu0]
          exact actor_sendU hout _ _
        cases (hact2.symm.trans hact)
  | part hUPb hne hcnot rest =>
      rename_i c0 u0 ls0 os0
      obtain ⟨n, hUP, -⟩ := hUPb
      obtain ⟨lsR, hpR, -⟩ := IRun.sound rest
      cases hUP with
      | nil => exact hne rfl
      | cons hs0step hP0 hUPtail =>
          obtain ⟨e0, x0, -, -, hu0, hl0⟩ := hs0step
          obtain ⟨evs2, hevs2⟩ := implB_path_append
            (Path.append (Path.mono (fun _ _ _ => trivial) hUPtail.path) hpR)
          have hEq : evsNoise.map Ev.untimed =
              s.map Ev.untimed ++ e0.untimed :: evs2.map Ev.untimed := by
            have h1 : t.map Ev.untimed =
                s.map Ev.untimed ++ e0.untimed :: evs2.map Ev.untimed :=
              (congrArg (List.map Ev.untimed) (hevs2.trans (congrArg (· ++ evs2) hu0))).trans
                ((List.map_append).trans
                  ((congrArg (· ++ evs2.map Ev.untimed) (List.map_append)).trans
                    (List.append_assoc _ _ _)))
            rw [htmap] at h1
            exact h1
          have heu0 : e0.untimed = sendEvN.untimed := by
            rw [hsmap] at hEq
            simp only [evsNoise, List.map_cons, List.map_nil, List.nil_append,
              List.cons.injEq] at hEq
            exact hEq.1.symm
          have hact2 : (implB E out dur).actor s
              (some (e0.untimed, e0.shown out dur s)) = some 0 := by
            rw [heu0]
            exact actor_sendU hout _ _
          have hc0 : c0 = 0 := by
            rw [hl0] at hP0
            rcases hP0 with ⟨hact', -⟩ | ⟨hact', -⟩
            · exact Option.some.inj (hact2.symm.trans hact').symm
            · cases (hact2.symm.trans hact')
          subst hc0
          cases hUPtail with
          | nil =>
              exact gate_level1 hout rest List.mem_cons_self (by
                rw [hu0]
                have h2 := List.map_append (f := Ev.untimed) (l₁ := s) (l₂ := [e0])
                rw [h2, hsmap]
                simp only [List.map_cons, List.map_nil, heu0, List.nil_append]) htmap
          | cons hs1 hP1 hUPtail2 =>
              obtain ⟨e1, x1, -, -, hu1, hl1⟩ := hs1
              obtain ⟨evs3, hevs3⟩ := implB_path_append
                (Path.append (Path.mono (fun _ _ _ => trivial) hUPtail2.path) hpR)
              have hEq1 : evsNoise.map Ev.untimed =
                  s.map Ev.untimed ++ e0.untimed :: e1.untimed :: evs3.map Ev.untimed := by
                have h1 : t.map Ev.untimed =
                    s.map Ev.untimed ++ e0.untimed :: e1.untimed :: evs3.map Ev.untimed :=
                  (congrArg (List.map Ev.untimed)
                    (hevs3.trans ((congrArg (· ++ evs3) hu1).trans
                      (congrArg (fun l => (l ++ [e1]) ++ evs3) hu0)))).trans
                  ((List.map_append).trans
                    ((congrArg (· ++ evs3.map Ev.untimed) (List.map_append)).trans
                      ((congrArg (fun l => (l ++ [e1].map Ev.untimed) ++ evs3.map Ev.untimed)
                        (List.map_append)).trans
                        ((List.append_assoc _ _ _).trans (List.append_assoc _ _ _)))))
                rw [htmap] at h1
                exact h1
              have heu1 : e1.untimed = noiseEvN.untimed := by
                rw [hsmap] at hEq1
                simp only [evsNoise, List.map_cons, List.map_nil, List.nil_append,
                  List.cons.injEq] at hEq1
                obtain ⟨-, h1, -⟩ := hEq1
                exact h1.symm
              rw [hl1, heu1] at hP1
              exact noise_not_unit hP1

/-- The gate leg for `p0` is false: `implB` does not refine the ideal run for every accepted
    program with rows holding, because the noise execution of `p0` has no grouping. -/
theorem implB_refines_p0_false : ¬ ∀ p h, M0.accepts p → M0.rowsHold p h →
    IdealRun.RefinesIdeal (implB (fun x => ∃ w, M0.execsB p
      { h with isolated := fun _ => false, wall := w } x) (M0.decl p).outside
      (durableOfText p)) [] := by
  intro hall
  obtain ⟨hN, hrows, hdur, htouch, htcell, htouches⟩ := hwNoise_erfuellbar
  have hout : (M0.decl p0).outside 0 = false := p0_decl.1 0
  have hdur' : ∀ ins w v, ({ hN with isolated := fun _ => false, wall := hN.wall } : Hw).dur ins w v = 1 :=
    fun ins w v => hdur ins w v
  have htouch' : ∀ w ins t, ({ hN with isolated := fun _ => false, wall := hN.wall } : Hw).touch w ins t = 0 :=
    fun w ins t => htouch w ins t
  have htcell' : ∀ d, ({ hN with isolated := fun _ => false, wall := hN.wall } : Hw).timingCell d = 0 :=
    fun d => htcell d
  have htouches' : ∀ cell, ({ hN with isolated := fun _ => false, wall := hN.wall } :
      Hw).outsideTouches cell = true :=
    fun cell => htouches cell
  have hxE : (fun x => ∃ w, M0.execsB p0
      { hN with isolated := fun _ => false, wall := w } x) xNoise :=
    ⟨hN.wall, xNoise_execsB hdur' htouch' htcell' htouches'⟩
  have hyE : (fun x => ∃ w, M0.execsB p0
      { hN with isolated := fun _ => false, wall := w } x) xPlain :=
    ⟨hN.wall, xPlain_execsB hdur' htouch' htcell' htouches'⟩
  have href := hall p0 hN m0_accepts_p0 hrows
  have hstart1 : xNoise.StartsWithUntimed ([sendEvN] : List Ev) := by
    intro i hi
    have hi1 : i < 1 := hi
    interval_cases i
    rfl
  have hstart2 : xNoise.StartsWithUntimed ([sendEvN, noiseEvN] : List Ev) := by
    intro i hi
    have hi2 : i < 2 := hi
    interval_cases i <;> rfl
  have hstart3 : xNoise.StartsWithUntimed ([sendEvN, noiseEvN, tickEvN] : List Ev) := by
    intro i hi
    have hi3 : i < 3 := hi
    interval_cases i <;> rfl
  have hstart4 : xNoise.StartsWithUntimed evsNoise := by
    intro i hi
    have hi4 : i < 4 := hi
    interval_cases i <;> rfl
  have hstep1 : (implB (fun x => ∃ w, M0.execsB p0
        { hN with isolated := fun _ => false, wall := w } x) (M0.decl p0).outside
        (durableOfText p0)).step []
      (some (sendEvN.untimed, sendEvN.shown (M0.decl p0).outside (durableOfText p0) []))
      [sendEvN] :=
    ⟨sendEvN, xNoise, hxE, hstart1, rfl, rfl⟩
  have hstep2 : (implB (fun x => ∃ w, M0.execsB p0
        { hN with isolated := fun _ => false, wall := w } x) (M0.decl p0).outside
        (durableOfText p0)).step [sendEvN]
      (some (noiseEvN.untimed, noiseEvN.shown (M0.decl p0).outside (durableOfText p0)
        [sendEvN])) [sendEvN, noiseEvN] :=
    ⟨noiseEvN, xNoise, hxE, hstart2, rfl, rfl⟩
  have hstep3 : (implB (fun x => ∃ w, M0.execsB p0
        { hN with isolated := fun _ => false, wall := w } x) (M0.decl p0).outside
        (durableOfText p0)).step [sendEvN, noiseEvN]
      (some (tickEvN.untimed, tickEvN.shown (M0.decl p0).outside (durableOfText p0)
        [sendEvN, noiseEvN])) [sendEvN, noiseEvN, tickEvN] :=
    ⟨tickEvN, xNoise, hxE, hstart3, rfl, rfl⟩
  have hstep4 : (implB (fun x => ∃ w, M0.execsB p0
        { hN with isolated := fun _ => false, wall := w } x) (M0.decl p0).outside
        (durableOfText p0)).step [sendEvN, noiseEvN, tickEvN]
      (some (touchEvN.untimed, touchEvN.shown (M0.decl p0).outside (durableOfText p0)
        [sendEvN, noiseEvN, tickEvN])) evsNoise :=
    ⟨touchEvN, xNoise, hxE, hstart4, rfl, rfl⟩
  have hpath : IdealRun.Path (implB (fun x => ∃ w, M0.execsB p0
        { hN with isolated := fun _ => false, wall := w } x) (M0.decl p0).outside
        (durableOfText p0)) (fun _ _ => True) []
      [some (sendEvN.untimed, sendEvN.shown (M0.decl p0).outside (durableOfText p0) []),
        some (noiseEvN.untimed, noiseEvN.shown (M0.decl p0).outside (durableOfText p0)
          [sendEvN]),
        some (tickEvN.untimed, tickEvN.shown (M0.decl p0).outside (durableOfText p0)
          [sendEvN, noiseEvN]),
        some (touchEvN.untimed, touchEvN.shown (M0.decl p0).outside (durableOfText p0)
          [sendEvN, noiseEvN, tickEvN])] evsNoise :=
    IdealRun.Path.cons hstep1 trivial (IdealRun.Path.cons hstep2 trivial
      (IdealRun.Path.cons hstep3 trivial (IdealRun.Path.cons hstep4 trivial
        (IdealRun.Path.nil _))))
  obtain ⟨t', obs, hrun, hequiv, -⟩ := href.2 _ _ hpath
  obtain ⟨t'', ht''⟩ : ∃ t'' : List Ev, t'' = t' := ⟨t', rfl⟩
  subst ht''
  have hctx : ∀ e : Ev, e ∈ t'' → e.ctx = 0 := by
    intro e he
    have hmem1 : e.untimed ∈ t''.map Ev.untimed := List.mem_map.mpr ⟨e, he, rfl⟩
    have hmem2 : e.untimed ∈ evsNoise.map Ev.untimed :=
      (List.Perm.mem_iff hequiv.1).mp hmem1
    obtain ⟨e0, he0mem, he0eq⟩ := List.mem_map.mp hmem2
    have he0ctx : e0.untimed.ctx = 0 := by
      simp only [evsNoise, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0mem
      rcases he0mem with rfl | rfl | rfl | rfl <;> rfl
    rw [← ctx_untimed e, ← he0eq]
    exact he0ctx
  have hfilt1 : t''.filter (fun e => e.ctx == 0) = t'' :=
    List.filter_eq_self.mpr (fun e he => by rw [hctx e he]; exact rfl)
  have hfilt2 : evsNoise.filter (fun e => e.ctx == 0) = evsNoise := rfl
  have htmap : t''.map Ev.untimed = evsNoise.map Ev.untimed := by
    have h := hequiv.2.1 0
    rw [hfilt1, hfilt2] at h
    exact h
  exact gate_level0 hout hyE hrun rfl rfl htmap

end Gabbro.Core.Goal
